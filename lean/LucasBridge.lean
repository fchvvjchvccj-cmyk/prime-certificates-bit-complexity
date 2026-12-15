import LucasPair

/-! 跨平方约化。只在段内无需交付中间根时使用。控制位在最后一轮之前
或整次平方之后读取，首尾仍用原三轨帧和同一蒙哥马利缩放。 -/

namespace BitRace.EF.Criterion.LucasBridge

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair

variable {K N x n i : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

/-- 前一次平方的末轮和下一次平方的首轮共用一次往返。 -/
theorem cross (d : Codec K) (p : Core K) (l : List (Col K))
    (hl : l ≠ []) (hm : (both (step d) p l).1.mark = true) :
    resultWith true d (.start p (some (boot true 0))) l =
      both (step d) (boot true 0) (both (step d) p l).2 := by
  cases l with
  | nil => contradiction
  | cons c cs => exact doubleWith true d p (boot true 0) c cs hm

theorem bridgeStep (e : Full K) (d : Codec K)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hi : i+1=N) :
    let w := resultWith true d (.start (LucasSweep.init K x i) (some (boot true 0)))
      (LucasSweep.input e d N x n i)
    let z := Mont.running K n x x N
    w.1.mark = false ∧ resume w.1 (look d w.2) = sched K N z 1 ∧
      w.2 = LucasSweep.input e d N z n 1 := by
  have hn : 0 < n := by omega
  obtain ⟨hl,hs⟩ := trajectoryStep e d hn hR hx (show i < N by omega)
  rw [ite_eq_left hi] at hs
  have he : LucasSweep.input e d N x n i ≠ [] := by
    intro h
    rw [h,List.length_nil] at hl
    omega
  obtain ⟨hz,_⟩ := Mont.redc ho hR hx hx
  obtain ⟨_,hw⟩ := trajectoryStep e d hn hR hz (show 0 < N by omega)
  rw [ite_eq_right (by omega : ¬0+1=N)] at hw
  simp only [LucasSweep.init,LucasSweep.input,ite_true,decide_true,zero_add] at hw
  dsimp only
  rw [cross d _ _ he hs.1,hs.2]
  refine ⟨hw.1,?_,hw.2.2⟩
  rw [hw.2.2]
  exact resume_eq e d _ hN (by decide) hw.2.1

inductive Mode
  | pair
  | cross
  | last
  deriving DecidableEq

instance : Fintype Mode := ⟨{.pair,.cross,.last},by intro m; cases m <;> simp⟩

abbrev Node (K : ℕ) := PC (LucasPair.State K × Look K) (bits K)
abbrev Addr (K : ℕ) (S : Type) := (Option (Core K) ⊕ (Mode × Node K)) ⊕ S

def gate (p : Option (Core K)) : Addr K S := .inl (.inl p)
def scan (m : Mode) (q : LucasPair.State K) : Addr K S :=
  .inl (.inr (m,.enter false (q,(none,none))))

/-- 下一组只剩单轮时，先读取控制位，决定是否越过平方边界。 -/
def launch (s : LucasPair.State K) : Addr K S :=
  match s with
  | .plain p => gate (some p)
  | _ => scan .pair s

def start (K : ℕ) (S : Type) : Addr K S := scan .pair (LucasPair.initial K)

def branch (out : S) (p : Option (Core K)) (flag : Option Bool) : Addr K S :=
  match p with
  | none => if flag.getD false then start K S else .inr out
  | some q => if flag.getD false then scan .cross (.start q (some (boot true 0)))
              else scan .last (.plain q)

def after (out : S) (m : Mode) (p : Core K) (s : Option (Digit K)) : Addr K S :=
  if m = .last then .inr out else
  if p.mark then gate none else launch (resume p s)

def wire (out : S) (m : Mode) : Node K → Addr K S
  | .done (q,l) => after out m (core q) l.2
  | p => .inl (.inr (m,p))

def engine (d : Codec K) (m : Mode) :=
  LucasWatch.attach (ruleWith (decide (m = .cross)) d) (LucasPair.observe d)

def program (d : Codec K) (out : S) (next : S → Cmd (Addr K S)) : Addr K S → Cmd (Addr K S)
  | .inl (.inl p) => .getB (branch out p)
  | .inl (.inr (m,q)) => command (LucasBridge.engine d m) (wire out m) q
  | .inr s => next s

variable {P : Addr K S → Cmd (Addr K S)} {out : S} {d : Codec K}

structure Wired (P : Addr K S → Cmd (Addr K S)) (d : Codec K) (out : S) : Prop where
  inside : ∀ m, Connected P (LucasBridge.engine d m) (wire out m)
  read : ∀ p, P (gate p) = .getB (branch out p)

theorem wired (d : Codec K) (out : S) (next : S → Cmd (Addr K S)) :
    Wired (program d out next) d out := by
  refine ⟨?_,fun _ => rfl⟩
  intro m s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

private theorem once (h : Wired P d out) (m : Mode) (s : LucasPair.State K)
    (l : List (Col K)) (hl : l.length = N)
    (r : let w := resultWith (decide (m = .cross)) d s l
         Runs P (after out m w.1 (look d w.2)) u (stack w.2 a) b tree) :
    Runs P (scan m s) u (stack l a) b (timed (cost (bits K) N) tree) := by
  rw [← hl]
  apply both_runs (h.inside m) l (q := (s,(none,none)))
  rw [LucasBridge.engine,LucasWatch.attached]
  exact r

/-- 若当前平方还剩 N-i 个块，后面再做 extra 次，连同本次的一个控制位。 -/
def fee (K N extra i : ℕ) := trips (extra*N + (N-i))*cost (bits K) N + (extra+1)

def total (K N L : ℕ) := trips (L*N)*cost (bits K) N + L

/-- 逻辑列数 N 和每轮实际往返的列数 M 可以不同。
    只需证明控制位读取和一次扫描对逻辑帧的作用。 -/
structure Executor (d : Codec K) (out : S) (N M : ℕ) where
  holds : Addr K S → List (Col K) → Bits → Tree → Prop
  read : ∀ p l b tree, holds (branch out p b.head?) l b.tail tree →
    holds (gate p) l b (.tick tree)
  round : ∀ m s l b tree, l.length = N →
    (let w := resultWith (decide (m = .cross)) d s l
     holds (after out m w.1 (look d w.2)) w.2 b tree) →
    holds (scan m s) l b (timed (cost (bits K) M) tree)

variable {M : ℕ}

def feeAt (K M N extra i : ℕ) := trips (extra*N + (N-i))*cost (bits K) M + (extra+1)

/-- 对每趟收取实际物理时钟 D，逻辑基数和物理列宽可独立选择。 -/
structure Meter (d : Codec K) (out : S) (N D : ℕ) where
  holds : Addr K S → List (Col K) → Bits → Tree → Prop
  read : ∀ p l b tree, holds (branch out p b.head?) l b.tail tree →
    holds (gate p) l b (.tick tree)
  round : ∀ m s l b tree, l.length = N →
    (let w := resultWith (decide (m = .cross)) d s l
     holds (after out m w.1 (look d w.2)) w.2 b tree) →
    holds (scan m s) l b (timed (D) tree)

variable {D : ℕ}

private def priced (D N t i : ℕ) := trips (t*N + (N-i))*D + (t+1)

private theorem fee_step (D N t i : ℕ) (hi : i+2 ≤ N) :
    priced D N t i = D + priced D N t (i+2) := by
  unfold priced
  rw [show trips (t*N+(N-i)) = 1 + trips (t*N+(N-(i+2))) by unfold trips; omega]
  ring

private theorem fee_cross (D N t i : ℕ) (hi : i+1=N) :
    priced D N (t+1) i = (D + priced D N t 1)+1 := by
  unfold priced
  rw [show trips ((t+1)*N+(N-i)) = 1 + trips (t*N+(N-1)) by
    rw [add_mul,one_mul]; unfold trips; omega]
  ring

private theorem fee_last (D N t i : ℕ) (hi : i+2=N) :
    priced D N (t+1) i = D + (priced D N t 0+1) := by
  unfold priced
  rw [show trips ((t+1)*N+(N-i)) = 1 + trips (t*N+(N-0)) by
    rw [add_mul,one_mul]; unfold trips; omega]
  ring

theorem normal (hN : i+1 < N) (x : ℕ) :
    launch (sched K N x i) = (scan .pair (sched K N x i) : Addr K S) := by
  unfold sched
  split
  · rfl
  · rfl

theorem tailGate (hN : 1 < N) (hi : i+1=N) (x : ℕ) :
    launch (sched K N x i) = (gate (some (LucasSweep.init K x i)) : Addr K S) := by
  rw [sched,ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : ¬i+1<N)]
  rfl

private def tailRun (h : Meter d out N D) (e : Full K)
    (b : Bits) (tree : Tree) (n x t i : ℕ) :=
  h.holds (launch (sched K N x i)) (LucasSweep.input e d N x n i) (tape t b)
    (timed (priced D N t i) tree)

private theorem block (h : Meter d out N D) (e : Full K) (hN : 1 < N) (ho : Odd n)
    (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (t : ℕ)
    (more : let z := Mont.running K n x x N
            match t with
            | 0 => h.holds (.inr out) (ready d N z n) b tree
            | j+1 => ∀ k, k ≤ 1 → tailRun h e b tree n z j k)
    (hi : i < N) :
    tailRun h e b tree n x t i := by
  have hn : 0 < n := by omega
  induction hj : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    obtain ⟨hl,hs⟩ := groupStep e d hn hR hx hi
    unfold result at hs
    unfold tailRun
    by_cases hlast : i+1=N
    · rw [tailGate hN hlast]
      cases t with
      | zero =>
        rw [show priced D N 0 i = D + 1 by
          unfold priced trips
          rw [show N-i=1 by omega,zero_mul,zero_add]
          simp,timed_succ]
        apply h.read
        apply h.round .last (.plain (LucasSweep.init K x i)) _ _ _ hl
        obtain ⟨_,hw⟩ := trajectoryStep e d hn hR hx hi
        rw [ite_eq_left hlast] at hw
        change h.holds (.inr out)
          (result d (.plain (LucasSweep.init K x i)) (LucasSweep.input e d N x n i)).2
          b tree
        rw [plain,hw.2]
        exact more
      | succ t =>
        rw [fee_cross D N t i hlast,timed_succ]
        apply h.read
        rw [timed_add]
        apply h.round .cross (.start (LucasSweep.init K x i) (some (boot true 0))) _ _ _ hl
        obtain ⟨hm,hr,hw⟩ := bridgeStep e d hN ho hR hx hlast
        dsimp only
        rw [show decide (Mode.cross = Mode.cross) = true by rfl,after,ite_eq_right (by decide : Mode.cross ≠ Mode.last),hm,
          ite_eq_right (by decide : ¬false=true),hr,hw]
        exact more 1 le_rfl
    · have hnxt : i+1<N := by omega
      rw [normal hnxt]
      by_cases htwo : i+2 < N
      · rw [ite_eq_left htwo] at hs
        rw [fee_step D N t i (by omega),timed_add]
        apply h.round .pair _ _ _ _ hl
        dsimp only
        rw [show decide (Mode.pair = Mode.cross) = false by rfl,after,ite_eq_right (by decide : Mode.pair ≠ Mode.last),hs.1,
          ite_eq_right (by decide : ¬false=true),hs.2.1,hs.2.2]
        exact ih (N-(i+2)) (by omega) (i := i+2) htwo rfl
      · rw [ite_eq_right htwo] at hs
        have he : i+2=N := by omega
        cases t with
        | zero =>
          rw [show priced D N 0 i = D + 1 by
            unfold priced trips
            rw [show N-i=2 by omega,zero_mul,zero_add]
            simp,timed_add]
          apply h.round .pair _ _ _ _ hl
          dsimp only
          rw [show decide (Mode.pair = Mode.cross) = false by rfl,after,ite_eq_right (by decide : Mode.pair ≠ Mode.last),hs.1,
            ite_eq_left rfl,hs.2]
          exact h.read _ _ _ _ more
        | succ t =>
          rw [fee_last D N t i he,timed_add]
          apply h.round .pair _ _ _ _ hl
          dsimp only
          rw [show decide (Mode.pair = Mode.cross) = false by rfl,after,ite_eq_right (by decide : Mode.pair ≠ Mode.last),hs.1,
            ite_eq_left rfl,hs.2,timed_succ]
          apply h.read
          have hr := more 0 (by decide)
          simpa only [tailRun,sched,ite_true,LucasSweep.input,tape,List.replicate_succ,
            List.cons_append,List.tail_cons,List.head?_cons,branch,Option.getD_some,start,
            launch,initial] using hr

private theorem chain {v t : ℕ} (h : Meter d out N D) (e : Full K)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(t+1)) [MOD n] →
      h.holds (.inr out) (ready d N z n) b tree) (hi : i < N) :
    tailRun h e b tree n x t i := by
  induction t generalizing x v i with
  | zero =>
    apply block h e hN ho hR hx 0 _ hi
    obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
    exact r _ hl (by simpa using LucasWatch.liftSquare ho hv hc)
  | succ t ih =>
    apply block h e hN ho hR hx (t+1) _ hi
    obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
    intro z k hk
    apply ih hl (LucasWatch.liftSquare ho hv hc) _ (by omega)
    intro y hy he
    apply r y hy
    rw [pow_succ' 2 (t+1),pow_mul]
    exact he

/-- 交付段尾结果，不在段中交付根。允许任意栈底、任意后继和任意输入带。 -/
theorem paid {v extra : ℕ} (h : Meter d out N D)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      h.holds (.inr out) (ready d N z n) b tree) :
    h.holds (start K S) (ready d N x n) (tape extra b)
      (timed (trips ((extra+1)*N)*D + (extra+1)) tree) := by
  obtain ⟨e⟩ := MulDigit.codec_exists K
  have hr := chain h e hN ho hR hx hv r (show 0 < N by omega)
  simpa only [tailRun,sched,ite_true,LucasSweep.input,priced,Nat.sub_zero,
    add_mul,one_mul,start,initial,launch] using hr

/-- 交付段尾结果，不在段中交付根。允许任意栈底、任意后继和任意输入带。 -/
theorem execute {v extra : ℕ} (h : Executor d out N M)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      h.holds (.inr out) (ready d N z n) b tree) :
    h.holds (start K S) (ready d N x n) (tape extra b)
      (timed (trips ((extra+1)*N)*cost (bits K) M + (extra+1)) tree) := by
  let g : Meter d out N (cost (bits K) M) := ⟨h.holds,h.read,h.round⟩
  exact paid g hN ho hR hx hv r

/-- 交付段尾结果，不在段中交付根。允许任意栈底、任意后继和任意输入带。 -/
theorem batch {v extra : ℕ} (h : Wired P d out)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P (.inr out) u (stack (ready d N z n) a) b tree) :
    Runs P (start K S) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasBridge.total K N (extra+1)) tree) := by
  let E : Executor d out N N := {
    holds := fun s l v t => Runs P s u (stack l a) v t
    read := fun p _ _ _ hr => Runs.getB (h.read p) hr
    round := fun m s l _ _ hl hr => once h m s l hl hr }
  exact execute E hN ho hR hx hv r

theorem total_eq (K N L : ℕ) :
    LucasBridge.total K N L = ((L*N+1)/2)*((12*K+8)*N+4) + L := by
  unfold LucasBridge.total trips cost bits
  ring

theorem saving (K N L : ℕ) :
    LucasPair.total K N L =
      LucasBridge.total K N L + (N%2)*(L/2)*cost (bits K) N := by
  have ht : L*trips N = trips (L*N) + (N%2)*(L/2) := by
    unfold trips
    have h := Nat.mod_add_div N 2
    have h' := Nat.mod_add_div L 2
    generalize N/2 = a at *
    generalize L/2 = c at *
    rcases (show N = 2*a ∨ N = 2*a+1 by omega) with hn|hn <;>
      rcases (show L = 2*c ∨ L = 2*c+1 by omega) with hl|hl <;>
      rw [hn,hl] <;> simp [mul_add,add_mul] <;> ring_nf <;>
      simp only [show (1+a*2)/2=a by omega,show (2+a*2)/2=a+1 by omega] <;>
      (try ring_nf) <;> omega
  unfold LucasPair.total price LucasBridge.total
  rw [mul_add,mul_one,← mul_assoc,ht]
  ring

/-- 任意切段的整数账单。只有奇数列数下、段长至少二时才有节省。 -/
theorem split_fee (K N : ℕ) (ls : List ℕ) :
    (ls.map (LucasPair.total K N)).sum = (ls.map (LucasBridge.total K N)).sum +
      (N%2)*(ls.map (fun l => l/2)).sum*cost (bits K) N := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,ih,saving K N a]
    ring

/-- 下列仅核对选中路径的预算。A 中计入换帧、装带、其他运算和退出等其余步骤。 -/
theorem due_iff (K N L A H V c d : ℕ) :
    H + (LucasBridge.total K N L + A) + 9 ≤ V+c+d ↔
      H+9+A+L+((L*N+1)/2)*((12*K+8)*N+4) ≤ V+c+d := by
  rw [total_eq]
  omega

theorem octant_16384 (L : ℕ) :
    (LucasBridge.total 16384 9 L ≤ 131072^2/2 ↔ L ≤ 1078) ∧
    (LucasBridge.total 16384 9 L ≤ 11*131072^2/20 ↔ L ≤ 1186) ∧
    (166318246 + LucasBridge.total 16384 9 L + 9 ≤ 11453802336 + 49153 ↔ L ≤ 1417) := by
  rw [total_eq]
  norm_num
  omega

theorem one_pass_floor (K N L : ℕ) (hN : 2 ≤ N) :
    L * cost (bits K) N + L ≤ LucasBridge.total K N L := by
  have h : L*2 ≤ L*N := Nat.mul_le_mul_left _ hN
  unfold LucasBridge.total trips
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl

/-- 每个含奇数轮的段要补一个半组。分段位置也参与计费。 -/
def padding (N : ℕ) (ls : List ℕ) := (ls.map (fun l => l*N%2)).sum

theorem segments_eq (K N : ℕ) (ls : List ℕ) :
    2*(ls.map (LucasBridge.total K N)).sum =
      (ls.sum*N + padding N ls)*cost (bits K) N + 2*ls.sum := by
  have one (l : ℕ) : 2*trips (l*N) = l*N + l*N%2 := by unfold trips; omega
  induction ls with
  | nil => simp [padding]
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,mul_add,ih,List.sum_cons,
      show padding N (l::ls) = l*N%2 + padding N ls by rfl,
      LucasBridge.total,mul_add,← mul_assoc,one]
    ring

/-- 对比任意 h 次旧全宽平方的算术收费，左边包含新段的读带费。
    不假设实际拒绝路径必定经过这些段。 -/
theorem charge_iff (K N h : ℕ) (ls : List ℕ) :
    h*LucasSweep.bill K N ≤ (ls.map (LucasBridge.total K N)).sum ↔
      2*h*N*cost (bits K) N ≤
        (ls.sum*N + padding N ls)*cost (bits K) N + 2*ls.sum := by
  rw [← segments_eq,LucasSweep.bill,
    show 2*h*N*cost (bits K) N = 2*(h*(N*cost (bits K) N)) by ring]
  omega

theorem charge_16384 (L : ℕ) :
    902*LucasSweep.bill 16384 9 ≤ LucasBridge.total 16384 9 L ↔ 1804 ≤ L := by
  rw [total_eq]
  norm_num [LucasSweep.bill,cost,bits]
  omega

end BitRace.EF.Criterion.LucasBridge
