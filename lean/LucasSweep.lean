import BitRace.EF.Criterion.MontLive

/-!
连续蒙哥马利平方。每列只保留被平方数、模数、累积量和一个标记位。
去程沿用原模乘的乘加约化，回程锁存下一个乘数块，末轮直接写下次输入。
四轨编码 e 只用于模拟证明，不属于三轨机器的输入。
-/

namespace BitRace.EF.Criterion.LucasSweep

open BitRace.Replay Sweep MulDigit

abbrev Triple (K : ℕ) := Digit K × Digit K × Digit K × Bool
def bits (K : ℕ) := 3*K+1
abbrev Codec (K : ℕ) := Triple K ≃ Column (bits K)
abbrev Full (K : ℕ) := Lane K ≃ Column (width K)

theorem codec_exists (K : ℕ) : Nonempty (Codec K) := by
  apply Fintype.card_eq.mp
  have he : Fintype.card (Column (bits K)) = Fintype.card (Fin (bits K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (bits K))
  rw [he, Fintype.card_fun]
  simp only [Triple, Digit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← mul_assoc]
  rw [bits, pow_succ, mul_comm 3 K, pow_mul]
  ring

variable {K N x y n t m i : ℕ}

/-- 入口栈不带热点。第一次去程在最低列注入它。 -/
def ready (d : Codec K) : ℕ → ℕ → ℕ → List (Column (bits K))
  | 0, _, _ => []
  | j+1, v, p => d (digit K v, digit K p, 0, false) :: ready d j (v/2^K) (p/2^K)

def boot (seed : Bool) (a : Digit K) : Mont.State K :=
  { Mont.initial K with part := a, mark := seed }

def send (q : Mont.State K) (w : Triple K) : Mont.State K × Triple K :=
  let (v,p,z,h) := w
  let seed := q.fresh && q.mark
  let r := Mont.send (if seed then Mont.initial K else q)
    (if seed then v else q.part, v, p, z, seed || h)
  (r.1,r.2.2)

def back (q : Mont.State K) (w : Triple K) : Mont.State K × Triple K :=
  let (v,p,z,h) := w
  let r := Mont.back q (if h then v else q.prior,v,p,z,h)
  (r.1, if q.mark then (digit K q.carry.val,p,0,false) else r.2.2)

def step (d : Codec K) (dir : Bool) : Rule (Mont.State K) (bits K) :=
  fun q c => if dir then
    let r := back q (d.symm (revCol c))
    (r.1,revCol (d r.2))
  else
    let r := send q (d.symm c)
    (r.1,d r.2)

def pack (e : Full K) (d : Codec K) (last : Bool) (c : Column (width K)) :=
  let (_,v,p,z,h) := e.symm c
  d (if last then (z,p,0,false) else (v,p,z,h))

private def pick (e : Full K) (a : Digit K) : List (Column (width K)) → Digit K
  | [] => a
  | c :: cs =>
    let (_,v,_,_,h) := e.symm c
    if h then v else pick e a cs

private theorem pick_rows (e : Full K) (a : Digit K) (hi : i < N) :
    pick e a (rows e N x y n t (2^i)) = digit K (y/(2^K)^i) := by
  induction N generalizing x y n t i with
  | zero => omega
  | succ N ih =>
    cases i with
    | zero => simp [rows,pick,lane]
    | succ i =>
      simp only [rows,pick,lane,Equiv.symm_apply_apply,pow_succ' 2,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]
      simpa [pow_succ' (2^K), ← Nat.div_div_eq_div_mul] using
        ih (x := x/2^K) (y := y/2^K) (n := n/2^K) (t := t/2^K) (i := i) (by omega)

private theorem reset (e : Full K) (d : Codec K) (N x y n t : ℕ) :
    (rows e N x y n t 0).map (pack e d true) = ready d N t n := by
  induction N generalizing x y n t with
  | zero => rfl
  | succ N ih => simp [rows,pack,lane,ready,ih]

private theorem tail_send (e : Full K) (d : Codec K) (q : Mont.State K)
    (hf : q.fresh = false) (cs : List (Column (width K))) :
    walk (step d false) q (cs.map (pack e d false)) =
      let r := walk (Mont.forward e) q cs
      (r.1, r.2.map (pack e d false)) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨a,v,p,z,h⟩,rfl⟩ := e.surjective c
    let r := Mont.send q (a,v,p,z,h)
    have hs : step d false q (pack e d false (e (a,v,p,z,h))) =
        (r.1,pack e d false (e r.2)) := by
      simp [step,pack,send,r,Mont.send,Mont.select,hf]
    have hu : Mont.forward e q (e (a,v,p,z,h)) = (r.1,e r.2) := by simp [Mont.forward,r]
    simp only [List.map_cons,walk,hs,hu,ih r.1 (by rfl)]

def input (e : Full K) (d : Codec K) (N x n i : ℕ) :=
  if i = 0 then ready d N x n else (Mont.frame e N x x n i).map (pack e d false)

def init (K x i : ℕ) :=
  boot (decide (i = 0)) (if i = 0 then (0 : Digit K) else digit K (x/(2^K)^i))

private theorem forward (e : Full K) (d : Codec K) (hi : i < N) :
    walk (step d false) (init K x i) (input e d N x n i) =
      let r := walk (Mont.forward e) (Mont.initial K) (Mont.frame e N x x n i)
      (r.1,r.2.map (pack e d false)) := by
  cases N with
  | zero => omega
  | succ N =>
    cases i with
    | zero =>
      have hr (v p : ℕ) :
          ready d N v p = (rows e N v v p 0 0).map (pack e d false) := by
        induction N generalizing v p with
        | zero => rfl
        | succ N ih => simp [ready,rows,pack,lane,ih,digit]
      simp only [input,ite_true,ready,hr,init,Mont.frame,pow_zero,Nat.div_one,Mont.running,
        rows,walk,Mont.forward,Equiv.symm_apply_apply,List.map_cons]
      rw [tail_send e d _ (by rfl)]
      simp [pack,lane,step,send,boot,Mont.initial,Mont.send,Mont.select,digit]
    | succ i =>
      simp only [input,Nat.succ_ne_zero,ite_false,init,Mont.frame,rows,List.map_cons,walk,
        Mont.forward,Equiv.symm_apply_apply]
      rw [tail_send e d _ (by rfl)]
      simp [pack,lane,step,send,boot,Mont.initial,Mont.send,Mont.select]

private def ret {w : ℕ} (g : Rule (Mont.State K) w) (q : Mont.State K)
    (cs : List (Column w)) :=
  let u := walk g q (flip cs)
  (u.1,flip u.2)

private theorem ret_cons {w : ℕ} (g : Rule (Mont.State K) w) (q : Mont.State K)
    (c : Column w) (cs : List (Column w)) :
    ret g q (c :: cs) =
      let r := ret g q cs
      let h := g r.1 (revCol c)
      (h.1,revCol h.2 :: r.2) := by
  have endStep (s : Mont.State K) (l : List (Column w)) :
      walk g s (l ++ [revCol c]) =
        let u := walk g s l
        let v := g u.1 (revCol c)
        (v.1,u.2 ++ [v.2]) := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => simp only [List.cons_append,walk,ih]
  simp [ret,Sweep.flip,endStep]

private theorem backward (e : Full K) (d : Codec K) (q : Mont.State K)
    (cs : List (Column (width K))) :
    let v := ret (Mont.reverse e) q cs
    let w := ret (step d true) q (cs.map (pack e d false))
    v.1.mark = q.mark ∧ w.1 = {v.1 with prior := pick e q.prior v.2} ∧
      w.2 = v.2.map (pack e d q.mark) := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨a,v,p,z,h⟩,rfl⟩ := e.surjective c
    obtain ⟨hm,hs,hw⟩ := ih
    simp only [List.map_cons,ret_cons,hs,hw,Mont.reverse,step,Mont.rev_rev,
      Equiv.symm_apply_apply,ite_true,pack,back,Mont.back,hm,pick]
    exact ⟨trivial,rfl,rfl⟩

private theorem simulate (e : Full K) (d : Codec K) (hi : i < N) :
    let v := both (Mont.rule e) (Mont.initial K) (Mont.frame e N x x n i)
    let w := both (step d) (init K x i) (input e d N x n i)
    w.1.mark = v.1.mark ∧ (∃ a, w.1.prior = pick e a v.2) ∧
      w.2 = v.2.map (pack e d v.1.mark) := by
  let f := walk (Mont.forward e) (Mont.initial K) (Mont.frame e N x x n i)
  let g := walk (step d false) (init K x i) (input e d N x n i)
  have hg : g = (f.1,f.2.map (pack e d false)) := forward e d hi
  let v := ret (Mont.reverse e) f.1 f.2
  change (ret (step d true) g.1 g.2).1.mark = v.1.mark ∧
    (∃ a, (ret (step d true) g.1 g.2).1.prior = pick e a v.2) ∧
    (ret (step d true) g.1 g.2).2 = v.2.map (pack e d v.1.mark)
  rw [hg]
  obtain ⟨hm,hs,hw⟩ := backward e d f.1 f.2
  dsimp only
  unfold v
  rw [hs,hm,hw]
  exact ⟨rfl,⟨_,rfl⟩,rfl⟩

abbrev Place (K : ℕ) := PC (Mont.State K) (bits K)
def start (K : ℕ) : Place K := .enter false (boot true 0)
def bill (K N : ℕ) := N * cost (bits K) N

theorem bill_eq (K N : ℕ) : bill K N = (12*K+8)*N^2+4*N := by
  unfold bill bits cost
  ring

theorem saving (K N : ℕ) : Mont.bill K N = bill K N + 4*K*N^2 := by
  rw [Mont.bill_eq,bill_eq]
  ring

variable {S : Type} {P : S → Cmd S} {d : Codec K} {ι : Place K → S} {exit : S}
  {u a b : Bits} {tree : Tree}

structure Wired (P : S → Cmd S) (d : Codec K) (ι : Place K → S) (exit : S) : Prop where
  inside : Connected P (step d) ι
  next : ∀ q : Mont.State K,
    ι (.done q) = if q.mark then exit else ι (.enter false (boot false q.prior))

/-- 逐轮的显式帧和控制状态，允许后继在下一列选择第二个乘数块。 -/
theorem trajectoryStep (e : Full K) (d : Codec K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hx : x < 2*n) (hi : i < N) :
    let w := both (step d) (init K x i) (input e d N x n i)
    (input e d N x n i).length = N ∧
    (if i+1=N then w.1.mark = true ∧ w.2 = ready d N (Mont.running K n x x N) n
     else w.1.mark = false ∧ boot false w.1.prior = init K x (i+1) ∧
       w.2 = input e d N x n (i+1)) := by
  dsimp only
  obtain ⟨hm,⟨c,hc⟩,hw⟩ := simulate (x := x) (n := n) e d hi
  obtain ⟨hv,hf⟩ := Mont.round e hn hR hx hx hi
  rw [hv] at hc hw
  refine ⟨?_,?_⟩
  · unfold input
    split
    · rw [← reset e d N 0 0 n x,List.length_map,length_rows]
    · rw [Mont.frame,List.length_map,length_rows]
  · rw [hm,hw]
    split
    next he =>
      rw [hf.mpr he,he,Mont.finish _ _ _ (by omega),reset]
      exact ⟨rfl,rfl⟩
    next he =>
      have hlt : i+1 < N := by omega
      rw [Bool.eq_false_iff.mpr (fun h => he (hf.mp h)),hc,Mont.frame,pick_rows e c hlt]
      simp [init,input,Mont.frame]

/-- 对外给出每个往返的完整转移，供在回写时附加有限状态检查。 -/
theorem trajectory (d : Codec K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) :
    ∃ (q : ℕ → Mont.State K) (cs : ℕ → List (Column (bits K))),
      q 0 = boot true 0 ∧ cs 0 = ready d N x n ∧
      ∀ i, i < N →
        let w := both (step d) (q i) (cs i)
        (cs i).length = N ∧
        (if i+1=N then w.1.mark = true ∧ w.2 = ready d N (Mont.running K n x x N) n
         else w.1.mark = false ∧ boot false w.1.prior = q (i+1) ∧ w.2 = cs (i+1)) := by
  obtain ⟨e⟩ := MulDigit.codec_exists K
  refine ⟨init K x,input e d N x n,rfl,by simp [input],?_⟩
  exact fun _ hi => trajectoryStep e d hn hR hx hi

/-- 允许接在相同往返序列上的其他控制器复用归纳与计时。 -/
theorem runTrajectory (d : Codec K) (hN : 0 < N) (hn : 0 < n)
    (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (G : Mont.State K → List (Column (bits K)) → ℕ → Prop)
    (one : ∀ q l t, l.length = N →
      let w := both (step d) q l
      (w.1.mark = true → w.2 = ready d N (Mont.running K n x x N) n ∧ t = 0) →
      (w.1.mark = false → G (boot false w.1.prior) w.2 t) →
      G q l (cost (bits K) N + t)) :
    G (boot true 0) (ready d N x n) (bill K N) := by
  obtain ⟨q,cs,hq,hc,hs⟩ := trajectory d hn hR hx
  suffices aux : ∀ i, i < N → G (q i) (cs i) ((N-i)*cost (bits K) N) by
    simpa only [hq,hc,Nat.sub_zero,bill] using aux 0 hN
  intro i hi
  induction hi' : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    obtain ⟨hl,hw⟩ := hs i hi
    rw [show j = 1+(N-(i+1)) by omega,add_mul,one_mul]
    apply one _ _ _ hl
    · intro hm
      split at hw
      next he => exact ⟨hw.2,by rw [he,Nat.sub_self,zero_mul]⟩
      next => simp [hm] at hw
    · intro hm
      split at hw
      next => simp [hm] at hw
      next he =>
        rw [hw.2.1,hw.2.2]
        exact ih (N-(i+1)) (by omega) (i := i+1) (by omega) rfl

theorem square (h : Wired P d ι exit) (hN : 0 < N)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (r : ∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*x [MOD n] →
      Runs P exit u (stack (ready d N z n) a) b tree) :
    Runs P (ι (start K)) u (stack (ready d N x n) a) b (timed (bill K N) tree) := by
  obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
  refine runTrajectory d hN (by omega) hR hx
    (fun q l t => Runs P (ι (.enter false q)) u (stack l a) b (timed t tree)) ?_
  intro q l t hl' w last more
  rw [timed_add,← hl']
  apply both_runs h.inside
  rw [h.next]
  split
  next he =>
    obtain ⟨hw,ht⟩ := last he
    rw [hw,ht]
    exact r _ hl hc
  next he => exact more (Bool.eq_false_iff.mpr he)

/-- B 栈顶放 L-1 个真和一个假，每次完整平方后只读一位。 -/
def tape (extra : ℕ) (b : Bits) : Bits := List.replicate extra true ++ false :: b

def total (K N L : ℕ) := L * (bill K N + 1)

theorem total_saving (K N L : ℕ) :
    L * Mont.bill K N + L = total K N L + 4*K*N^2*L := by
  rw [saving,total]
  ring

private theorem decode {v z : ℕ} (ho : Odd n)
    (hv : x ≡ (2^K)^N*v [MOD n]) (hz : (2^K)^N*z ≡ x*x [MOD n]) :
    z ≡ (2^K)^N*v^2 [MOD n] := by
  have hp := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  apply Nat.ModEq.cancel_left_of_coprime hp.symm
  exact (hz.trans (hv.mul hv)).trans (by ring_nf; exact Nat.ModEq.refl _)

def choose (again exit : S) (flag : Option Bool) := if flag.getD false then again else exit

/-- 任意正长度段，输入输出均在同一蒙哥马利域中。输入带和两个栈底均保留。 -/
theorem batch {gate : S} {v extra : ℕ} (h : Wired P d ι gate)
    (hg : P gate = .getB (choose (ι (start K)) exit))
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P exit u (stack (ready d N z n) a) b tree) :
    Runs P (ι (start K)) u (stack (ready d N x n) a) (tape extra b)
      (timed (total K N (extra+1)) tree) := by
  induction extra generalizing x v with
  | zero =>
    rw [total,zero_add,one_mul,timed_add]
    apply square h hN ho hR hx
    intro z hl hz
    rw [timed_succ]
    exact .getB hg (r z hl (by simpa using decode ho hv hz))
  | succ j ih =>
    rw [show total K N (j+1+1) = bill K N + (total K N (j+1)+1) by unfold total; ring,
      timed_add]
    apply square h hN ho hR hx
    intro z hl hz
    rw [timed_succ,tape,List.replicate_succ,List.cons_append]
    apply Runs.getB hg
    apply ih hl (decode ho hv hz)
    intro z' hl' hz'
    apply r z' hl'
    rw [pow_succ' 2 (j+1),pow_mul]
    exact hz'

/-- 计数器放在 B 栈，控制器本身与列数、模数和段长无关。 -/
abbrev Address (K : ℕ) (S : Type) := Option (Place K ⊕ S)

def wire : Place K → Address K S
  | .done q => if q.mark then none else some (.inl (.enter false (boot false q.prior)))
  | p => some (.inl p)

def moduleCode (d : Codec K) (exit : S) (next : S → Cmd (Address K S)) :
    Address K S → Cmd (Address K S)
  | none => .getB (choose (wire (start K)) (some (.inr exit)))
  | some (.inl p) => command (step d) wire p
  | some (.inr s) => next s

theorem module_wired (d : Codec K) (exit : S) (next : S → Cmd (Address K S)) :
    Wired (moduleCode d exit next) d wire none ∧
      moduleCode d exit next none = .getB (choose (wire (start K)) (some (.inr exit))) := by
  refine ⟨⟨?_,fun _ => rfl⟩,rfl⟩
  intro s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

/-- 接到任意实际后继，给出逐条选择带的时间等式。 -/
theorem segment {v extra : ℕ} (d : Codec K) (exit : S) (next : S → Cmd (Address K S))
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs (moduleCode d exit next) (some (.inr exit)) u (stack (ready d N z n) a) b tree) :
    ∃ t, Runs (moduleCode d exit next) (wire (start K)) u
        (stack (ready d N x n) a) (tape extra b) t ∧
      ∀ c, t.time c = tree.time c + total K N (extra+1) := by
  obtain ⟨h,hg⟩ := module_wired d exit next
  exact ⟨_, batch h hg hN ho hR hx hv r, timed_time _ _⟩

/-- A 为三轨额外的组帧、控制带准备、输出转换和保存费用。四轨账单未加整理费。 -/
theorem profitable (K N L A : ℕ) :
    total K N L + A < L * Mont.bill K N ↔ A + L < 4*K*N^2*L := by
  have := total_saving K N L
  omega

/-- 只针对上述排程。即使忽略其余工作，过长的连续平方段也会耗尽给定预算。 -/
theorem over_budget {L b : ℕ} (hb : 0 < b) (hfit : b ≤ K*N) (hL : 15*K < 276*L) :
    15*b^2 < 23*total K N L := by
  have hp : 0 < K*N^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_left (by omega : 0 < K*N))
  calc
    15*b^2 ≤ 15*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfit 2)
    _ = 15*K*(K*N^2) := by ring
    _ < 276*L*(K*N^2) := Nat.mul_lt_mul_of_pos_right hL hp
    _ ≤ 23*total K N L := by rw [total,bill_eq]; nlinarith [Nat.zero_le (L*N^2), Nat.zero_le (L*N)]

/-- 只用这段预算执行平方，忽略准备和后续检查时可容纳的最大段长。 -/
theorem limit_16384 (L : ℕ) :
    23 * total 16384 9 L ≤ 15 * 131072^2 ↔ L ≤ 703 := by
  rw [total,bill_eq]
  norm_num
  omega

end BitRace.EF.Criterion.LucasSweep
