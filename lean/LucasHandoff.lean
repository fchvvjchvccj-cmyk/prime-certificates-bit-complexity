import LucasStop

/-! 交接发生在低位前缀仍驻留时。跨界命中只清高位后缀，或让后继
    在自己的去程中忽略旧工作轨。两种接口都不收取虚拟指令。 -/

namespace BitRace.EF.Criterion.LucasHandoff

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair
open LucasCache (span keep Slot)
open LucasStop (Exit Wash erase scrub lag charge)
open LucasStop.Controller (Port Place holds leave Wired)
open LucasWatch (Verdict used flags)

variable {K N n x : ℕ} {S Q : Type} {u a b : Bits} {tree : Tree}
def bill (K H N extra j : ℕ) :=
  charge K H N j + ((if lag extra j N 0 = 1 then cost (bits K) (N-H) else 0) +
    (span K H + (extra+1-j)))

variable (B : LucasPhase.Kernel K)
variable {d : Codec K} {P : Place B S → Cmd (Place B S)} {out : Exit S}

/-- 低位已经清零，同步清理高位时仅存根和模数。 -/
abbrev Clean (K H : ℕ) := {l : List (Digit K × Digit K) // l.length ≤ H}

noncomputable instance (K H : ℕ) : Fintype (Clean K H) :=
  (List.finite_length_le (Digit K × Digit K) H).fintype

def save {H : ℕ} (d : Codec K) (c : Slot K H) : Clean K H :=
  ⟨c.val.map (fun x => ((d.symm x).1,(d.symm x).2.1)),by simpa using c.property⟩

def expand {H : ℕ} (d : Codec K) (c : Clean K H) : Slot K H :=
  ⟨c.val.map (fun x => d (x.1,x.2,0,false)),by simpa using c.property⟩

theorem unpacked {H : ℕ} (d : Codec K) (l : List (Col K)) :
    expand d (save d (keep H (l.map (erase d)))) = keep H (l.map (erase d)) := by
  apply Subtype.ext
  simp [expand,save,keep,Function.comp_def,erase]
  rfl

abbrev Aux (S : Type) := (Clean K B.len × Verdict × Wash K) ⊕ Verdict ⊕ S

def finish (exit : Verdict → S) : Exit (Aux B S) :=
  fun tag f => if tag.2 then .inr (.inl f) else .inr (.inr (exit f))

def wash (out : Exit S) (nextWash : Slot K B.len → Verdict → Wash K → Place B S)
    (d : Codec K) : Port B S := fun c tag f =>
  if tag.1 then nextWash (keep B.len (c.val.map (erase d))) f (.enter false ())
  else leave B out c tag f

def wire (d : Codec K) (exit : Verdict → S) (c : Slot K B.len) (f : Verdict) : Wash K → Place B (Aux B S)
  | .done _ => leave B (finish B exit) c (false,true) f
  | q => .inr (.inl (save d c,f,q))

def program (d : Codec K) (exit : Verdict → S)
    (next : S → Cmd (Place B (Aux B S))) :=
  LucasStop.Controller.program B d (finish B exit) (fun
    | .inl (c,f,q) => command (scrub d) (wire B d exit (expand d c) f) q
    | .inr (.inl f) => .getB (fun o => .inr (finish B exit (false,o.getD false) f))
    | .inr (.inr s) => next s) (wash B (finish B exit) (wire B d exit) d)

structure Local (P : Place B S → Cmd (Place B S)) (d : Codec K) (out : Exit S)
    (w : Slot K B.len → Verdict → Wash K → Place B S) : Prop where
  run : ∀ (l : List (Col K)) f, Connected P (scrub d) (w (keep B.len (l.map (erase d))) f)
  done : ∀ c f, w c f (.done ()) = leave B out c (false,true) f
  pop : ∀ f, P (.inr (out (false,true) f)) =
    .getB (fun o => .inr (out (false,o.getD false) f))

theorem wired (d : Codec K) (exit : Verdict → S)
    (next : S → Cmd (Place B (Aux B S))) :
    Wired B (program B d exit next) d (finish B exit) (wash B (finish B exit) (wire B d exit) d) ∧
    Local B (program B d exit next) d (finish B exit) (wire B d exit) := by
  refine ⟨LucasStop.Controller.wired B _ _ _ _,?_,fun _ _ => rfl,fun _ => rfl⟩
  intro l f s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => simp only [wire,program,LucasStop.Controller.program,unpacked]

variable {w : Slot K B.len → Verdict → Wash K → Place B S}

private theorem pop (g : Local B P d out w) (f : Verdict) (m : ℕ)
    (r : Runs P (.inr (out (false,false) f)) u a b tree) :
    Runs P (.inr (out (false,true) f)) u a (tape m b) (timed (m+1) tree) := by
  induction m with
  | zero =>
    rw [timed_succ]
    exact .getB (g.pop f) r
  | succ m ih =>
    rw [timed_succ]
    apply Runs.getB (g.pop f)
    simpa [tape,List.replicate_succ] using ih

private theorem writeBack {send : Port B S} (h : Wired B P d out send)
    (l : List (Col K)) (hl : B.len ≤ l.length) (tag : Bool × Bool) (f : Verdict)
    (r : Runs P (.inr (out tag f)) u (stack l a) b tree) :
    holds B P u a (fun c => leave B out c tag f) l b (timed (span K B.len) tree) := by
  obtain ⟨hs,hf⟩ := LucasCache.frame (a := a) l hl
  rw [holds,leave,← hs,← List.length_reverse]
  apply LucasStop.Controller.drain B h _ _ _ (by rw [List.length_reverse,hs])
  rw [List.reverse_reverse,← hf]
  exact r

private theorem low (d : Codec K) (l : List (Col K)) :
    keep B.len ((keep B.len l).val.map (erase d)) = keep B.len (l.map (erase d)) := by
  apply Subtype.ext
  simp [keep]

private theorem restore (h : Wired B P d out (wash B out w d)) (g : Local B P d out w)
    (l : List (Col K)) (hl : l.length = N) (hh : B.len ≤ N) (f : Verdict)
    (r : Runs P (.inr (out (false,true) f)) u (stack (l.map (erase d)) a) b tree) :
    holds B P u a (fun c => wash B out w d c (true,true) f) l b
      (timed (cost (bits K) (N-B.len)) (timed (span K B.len) tree)) := by
  have tail := writeBack B h (l.map (erase d)) (by simp; omega) _ _ r
  have he : (l.drop B.len).length = N-B.len := by simp [hl]
  rw [holds,wash,ite_eq_left rfl,low,← he]
  apply both_runs (g.run l f) (l.drop B.len)
  rw [LucasStop.scrubbed,g.done,List.map_drop]
  exact tail

/-- 局部恢复和清空控制带的完整真实费用。 -/
theorem untilCleanOn {v extra : ℕ}
    (h : Wired B P d out (wash B out w d)) (g : Local B P d out w) (e : Full K) (cov : B.Covers e d N) (hk : 5 ≤ K)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs P (.inr (out (false,false) (flags n (v^(2^j))))) u (stack (ready d N z n) a) b tree) :
    Runs P (LucasStop.Controller.load B d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (bill K B.len N extra (used n v extra)) tree) := by
  rw [bill,timed_add,timed_add,timed_add]
  apply LucasStop.Controller.residentOn B h e cov hk hh hN ho hR hu hx hv
  intro j k z hz he
  let f := flags n (v^(2^j))
  have tail : Runs P (.inr (out (false,decide (j ≤ extra)) f)) u (stack (ready d N z n) a)
      ((tape extra b).drop j) (timed (extra+1-j) tree) := by
    by_cases hj : j ≤ extra
    · rw [decide_eq_true hj,show extra+1-j=extra-j+1 by omega]
      have ht : (tape extra b).drop j = tape (extra-j) b := by
        simp [tape,List.drop_append_of_le_length (by simpa using hj : j ≤ (List.replicate extra true).length)]
      rw [ht]
      exact pop B g _ _ (r z hz he)
    · have heq : j = extra+1 := by have hle := (LucasWatch.used_le n v extra).2; unfold j at *; omega
      rw [decide_eq_false hj,show extra+1-j=0 by omega,
        show (tape extra b).drop j=b by simp [heq,tape,List.drop_append]]
      exact r z hz he
  change holds B P u a (fun c => wash B out w d c (decide (k = 1),decide (j ≤ extra)) f)
    (LucasSweep.input e d N z n k) ((tape extra b).drop j)
    (timed (if k = 1 then cost (bits K) (N-B.len) else 0) (timed (span K B.len) (timed (extra+1-j) tree)))
  by_cases hit : k = 1
  · have hj : j ≤ extra := by unfold k lag at hit; split at hit <;> omega
    rw [decide_eq_true hj] at tail ⊢
    rw [ite_eq_left hit,decide_eq_true hit]
    apply restore B h g _ (trajectoryStep e d (by omega : 0 < n) hR hz (by omega : k < N)).1 hh
    rw [LucasStop.erase_input]
    exact tail
  · have hzero : k = 0 := by unfold k lag at *; split_ifs at * <;> omega
    rw [ite_eq_right hit,decide_eq_false hit,hzero]
    exact writeBack B h (ready d N z n) (by rw [LucasCache.size]; omega) _ _ tail

theorem untilClean (B : LucasPhase.Driver K) {v extra : ℕ}
    {d : Codec K} {P : Place B.kernel S → Cmd (Place B.kernel S)} {out : Exit S}
    {w : Slot K B.len → Verdict → Wash K → Place B.kernel S}
    (h : Wired B.kernel P d out (wash B.kernel out w d)) (g : Local B.kernel P d out w) (e : Full K) (hk : 5 ≤ K)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs P (.inr (out (false,false) (flags n (v^(2^j))))) u (stack (ready d N z n) a) b tree) :
    Runs P (LucasStop.Controller.load B.kernel d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (bill K B.len N extra (used n v extra)) tree) :=
  untilCleanOn B.kernel h g e (B.covers e d hh) hk hh hN ho hR hu hx hv r

/-- 跨界命中时准确少搬两列的去程和回程，其他路径同价。 -/
theorem reduction (K N t j : ℕ) (hn : 2 ≤ N) :
    LucasStop.cleanCost K N t j = bill K 2 N t j +
      (if lag t j N 0 = 1 then 8*(3*K+2) else 0) := by
  have he : cost (bits K) N = cost (bits K) (N-2) + 8*(3*K+2) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2+m-2=m by omega]
    unfold cost bits
    ring
  unfold LucasStop.cleanCost bill LucasStop.charge LucasCache.total
  rw [he]
  split <;> omega

/-- 对整个段长区间，清带且恢复标准帧的费用始终不高于原先跑满。 -/
theorem no_loss (K H N t j : ℕ) (hn : 2 ≤ N) (hj : j ≤ t+1) :
    bill K H N t j ≤ LucasCache.total K H N (t+1) := by
  by_cases he : j ≤ t
  · have ha : trips (j*N)+1 ≤ trips ((t+1)*N) := by
      have := Nat.mul_le_mul_right N he
      rw [add_mul,one_mul]
      unfold trips
      omega
    have hb := Nat.mul_le_mul_right (cost (bits K) (N-H)) ha
    rw [add_mul,one_mul] at hb
    unfold bill LucasStop.charge LucasCache.total
    split <;> omega
  · have hlast : j = t+1 := by omega
    subst j
    simp [bill,lag,LucasStop.charge,LucasCache.total,add_assoc]

theorem width :
    bill 16384 2 9 1 1 = 8454514 ∧
    bill 16384 3 9 1 1 = 7373126 ∧
    bill 7 2 3 1 1 = 382 ∧
    bill 5 2 5 1 1 = 902 := by
  decide

/-- 后继去程在读取每列时直接屏蔽旧工作轨。回程完全照常。 -/
def adapt (d : Codec K) (g : Bool → Rule Q (bits K)) (dir : Bool) : Rule Q (bits K) :=
  if dir then g true else fun q c => g false q (erase d c)

theorem fused (e : Full K) (d : Codec K) (g : Bool → Rule Q (bits K))
    (q : Q) (N x n i : ℕ) :
    both (adapt d g) q (LucasSweep.input e d N x n i) =
      both g q (ready d N x n) := by
  have hw (l : List (Col K)) (p : Q) :
      walk (adapt d g false) p l = walk (g false) p (l.map (erase d)) := by
    induction l generalizing p with
    | nil => rfl
    | cons c cs ih =>
      simp only [walk,List.map_cons,show adapt d g false p c = g false p (erase d c) by rfl,ih]
  simp only [both,hw,LucasStop.erase_input]
  rfl

/-- 可直接接到已回写的保留出口。任何从低到高读入再回扫的后继，
    只付自己的往返费，同时拿到与标准输入相同的状态和输出。 -/
theorem follow {A : Type} {p : A → Cmd A} {link : PC Q (bits K) → A}
    {g : Bool → Rule Q (bits K)} (h : Connected p (adapt d g) link)
    (e : Full K) (q : Q) (N x n i : ℕ)
    (r : let y := both g q (ready d N x n)
         Runs p (link (.done y.1)) u (stack y.2 a) b tree) :
    Runs p (link (.enter false q)) u (stack (LucasSweep.input e d N x n i) a) b
      (timed (cost (bits K) N) tree) := by
  have hl : (LucasSweep.input e d N x n i).length = N := by
    rw [← List.length_map (f := erase d),LucasStop.erase_input,LucasCache.size]
  conv => rhs; rw [← hl]
  apply both_runs h
  rw [fused]
  exact r

/-- 示例后继为下一次平方的首块，要求乘数、模数与缩放兼容。 -/
theorem nextBlock {A : Type} {p : A → Cmd A} {link : PC (Mont.State K) (bits K) → A}
    (h : Connected p (adapt d (LucasSweep.step d)) link) (e : Full K)
    (hN : 1 < N) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (i : ℕ)
    (r : ∀ q : Mont.State K, q.mark = false → boot false q.prior = LucasSweep.init K x 1 →
      Runs p (link (.done q)) u (stack (LucasSweep.input e d N x n 1) a) b tree) :
    Runs p (link (.enter false (boot true 0))) u (stack (LucasSweep.input e d N x n i) a) b
      (timed (cost (bits K) N) tree) := by
  apply follow h e
  have hw := (trajectoryStep e d hn hR hx (by omega : 0 < N)).2
  rw [ite_eq_right (by omega : ¬0+1=N)] at hw
  simp only [LucasSweep.init,LucasSweep.input,ite_true,decide_true,zero_add] at hw
  dsimp only
  rw [hw.2.2]
  exact r _ hw.1 hw.2.1

/-- 增加一列后，装卸多付两列单向费用，每趟省去四列单向费用。 -/
theorem extra (K H N t j : ℕ) (hh : H < N) (hj : 1 ≤ j) :
    let q := trips (j*N) + if lag t j N 0 = 1 then 1 else 0
    bill K H N t j = bill K (H+1) N t j + (4*q-2)*(3*K+2) := by
  have ht : 1 ≤ trips (j*N) := by
    have := Nat.mul_pos hj (show 0 < N by omega)
    unfold trips
    omega
  have hc : cost (bits K) (N-H) = cost (bits K) (N-(H+1)) + 4*(3*K+2) := by
    rw [show N-H=N-(H+1)+1 by omega]
    unfold cost bits
    ring
  dsimp only
  unfold bill LucasStop.charge span
  rw [hc,Nat.sub_mul,show bits K+1=3*K+2 by unfold bits; omega]
  have hq (r : ℕ) : 2*(3*K+2) ≤ 4*(trips (j*N)+r)*(3*K+2) :=
    Nat.mul_le_mul_right _ (by omega)
  split <;> rw [← Nat.add_sub_assoc (hq _)] <;> apply Nat.eq_sub_of_add_eq <;> ring

/-- 三列版的扫描存储类型精确增加一列。该等式不含装卸和调度地址。 -/
theorem memory (K : ℕ) :
    Fintype.card (LucasThin.two K).extend.Mem =
      2^(3*K+1) * Fintype.card (LucasThin.Stored K) := by
  change Fintype.card (Col K × LucasThin.Stored K) = _
  have h : Fintype.card (Col K) = Fintype.card (Fin (bits K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (bits K))
  rw [Fintype.card_prod,h,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rfl

theorem limits (L : ℕ) :
    (LucasCache.total 16384 3 9 L ≤ 131072^2/2 ↔ L ≤ 1618) ∧
    (LucasCache.total 16384 3 9 L ≤ 11*131072^2/20 ↔ L ≤ 1779) ∧
    (166318246 + LucasCache.total 16384 3 9 L + 9 ≤ 11453802336 + 49153 ↔ L ≤ 2126) ∧
    (902*LucasSweep.bill 16384 9 ≤ LucasCache.total 16384 3 9 L ↔ 2706 ≤ L) := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals
    norm_num [LucasSweep.bill,cost,bits]
    omega

end BitRace.EF.Criterion.LucasHandoff
