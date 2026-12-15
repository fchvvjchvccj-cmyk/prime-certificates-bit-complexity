import BitRace.Replay.StretchPairedUnified

/-!
A physical port for the accumulator-free single-side test, with the same
two coin tracks. The finite wheel and the division bank are run, not
postulated. Only the downstream residual clock and its table remain
parameters. Their exact obligations are stated in Service and the two
deadline lemmas. No implementation of that arithmetic table is asserted.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Port

open Finset Replay Coupled Intake Turn Bank Divide

variable {Q : Type} {n p : ℕ}

def payment (n : ℕ) (work : Bits → ℕ) (z : Bits) :=
  if 1296 ≤ n ∧ n.Coprime 210 then Divide.load n work z else 6*n.size+1

def final (n : ℕ) (work : Bits → ℕ) (z : Bits) :=
  wait (payment n work z) (Relay.verdict n z)

def tree (n : ℕ) (work : Bits → ℕ) := feed n.bits (final n work)

def Service (q : Q) (K : Later 0 Q) (n : ℕ) (work : Bits → ℕ) : Prop :=
  ∀ (z : Bits) (s : Debt) (r : Flow 0) (out : List Cell), z.length=2*n.size →
    Cut n z s r out → Runs (Divide.linked q K) (leave s r q)
      [] [] (mount out) (wait (work z) (Unified.fromRows n out))

theorem closed (z : Bits) (no : ¬ Eligible n) : test n z = Relay.verdict n z := by
  by_cases h : n < 1296
  · rw [test,Relay.verdict,ite_eq_left h,ite_eq_left h]
  have reject : test n z=false := by
    rw [test,ite_eq_right h,Bool.eq_false_iff]
    exact fun ok => no (primePass (Coupled.secure ok) (by omega))
  have bad : Relay.verdict n z=false :=
    Bool.eq_false_iff.mpr (fun ok => no (primePass (Relay.sound ok) (by omega)))
  exact reject.trans bad.symm

theorem installed (q : Q) (K : Later 0 Q) (work : Bits → ℕ)
    (svc : Eligible n → Service q K n work) :
    Runs (Divide.linked q K) (rd none) n.bits [] [] (tree n work) := by
  let steps := Bank.machine (base none) (Divide.code q K)
  apply handoff (dseek (mark 0) none) (table (.first init) steps)
  intro z h
  rw [Nat.size_eq_bits_len] at h
  unfold final payment
  by_cases ok : Eligible n
  · rw [ite_eq_left (show 1296 ≤ n ∧ n.Coprime 210 from ok)]
    apply rotate (.first init) steps z (work z+(14*n.size+1)+(10*n.size+1))
      (Relay.verdict n z) h
    rw [routed _ ok]
    obtain ⟨s,cs,desc,_,front⟩ := physical (base none) (Divide.code q K)
      (show 0<n from lt_of_lt_of_le (by decide : 0<1296) ok.1) z h
    obtain ⟨r,out,cut,_,post⟩ := activePass q K desc
    have run := svc ok z s r out h cut
    rw [Unified.wired ok.1 cut] at run
    exact front _ _ (post _ _ run)
  rw [ite_eq_right (show ¬ (1296 ≤ n ∧ n.Coprime 210) from ok),← Nat.zero_add (6*n.size+1)]
  apply rotate (.first init) steps z 0 (Relay.verdict n z) h
  rw [blocked _ z ok,closed z ok]
  exact Runs.halt rfl

theorem width (work : Bits → ℕ) {z : Bits} (h : z ∈ (tree n work).leaves) :
    z.length=2*n.size := by
  rw [← Nat.size_eq_bits_len]
  exact fixed (T := final n work) (fun _ => (charged _ _).1) h

theorem exactLeaf (work : Bits → ℕ) {z : Bits} (h : z.length=2*n.size) :
    z ∈ (tree n work).leaves ∧ (tree n work).accept z = Relay.verdict n z ∧
    (tree n work).time z = (payment n work z+1)+(6*n.size+1) := by
  have w : z.length=2*n.bits.length := by rw [Nat.size_eq_bits_len,h]
  obtain ⟨l,t,a⟩ := runPrefix n.bits z [] (final n work) w
  rw [List.append_nil] at l t a
  rw [Nat.size_eq_bits_len] at t
  obtain ⟨u,v,j⟩ := charged (payment n work z) (Relay.verdict n z)
  refine ⟨l.mpr ?_,a.trans j,t.trans (congrArg (·+(6*n.size+1)) v)⟩
  rw [final,u]
  exact mem_singleton_self _

theorem complete (hp : p.Prime) (work : Bits → ℕ) : ∃ z, (tree p work).accept z=true := by
  obtain ⟨W,h,all⟩ := Relay.winning hp
  have pos := Nat.two_pow_pos (2*p.size)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
  exact ⟨tape p v, (exactLeaf work (readback v).2).2.1.trans (all v hv)⟩

theorem safe (work : Bits → ℕ) (z : Bits) (h : (tree n work).accept z=true) :
    n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size := by
  have e := width work (Tree.accepted_leaf h)
  have pr := Relay.sound ((exactLeaf work e).2.1.symm.trans h)
  have big := Nat.size_pos.mpr pr.pos
  refine ⟨pr,by omega,?_⟩
  unfold budget
  rw [e]
  nlinarith

def good (n : ℕ) (work : Bits → ℕ) :=
  (tree n work).leaves.filter fun z => (tree n work).accept z=true

theorem mass (hp : p.Prime) (work : Bits → ℕ) :
    1<4*((good p work).sum weight) := by
  obtain ⟨W,count,all⟩ := Relay.winning hp
  have incl : W.image (tape p) ⊆ good p work := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨m,e,_⟩ := exactLeaf work (readback v).2
    exact mem_filter.mpr ⟨m,e.trans (all v hv)⟩
  have low : 1 < 4*((W.image (tape p)).sum weight) := by
    rw [sum_image (distinct p).injOn]
    simp only [weight,show ∀ v : TwoWords p, (tape p v).length=2*p.size from fun v =>
      (readback v).2,sum_const,nsmul_eq_mul]
    rw [← mul_assoc,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast count
  exact low.trans_le (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg incl (by intros; unfold weight; positivity)) (by norm_num))

theorem clocks (work : Bits → ℕ) {z : Bits} (h : z ∈ (tree n work).leaves) :
    (Eligible n → (tree n work).time z+z.length = work z+38*n.size+5) ∧
    (¬Eligible n → (tree n work).time z+z.length = 14*n.size+3) := by
  have l := width work h
  rw [(exactLeaf work l).2.2,l,payment]
  constructor
  · intro ok
    rw [ite_eq_left (show 1296 ≤ n ∧ n.Coprime 210 from ok)]
    change work z+(14*n.size+1)+(10*n.size+1)+(6*n.size+1)+1+(6*n.size+1)+2*n.size=_
    omega
  intro bad
  rw [ite_eq_right (show ¬ (1296 ≤ n ∧ n.Coprime 210) from bad)]
  omega

def rate (n : ℕ) (work : Bits → ℕ) :=
  (∑ z ∈ (tree n work).leaves, weight z * (((tree n work).time z+z.length : ℕ) : ℚ)) /
    ((good n work).sum weight)

def mean (n : ℕ) (work : Bits → ℕ) :=
  ∑ z ∈ (tree n work).leaves, weight z * (work z : ℚ)

theorem price (hp : p.Prime) (work : Bits → ℕ) :
    rate p work < 4*(mean p work + (38*(p.size : ℚ)+5)) := by
  have h := mass hp work
  have hw : 0 < (good p work).sum weight := by linarith
  have nonneg : 0 ≤ mean p work := by
    apply sum_nonneg
    intro z _
    unfold weight
    positivity
  have bound : (∑ z ∈ (tree p work).leaves,
      weight z * (((tree p work).time z+z.length : ℕ) : ℚ)) ≤
      mean p work + (38*(p.size : ℚ)+5) := by
    conv => rhs; rhs; rw [← one_mul (38*(p.size : ℚ)+5),← (tree p work).mass_one,sum_mul]
    rw [mean,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
    have cm : (tree p work).time z+z.length ≤ work z+38*p.size+5 := by
      obtain ⟨a,b⟩ := clocks work hz
      by_cases e : Eligible p
      · exact (a e).le
      rw [b e]
      omega
    rw [← add_assoc]
    exact_mod_cast cm
  rw [rate,div_lt_iff₀ hw]
  have t := mul_lt_mul_of_pos_left h
    (by positivity : 0 < mean p work + (38*(p.size : ℚ)+5))
  rw [mul_one] at t
  exact bound.trans_lt (t.trans_eq (by ring))

/-- Potential lower bound for every legal path, not a single chosen chain. -/
theorem potential (b k : ℕ) (xs : List ℕ) (valid : path b xs) :
    2*b^2 ≤ 3*bill b xs k + 8192 := by
  induction xs generalizing b with
  | nil =>
    have hb := valid.1
    simp at hb
    have a := Nat.pow_le_pow_left hb 2
    omega
  | cons y ys ih =>
    have edge := valid.2 (b,y) (by simp [edges])
    have tail : path y ys := by
      refine ⟨?_,?_⟩
      · have last := valid.1
        rw [List.getLast?_cons_cons,List.getLast?_cons] at last
        rw [List.getLast?_cons]
        exact last
      intro e he
      apply valid.2
      exact (show e ∈ (b,y)::edges y ys from List.mem_cons.mpr (.inr he))
    have step : b/2+2 ≤ y := edge.2.1
    have aa := Nat.mul_le_mul_left b (show b ≤ 2*(y-1+k) by omega)
    have bb := Nat.pow_le_pow_left (show b≤2*y by omega) 2
    have p : 2*b^2 ≤ 3*(b*(y-1+k))+2*y^2 := by nlinarith only [aa,bb]
    have t := ih y tail
    change 2*b^2 ≤ 3*(b*(y-1+k)+bill y ys k)+8192
    omega

theorem generatorDeadline (hp : p.Prime) (work : Bits → ℕ)
    (large : 4096 ≤ p.size) (avg : 7*mean p work ≤ (p.size : ℚ)^2)
    (xs : List ℕ) (valid : path p.size xs) : rate p work < (bill p.size xs 1 : ℚ) := by
  have lo : 2*(p.size : ℚ)^2 ≤ 3*(bill p.size xs 1 : ℚ)+8192 := by
    exact_mod_cast potential p.size 1 xs valid
  have b : (4096:ℚ) ≤ (p.size:ℚ) := by exact_mod_cast large
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (p.size:ℚ))
  nlinarith only [price hp work,avg,lo,b,c]

theorem verifierDeadline (work : Bits → ℕ) (large : 4096 ≤ n.size)
    (cap : Eligible n → ∀ z : Bits, z.length=2*n.size → 2*work z ≤ n.size^2)
    (xs : List ℕ) (valid : path n.size xs) (c : Bits) :
    (tree n work).time c + 1 < bill n.size xs 0 := by
  obtain ⟨z,hz,dom⟩ := (tree n work).dominated c
  have l := width work hz
  obtain ⟨run,stop⟩ := clocks work hz
  by_cases ok : Eligible n
  · have ht : (tree n work).time c + 1 ≤ work z + 36*n.size + 6 := by
      have := run ok
      omega
    have b := Nat.mul_le_mul_left n.size large
    nlinarith only [ht,cap ok z l,large,b,potential n.size 0 xs valid]
  have := stop ok
  have e := firstEdge n.size (by omega) xs valid
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Port
