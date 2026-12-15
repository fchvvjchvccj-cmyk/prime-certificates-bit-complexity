import BitRace.Replay.StretchPairedFour

/-!
The generator and verifier use the same control table, including rejection
on zero coordinates and the compressed d=2 pass. The residual service is
still an explicit obligation, not an extra instruction. The bounds are
conditional on its weighted generator time and pointwise verifier time.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Rewire

open Finset Replay Coupled Intake Turn Bank

variable {Q : Type} {n p k : ℕ}

section Table

variable (q : Q) (K : Four.More Q) (e : Addr (Four.PC Q) ≃ Fin (k+1))

theorem compressed (gen : Bool) (s : Debt) (m : Four.Mark) (v : Cell) (i : Fin 4) :
    compile e (Four.linked q K) gen (e (active (Four.readPC s m))) =
      (4,false,fun r => e (active (Four.get q s m Divide.blank 0 r))) ∧
    compile e (Four.linked q K) gen (e (active (Four.sendPC s m v i))) =
      (5,selectBit v ⟨i.val,by omega⟩,fun _ => e (active (Four.advance s m v i))) := by
  rw [compile_at,compile_at]
  exact ⟨rfl,rfl⟩

theorem coins (c : Bool) (gen : Bool) :
    (compile e (Four.linked q K) gen (e (active (left none)))).1=2 ∧
    (compile e (Four.linked q K) gen (e (active (left none)))).2.2 (some c)=
      e (if gen then emit c (left (some c)) else active (left (some c))) ∧
    (compile e (Four.linked q K) gen (e (active (right none)))).1=2 ∧
    (compile e (Four.linked q K) gen (e (active (right none)))).2.2 (some c)=
      e (if gen then emit c (right (some c)) else active (right (some c))) ∧
    ∀ t, compile e (Four.linked q K) gen (e (emit c t))=
      (7,c,fun _ => e (active t)) := by
  simp only [compile_at]
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

def Stops (t : Four.PC Q) (y : Bool) :=
  compile e (Four.linked q K) true (e (active t))=(0,y,fun _ => e (active t)) ∧
  compile e (Four.linked q K) false (e (active t))=
    (2,false,fun v => e (finish (y && v.isNone)))

theorem stopBoth (s : Debt) (y : Bool) :
    Stops q K e (Four.dead s) false ∧ Stops q K e (enter (stop y)) y ∧
    compile e (Four.linked q K) false (e (finish y))=(0,y,fun _ => e (finish y)) := by
  simp only [Stops,compile_at]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

end Table

def payment (n : ℕ) (work : Bits → ℕ) (z : Bits) :=
  if 1296 ≤ n ∧ n.Coprime 210 then
    Four.workAt n work z+(11*n.size+1)+(10*n.size+1)+(6*n.size+1)
  else 6*n.size+1

def final (n : ℕ) (work : Bits → ℕ) (z : Bits) :=
  wait (payment n work z) (Fibres.verdict n z)

def tree (n : ℕ) (work : Bits → ℕ) := feed n.bits (final n work)

theorem closed (z : Bits) (no : ¬ Eligible n) : test n z = Fibres.verdict n z := by
  by_cases h : n < 1296
  · rw [test,Fibres.verdict,ite_eq_left h,ite_eq_left h]
  have reject : test n z=false := by
    rw [test,ite_eq_right h,Bool.eq_false_iff]
    exact fun ok => no (primePass (Coupled.secure ok) (by omega))
  have bad : Fibres.verdict n z=false :=
    Bool.eq_false_iff.mpr (fun ok => no (primePass (Fibres.sound n z ok) (by omega)))
  exact reject.trans bad.symm

theorem installed (q : Q) (K : Four.More Q) (work : Bits → ℕ)
    (svc : Eligible n → Four.Service q K n work) :
    Runs (Four.linked q K) (rd none) n.bits [] [] (tree n work) := by
  let steps := Bank.machine (Four.start Four.empty) (Four.code q K)
  apply handoff (dseek (mark 0) none) (table (.first init) steps)
  intro z h
  rw [Nat.size_eq_bits_len] at h
  unfold final payment
  by_cases ok : Eligible n
  · rw [ite_eq_left (show 1296 ≤ n ∧ n.Coprime 210 from ok)]
    apply rotate (.first init) steps z (Four.workAt n work z+(11*n.size+1)+(10*n.size+1))
      (Fibres.verdict n z) h
    rw [routed _ ok]
    obtain ⟨s,cs,desc,_,front⟩ := physical (Four.start Four.empty) (Four.code q K)
      (show 0<n from lt_of_lt_of_le (by decide : 0<1296) ok.1) z h
    exact front _ _ (Four.pass q K work ok (svc ok) h desc)
  rw [ite_eq_right (show ¬ (1296 ≤ n ∧ n.Coprime 210) from ok),← Nat.zero_add (6*n.size+1)]
  apply rotate (.first init) steps z 0 (Fibres.verdict n z) h
  rw [blocked _ z ok,closed z ok]
  exact Runs.halt rfl

theorem width (work : Bits → ℕ) {z : Bits} (h : z ∈ (tree n work).leaves) :
    z.length=2*n.size := by
  rw [← Nat.size_eq_bits_len]
  exact fixed (T := final n work) (fun _ => (charged _ _).1) h

theorem exactLeaf (work : Bits → ℕ) {z : Bits} (h : z.length=2*n.size) :
    z ∈ (tree n work).leaves ∧ (tree n work).accept z = Fibres.verdict n z ∧
    (tree n work).time z = (payment n work z+1)+(6*n.size+1) := by
  have w : z.length=2*n.bits.length := by rw [Nat.size_eq_bits_len,h]
  obtain ⟨l,t,a⟩ := runPrefix n.bits z [] (final n work) w
  rw [List.append_nil] at l t a
  rw [Nat.size_eq_bits_len] at t
  obtain ⟨u,v,j⟩ := charged (payment n work z) (Fibres.verdict n z)
  refine ⟨l.mpr ?_,a.trans j,t.trans (congrArg (·+(6*n.size+1)) v)⟩
  rw [final,u]
  exact mem_singleton_self _

def scale (p : ℕ) : ℕ := if p%32=1 then 4 else 2

theorem winning (hp : p.Prime) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size) < scale p*W.card ∧
      ∀ v ∈ W, Fibres.verdict p (tape p v)=true := by
  by_cases h : p%32=1
  · rw [scale,ite_eq_left h]
    exact Fibres.quarter hp
  rw [scale,ite_eq_right h]
  exact Fibres.majority hp h

theorem complete (hp : p.Prime) (work : Bits → ℕ) : ∃ z, (tree p work).accept z=true := by
  obtain ⟨W,h,all⟩ := Fibres.quarter hp
  have pos := Nat.two_pow_pos (2*p.size)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
  exact ⟨tape p v, (exactLeaf work (readback v).2).2.1.trans (all v hv)⟩

theorem safe (work : Bits → ℕ) (z : Bits) (h : (tree n work).accept z=true) :
    n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size := by
  have e := width work (Tree.accepted_leaf h)
  have pr := Fibres.sound n z ((exactLeaf work e).2.1.symm.trans h)
  have big := Nat.size_pos.mpr pr.pos
  refine ⟨pr,by omega,?_⟩
  unfold budget
  rw [e]
  nlinarith

def good (n : ℕ) (work : Bits → ℕ) :=
  (tree n work).leaves.filter fun z => (tree n work).accept z=true

theorem mass (hp : p.Prime) (work : Bits → ℕ) :
    1<(scale p:ℚ)*((good p work).sum weight) := by
  obtain ⟨W,count,all⟩ := winning hp
  have incl : W.image (tape p) ⊆ good p work := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨m,e,_⟩ := exactLeaf work (readback v).2
    exact mem_filter.mpr ⟨m,e.trans (all v hv)⟩
  have low : 1 < (scale p:ℚ)*((W.image (tape p)).sum weight) := by
    rw [sum_image (distinct p).injOn]
    simp only [weight,show ∀ v : TwoWords p, (tape p v).length=2*p.size from fun v =>
      (readback v).2,sum_const,nsmul_eq_mul]
    rw [← mul_assoc,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast count
  exact low.trans_le (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg incl (by intros; unfold weight; positivity)) (by positivity))

theorem clocks (work : Bits → ℕ) {z : Bits} (h : z ∈ (tree n work).leaves) :
    (Eligible n → (tree n work).time z+z.length = Four.workAt n work z+35*n.size+5) ∧
    (¬Eligible n → (tree n work).time z+z.length = 14*n.size+3) := by
  have l := width work h
  rw [(exactLeaf work l).2.2,l,payment]
  constructor
  · intro ok
    rw [ite_eq_left (show 1296 ≤ n ∧ n.Coprime 210 from ok)]
    omega
  intro bad
  rw [ite_eq_right (show ¬ (1296 ≤ n ∧ n.Coprime 210) from bad)]
  omega

theorem verifierClocks (work : Bits → ℕ) (c : Bits) :
    ∃ z : Bits, z.length=2*n.size ∧
      (Eligible n → (tree n work).time c+1 ≤ Four.workAt n work z+33*n.size+6) ∧
      (¬Eligible n → (tree n work).time c+1 ≤ 12*n.size+4) := by
  obtain ⟨z,hz,dom⟩ := (tree n work).dominated c
  have l := width work hz
  obtain ⟨a,b⟩ := clocks work hz
  exact ⟨z,l,fun ok => by have := a ok;omega,fun bad => by have := b bad; omega⟩

def rate (n : ℕ) (work : Bits → ℕ) :=
  (∑ z ∈ (tree n work).leaves, weight z * (((tree n work).time z+z.length : ℕ) : ℚ)) /
    ((good n work).sum weight)

def mean (n : ℕ) (work : Bits → ℕ) :=
  ∑ z ∈ (tree n work).leaves, weight z * (Four.workAt n work z : ℚ)

theorem price (hp : p.Prime) (work : Bits → ℕ) :
    rate p work < (scale p:ℚ)*(mean p work + (35*(p.size : ℚ)+5)) := by
  have h := mass hp work
  have hw : 0 < (good p work).sum weight := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (scale p:ℚ)) bad
    linarith
  have nonneg : 0 ≤ mean p work := by
    apply sum_nonneg
    intro z _
    unfold weight
    positivity
  have bound : (∑ z ∈ (tree p work).leaves,
      weight z * (((tree p work).time z+z.length : ℕ) : ℚ)) ≤
      mean p work + (35*(p.size : ℚ)+5) := by
    conv => rhs; rhs; rw [← one_mul (35*(p.size : ℚ)+5),← (tree p work).mass_one,sum_mul]
    rw [mean,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
    have cm : (tree p work).time z+z.length ≤ Four.workAt p work z+35*p.size+5 := by
      obtain ⟨a,b⟩ := clocks work hz
      by_cases e : Eligible p
      · exact (a e).le
      rw [b e]
      omega
    rw [← add_assoc]
    exact_mod_cast cm
  rw [rate,div_lt_iff₀ hw]
  have t := mul_lt_mul_of_pos_left h
    (by positivity : 0 < mean p work + (35*(p.size : ℚ)+5))
  rw [mul_one] at t
  exact bound.trans_lt (t.trans_eq (by ring))

theorem generatorDeadline (hp : p.Prime) (work : Bits → ℕ)
    (large : 1600 ≤ p.size) (avg : 7*((scale p : ℚ)*mean p work) ≤ 4*(p.size : ℚ)^2)
    (xs : List ℕ) (valid : path p.size xs) : rate p work < (bill p.size xs 1 : ℚ) := by
  have lo : 2*(p.size : ℚ)^2 ≤ 3*(bill p.size xs 1 : ℚ)+8192 := by
    exact_mod_cast Port.potential p.size 1 xs valid
  have b : (1600:ℚ) ≤ (p.size:ℚ) := by exact_mod_cast large
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (p.size:ℚ))
  have upper : (scale p : ℚ) ≤ 4 := by rw [scale]; split <;> norm_num
  have limit := mul_le_mul_of_nonneg_right upper (by positivity : 0 ≤ 35*(p.size:ℚ)+5)
  nlinarith only [price hp work,avg,lo,b,c,limit]

theorem verifierDeadline (work : Bits → ℕ) (large : 280 ≤ n.size)
    (cap : Eligible n → ∀ z : Bits, z.length=2*n.size → Four.viable n z → 2*work z ≤ n.size^2)
    (xs : List ℕ) (valid : path n.size xs) (c : Bits) :
    (tree n work).time c + 1 < bill n.size xs 0 := by
  obtain ⟨z,l,run,stopTime⟩ := verifierClocks (n := n) work c
  by_cases ok : Eligible n
  · have ht := run ok
    have capAt : 2*Four.workAt n work z ≤ n.size^2 := by
      rw [Four.workAt]
      split
      · exact cap ok z l (by assumption)
      simp
    have b := Nat.mul_le_mul_left n.size large
    nlinarith only [ht,capAt,large,b,Port.potential n.size 0 xs valid]
  have := stopTime ok
  have e := firstEdge n.size (by omega) xs valid
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Rewire
