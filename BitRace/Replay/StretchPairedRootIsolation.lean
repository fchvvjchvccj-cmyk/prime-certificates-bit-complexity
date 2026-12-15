import BitRace.Replay.StretchPairedConvergent

/-!
Binary isolation of the one signed cubic left by the paired terminal.

The first two quadratics of Cubic.Found remain unchanged. For its other
arm this file uses exactly one checked Band and at most three candidates.
A low-bit candidate is never treated as an integer root: both Cubic.Root
and Cubic.Integral are checked on the original parameters.

The branch counter counts surviving parity choices, not machine ticks.
The separate 36 h^2 bit-stack bound is for a preloaded inner kernel.
It does not include entry, coefficient formation or normalization, original
word checks, the two old quadratics, the order evidence or the whole
Code / Runs implementation. This file does not assert that time bound.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.RootIsolation

open Cubic

variable {A R T D Q U E F M n C i : ℕ} {W : ZMod n}

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def value (p : Row) (x : ℤ) := p.a + p.b*x + p.c*x^2 + p.d*x^3

abbrev Primitive (p : Row) :=
  p.a % 2 ≠ 0 ∨ p.b % 2 ≠ 0 ∨ p.c % 2 ≠ 0 ∨ p.d % 2 ≠ 0

/-- Formal degree modulo two. The odd constant has no admissible digit. -/
def rank (p : Row) : ℕ :=
  if p.d % 2 = 0 then
    if p.c % 2 = 0 then
      if p.b % 2 = 0 then 0 else 1
    else 2
  else 3

/-- Multiplicity of zero modulo two on a primitive row. -/
def debit (p : Row) : ℕ :=
  if p.a % 2 = 0 then
    if p.b % 2 = 0 then
      if p.c % 2 = 0 then 3 else 2
    else 1
  else 0

def shift (p : Row) : Row :=
  ⟨p.a+p.b+p.c+p.d, p.b+2*p.c+3*p.d, p.c+3*p.d, p.d⟩

theorem shift_value (p : Row) (x : ℤ) : value (shift p) x = value p (x+1) := by
  unfold value shift
  ring

theorem rank_cap (p : Row) : rank p ≤ 3 := by
  unfold rank
  split
  · split
    · split <;> decide
    · decide
  · decide

theorem rank_two (p : Row) (d : p.d%2=0) : rank p ≤ 2 := by
  unfold rank
  rw [ite_eq_left d]
  split
  · split <;> decide
  · decide

theorem rank_one (p : Row) (d : p.d%2=0) (c : p.c%2=0) : rank p ≤ 1 := by
  unfold rank
  rw [ite_eq_left d,ite_eq_left c]
  split <;> decide

theorem debit_pos (p : Row) (a : p.a%2=0) : 1 ≤ debit p := by
  unfold debit
  rw [ite_eq_left a]
  split
  · split <;> decide
  · decide

theorem debit_two (p : Row) (a : p.a%2=0) (b : p.b%2=0) : 2 ≤ debit p := by
  unfold debit
  rw [ite_eq_left a,ite_eq_left b]
  split <;> decide

theorem parity (a : ℤ) : a%2=0 ∨ a%2=1 := by omega

/-- Each table case is a closed implication on four binary digits.
Both the primitiveness and the common multiplicity bound are checked. -/
theorem digits (p : Row) :
    Primitive p → Primitive (shift p) ∧ debit p + debit (shift p) ≤ rank p := by
  have ea : (shift p).a%2 =
      (((p.a%2+p.b%2)%2+p.c%2)%2+p.d%2)%2 := by
    change (p.a+p.b+p.c+p.d)%2 = _
    rw [Int.add_emod (p.a+p.b+p.c) p.d 2, Int.add_emod (p.a+p.b) p.c 2,
      Int.add_emod p.a p.b 2]
  have eb : (shift p).b%2 =
      ((p.b%2+((2:ℤ)%2*(p.c%2))%2)%2+((3:ℤ)%2*(p.d%2))%2)%2 := by
    change (p.b+2*p.c+3*p.d)%2 = _
    rw [Int.add_emod (p.b+2*p.c) (3*p.d) 2, Int.add_emod p.b (2*p.c) 2,
      Int.mul_emod 2 p.c 2, Int.mul_emod 3 p.d 2]
  have ec : (shift p).c%2 = (p.c%2+((3:ℤ)%2*(p.d%2))%2)%2 := by
    change (p.c+3*p.d)%2 = _
    rw [Int.add_emod p.c (3*p.d) 2, Int.mul_emod 3 p.d 2]
  have ed : (shift p).d%2 = p.d%2 := rfl
  unfold Primitive debit rank
  simp only [ea,eb,ec,ed]
  rcases parity p.a with a|a <;> rcases parity p.b with b|b <;>
    rcases parity p.c with c|c <;> rcases parity p.d with d|d
  all_goals simp only [a,b,c,d]
  all_goals decide

theorem debit_le (p : Row) (hp : Primitive p) : debit p ≤ rank p :=
  (Nat.le_add_right _ _).trans (digits p hp).2

/-- A common content is possible under Nearby even if a particular
convergent already happens to be reduced. -/
def halve (p : Row) : Row := ⟨p.a/2,p.b/2,p.c/2,p.d/2⟩

def strip : ℕ → Row → Row
  | 0,p => p
  | k+1,p => if Primitive p then p else strip k (halve p)

theorem halve_value (p : Row) (h : ¬Primitive p) (x : ℤ) :
    value p x = 2 * value (halve p) x := by
  unfold Primitive at h
  have a : p.a = 2*(p.a/2) := by omega
  have b : p.b = 2*(p.b/2) := by omega
  have c : p.c = 2*(p.c/2) := by omega
  have d : p.d = 2*(p.d/2) := by omega
  calc
    value p x = 2*(p.a/2) + 2*(p.b/2)*x + 2*(p.c/2)*x^2 + 2*(p.d/2)*x^3 := by
      unfold value
      rw [← a, ← b, ← c, ← d]
    _ = 2 * value (halve p) x := by unfold value halve; ring

theorem strip_primitive (k : ℕ) (p : Row) (pos : 0 < p.d) (lim : p.d < 2^k) :
    Primitive (strip k p) := by
  induction k generalizing p with
  | zero => rw [pow_zero] at lim; omega
  | succ k ih =>
    rw [strip]
    split
    · assumption
    rename_i h
    unfold Primitive at h
    rw [pow_succ] at lim
    apply ih
    · change 0 < p.d/2
      omega
    · change p.d/2 < 2^k
      omega

theorem strip_root (k : ℕ) (p : Row) (x : ℤ) (hit : value p x = 0) :
    value (strip k p) x = 0 := by
  induction k generalizing p with
  | zero => exact hit
  | succ k ih =>
    rw [strip]
    split
    · exact hit
    rename_i h
    apply ih
    rw [halve_value p h x] at hit
    omega

/-- From P(2X), divide by precisely 2, 4 or 8. If the selected digit
is one, the caller applies this operation to shift p. -/
def descend (p : Row) : Row :=
  if p.a%4=0 ∧ p.b%2=0 then
    if p.a%8=0 ∧ p.b%4=0 ∧ p.c%2=0 then ⟨p.a/8,p.b/4,p.c/2,p.d⟩
    else ⟨p.a/4,p.b/2,p.c,2*p.d⟩
  else ⟨p.a/2,p.b,2*p.c,4*p.d⟩

theorem descend_spec (p : Row) (hp : Primitive p) (even : p.a%2=0) :
    Primitive (descend p) ∧ rank (descend p) ≤ debit p := by
  unfold descend
  split
  · rename_i e4
    split
    · rename_i e8
      constructor
      · have d : p.d%2≠0 := by
          unfold Primitive at hp
          omega
        exact Or.inr (Or.inr (Or.inr d))
      · have eq : debit p = 3 := by
          unfold debit
          rw [ite_eq_left even,ite_eq_left e4.2,ite_eq_left e8.2.2]
        rw [eq]
        exact rank_cap _
    · constructor
      · change p.a/4%2≠0 ∨ p.b/2%2≠0 ∨ p.c%2≠0 ∨ 2*p.d%2≠0
        omega
      · let q : Row := ⟨p.a/4,p.b/2,p.c,2*p.d⟩
        have ub := rank_two q (by change 2*p.d%2=0; omega)
        exact ub.trans (debit_two p even e4.2)
  · constructor
    · change p.a/2%2≠0 ∨ p.b%2≠0 ∨ 2*p.c%2≠0 ∨ 4*p.d%2≠0
      omega
    · let q : Row := ⟨p.a/2,p.b,2*p.c,4*p.d⟩
      have ub := rank_one q (by change 4*p.d%2=0; omega) (by change 2*p.c%2=0; omega)
      exact ub.trans (debit_pos p even)

theorem factor_step (p q : Row) (x k : ℤ) (positive : 0 < k)
    (hit : value p (2*x) = 0) (ha : k*q.a = p.a) (hb : k*q.b = 2*p.b)
    (hc : k*q.c = 4*p.c) (hd : k*q.d = 8*p.d) : value q x = 0 := by
  have eq : k * value q x = 0 := by
    calc
      k * value q x = k*q.a + k*q.b*x + k*q.c*x^2 + k*q.d*x^3 := by unfold value; ring
      _ = value p (2*x) := by rw [ha,hb,hc,hd]; unfold value; ring
      _ = 0 := hit
  exact (mul_eq_zero.mp eq).resolve_left positive.ne'

theorem descend_hit (p : Row) (x : ℤ) (hit : value p (2*x) = 0) :
    p.a % 2 = 0 ∧ value (descend p) x = 0 := by
  have form : p.a + 2*(p.b*x + 2*p.c*x^2 + 4*p.d*x^3) = 0 := by
    rw [← hit]
    unfold value
    ring
  have even : p.a%2=0 := by omega
  refine ⟨even,?_⟩
  unfold descend
  split
  · split
    · apply factor_step p _ x 8 (by decide) hit <;> dsimp only <;> omega
    · apply factor_step p _ x 4 (by decide) hit <;> dsimp only <;> omega
  · apply factor_step p _ x 2 (by decide) hit <;> dsimp only <;> omega

structure Layer where
  xs : List ℕ
  moves : ℕ

def arm (later : Row → Layer) (p : Row) (b : ℕ) : Layer :=
  if p.a%2=0 then
    let w := later (descend p)
    ⟨w.xs.map (fun i => 2*i+b), w.moves + 1⟩
  else ⟨[],0⟩

def join (u v : Layer) : Layer := ⟨u.xs ++ v.xs,u.moves+v.moves⟩

/-- At depth zero a parity check is only a filter, not exact evaluation. -/
def scan : ℕ → Row → Layer
  | 0,p => if p.a%2=0 then ⟨[0],0⟩ else ⟨[],0⟩
  | h+1,p => join (arm (scan h) p 0) (arm (scan h) (shift p) 1)

theorem arm_size (h : ℕ) (p : Row) (b : ℕ) (hp : Primitive p)
    (ih : ∀ q : Row, Primitive q →
      (scan h q).xs.length ≤ rank q ∧ (scan h q).moves ≤ h*rank q) :
    (arm (scan h) p b).xs.length ≤ debit p ∧
    (arm (scan h) p b).moves ≤ (h+1)*debit p := by
  unfold arm
  split
  · rename_i e
    obtain ⟨prim,le⟩ := descend_spec p hp e
    obtain ⟨count,bill⟩ := ih _ prim
    have w := Nat.mul_le_mul_left h le
    have one := debit_pos p e
    change ((scan h (descend p)).xs.map (fun i => 2*i+b)).length ≤ debit p ∧
      (scan h (descend p)).moves + 1 ≤ (h+1)*debit p
    rw [List.length_map,Nat.add_mul,one_mul]
    omega
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem scan_size (h : ℕ) (p : Row) (hp : Primitive p) :
    (scan h p).xs.length ≤ rank p ∧ (scan h p).moves ≤ h*rank p := by
  induction h generalizing p with
  | zero =>
    rw [scan]
    split
    · rename_i e
      exact ⟨(debit_pos p e).trans (debit_le p hp),Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨a,b⟩ := arm_size h p 0 hp ih
    obtain ⟨c,d⟩ := arm_size h _ 1 (digits p hp).1 ih
    have le := (digits p hp).2
    have e := Nat.mul_le_mul_left (h+1) le
    rw [Nat.mul_add] at e
    rw [scan]
    simp only [join,List.length_append]
    exact ⟨(Nat.add_le_add a c).trans le,(Nat.add_le_add b d).trans e⟩

theorem arm_contains (h x bit : ℕ) (p : Row) (hx : x < 2^h)
    (hit : value p (2*(x:ℤ)) = 0)
    (ih : ∀ q : Row, ∀ t : ℕ, t < 2^h → value q t = 0 → t ∈ (scan h q).xs) :
    2*x+bit ∈ (arm (scan h) p bit).xs := by
  obtain ⟨even,hv⟩ := descend_hit p x hit
  rw [arm,ite_eq_left even]
  exact List.mem_map.mpr ⟨x,ih _ x hx hv,rfl⟩

theorem scan_contains (h : ℕ) (p : Row) (x : ℕ)
    (hx : x < 2^h) (hit : value p x = 0) : x ∈ (scan h p).xs := by
  induction h generalizing p x with
  | zero =>
    rw [pow_zero] at hx
    have zero : x = 0 := by omega
    subst x
    have eq : p.a = 0 := by simpa [value] using hit
    simp [scan,eq]
  | succ h ih =>
    rw [pow_succ] at hx
    have lt : x/2 < 2^h := by omega
    rw [scan]
    apply List.mem_append.mpr
    by_cases e : x%2 = 0
    · left
      have r : (x:ℤ) = 2*((x/2 : ℕ) : ℤ) := by omega
      rw [r] at hit
      have f := arm_contains h _ 0 p lt hit ih
      rwa [show 2*(x/2)+0 = x by omega] at f
    · right
      have r : (x:ℤ) = 2*((x/2 : ℕ) : ℤ)+1 := by omega
      rw [r,← shift_value] at hit
      have f := arm_contains h _ 1 (shift p) lt hit ih
      rwa [show 2*(x/2)+1 = x by omega] at f

/-- Difference of the two sides of the actual upstream Root. -/
def coefficients (A T Q U E F M : ℕ) : Row :=
  ⟨-(M:ℤ),(Q:ℤ)*T+U-(A:ℤ)*M,(F:ℤ)-E,Q⟩

theorem equation :
    Root A T Q U E F M i ↔ value (coefficients A T Q U E F M) i = 0 := by
  unfold Root
  rw [← Int.ofNat_inj]
  simp only [value,coefficients,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  constructor <;> intro h <;> linarith only [h]

def batch (A T D Q U E F M : ℕ) : Layer :=
  scan (D/2).size (strip Q.size (coefficients A T Q U E F M))

theorem batch_size (q : 0<Q) :
    (batch A T D Q U E F M).xs.length ≤ 3 ∧
      (batch A T D Q U E F M).moves ≤ 3*(D/2).size := by
  have p : Primitive (strip Q.size (coefficients A T Q U E F M)) := by
    apply strip_primitive
    · change 0 < (Q:ℤ)
      omega
    · change (Q:ℤ) < 2^Q.size
      exact_mod_cast Nat.lt_size_self Q
  obtain ⟨width,bill⟩ := scan_size (D/2).size _ p
  have cap := rank_cap (strip Q.size (coefficients A T Q U E F M))
  refine ⟨width.trans cap,?_⟩
  rw [Nat.mul_comm 3]
  exact bill.trans (Nat.mul_le_mul_left _ cap)

theorem batch_contains (lo : i ≤ D/2) (root : Root A T Q U E F M i) :
    i ∈ (batch A T D Q U E F M).xs :=
  scan_contains _ _ _ (lt_of_le_of_lt lo (Nat.lt_size_self _))
    (strip_root Q.size _ _ (equation.mp root))

def exactTest (A T D Q U E F M i : ℕ) : Bool :=
  @decide (0 < i ∧ i≤D/2 ∧ Root A T Q U E F M i ∧ Integral Q U M i)
    (by unfold Root Integral; infer_instance)

theorem exactTest_spec :
    exactTest A T D Q U E F M i = true ↔
      0 < i ∧ i≤D/2 ∧ Root A T Q U E F M i ∧ Integral Q U M i := by
  unfold exactTest Root Integral
  exact decide_eq_true_iff

/-- A negative numerator may be clipped to zero here only because the
full signed Band comparison is performed on the output. -/
def slot (A T D Q E F : ℕ) :=
  (Q*T+Q*(D/2)^2+F*(D/2)-(2*Q+E))/A

theorem slot_eq (large : 64≤A) (budget : T^3≤A^4)
    (near : Nearby A R (limit A T) Q U E F)
    (band : Band A T (limit A T) Q E F M) :
    M = slot A T (limit A T) Q E F := by
  let D := limit A T
  let z := Q*T+Q*(D/2)^2+F*(D/2)
  have a : 0<A := by omega
  have top : A*M+2*Q+E ≤ z := band.2.2
  have le : M ≤ slot A T D Q E F := by
    change M ≤ (z-(2*Q+E))/A
    rw [Nat.le_div_iff_mul_le a,Nat.mul_comm M A]
    omega
  have low := Nat.mul_le_mul_left A le
  have hi : A*slot A T D Q E F ≤ z-(2*Q+E) := by
    rw [Nat.mul_comm A]
    exact Nat.div_mul_le_self _ _
  apply oneSlot large budget near band
  change Band A T D Q E F (slot A T D Q E F)
  refine ⟨band.1,?_,?_⟩
  · have lb : Q*T+Q+F ≤ A*M+Q*D+E*(D/2) := band.2.1
    omega
  · change A*slot A T D Q E F+2*Q+E ≤ z
    omega

def late (A T D Q U E F : ℕ) : Bool :=
  let m := slot A T D Q E F
  @decide (Band A T D Q E F m) (by unfold Band; infer_instance) &&
    (batch A T D Q U E F m).xs.any (exactTest A T D Q U E F m)

theorem late_iff (large : 64≤A) (budget : T^3≤A^4)
    (near : Nearby A R (limit A T) Q U E F) :
    late A T (limit A T) Q U E F = true ↔
    ∃ m x : ℕ, Band A T (limit A T) Q E F m ∧ 0<x ∧ x≤limit A T/2 ∧
      Root A T Q U E F m x ∧ Integral Q U m x := by
  simp only [late,Bool.and_eq_true,decide_eq_true_iff,List.any_eq_true,exactTest_spec]
  constructor
  · rintro ⟨band,x,_,checks⟩
    exact ⟨_,x,band,checks⟩
  · rintro ⟨m,x,band,px,lim,root,intg⟩
    have eq := slot_eq large budget near band
    subst m
    exact ⟨band,x,batch_contains lim root,px,lim,root,intg⟩

/-- The old k=0,1 quadratics are deliberately left visible. -/
def hit (A R T D Q U E F : ℕ) : Prop :=
  (∃ x k : ℕ, 0<x ∧ x<R+A*k ∧ k≤1 ∧ x*(R+A*k)+k=T+x^2) ∨ late A T D Q U E F = true

theorem hit_iff (large : 64≤A) (budget : T^3≤A^4)
    (near : Nearby A R (limit A T) Q U E F) :
    hit A R T (limit A T) Q U E F ↔ Found A R T (limit A T) Q U E F := by
  unfold hit Found
  exact or_congr Iff.rfl (late_iff large budget near)

theorem terminal (big : 1<n) (large : 64≤A) (budget : T^3≤A^4)
    (eq : n-1=A*C) (decomp : C=R+A*T) (rle : R≤A)
    (nonzero : W ≠ 0) (rows : Interval.Rows A W) :
    let c := Convergent.choose A R (limit A T)
    n.Prime ↔ ¬hit A R T (limit A T) c.q c.u c.e c.f :=
  (Convergent.terminal big large budget eq decomp rle nonzero rows).trans
    (not_congr (hit_iff large budget (Convergent.generated (D:=limit A T) rle).1).symm)

theorem late_at (s : slot A T D Q E F = M) :
    late A T D Q U E F = true ↔
      Band A T D Q E F M ∧ ∃ x ∈ (batch A T D Q U E F M).xs,
        0<x ∧ x≤D/2 ∧ Root A T Q U E F M x ∧ Integral Q U M x := by
  subst M
  simp only [late,Bool.and_eq_true,decide_eq_true_iff,List.any_eq_true,exactTest_spec]

/-- Same low seven bits, same integral digit, different exact result. -/
theorem same_low_control :
    limit 4096 16515 = 4 ∧ limit 4096 16643 = 4 ∧
    value (coefficients 4096 16515 1 0 128 0 4) 1 % 128 = 0 ∧
    value (coefficients 4096 16643 1 0 128 0 4) 1 % 128 = 0 ∧
    1 ∈ (batch 4096 16643 4 1 0 128 0 4).xs ∧
    late 4096 16515 4 1 0 128 0 = true ∧
    late 4096 16643 4 1 0 128 0 = false := by
  have good := late_at (U:=0) (show slot 4096 16515 4 1 128 0 = 4 by decide +kernel)
  have bad := late_at (U:=0) (show slot 4096 16643 4 1 128 0 = 4 by decide +kernel)
  have root : Root 4096 16515 1 0 128 0 4 1 := by unfold Root; decide +kernel
  have yes := good.mpr ⟨by unfold Band; decide +kernel,1,
    batch_contains (D:=4) (by decide) root,by decide,by decide,root,
    by unfold Integral; decide +kernel⟩
  have no : late 4096 16643 4 1 0 128 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨_,x,_,pos,le,hr,_⟩ := bad.mp t
    have possible : x=1 ∨ x=2 := by omega
    rcases possible with h|h
    · subst x
      exact (show ¬Root 4096 16643 1 0 128 0 4 1 by unfold Root; decide +kernel) hr
    · subst x
      exact (show ¬Root 4096 16643 1 0 128 0 4 2 by unfold Root; decide +kernel) hr
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,yes,no⟩

theorem triple_control :
    limit 4096 32780 = 8 ∧
    (batch 4096 32780 8 1 0 6 0 8).xs = [2] ∧
    (batch 4096 32780 8 4 0 24 0 32).xs = [2] ∧
    late 4096 32780 8 1 0 6 0 = true ∧
    late 4096 32780 8 4 0 24 0 = true := by
  have t := late_at (U:=0) (show slot 4096 32780 8 1 6 0 = 8 by decide +kernel)
  have u := late_at (U:=0) (show slot 4096 32780 8 4 24 0 = 32 by decide +kernel)
  have x : (batch 4096 32780 8 1 0 6 0 8).xs = [2] := by decide +kernel
  have y : (batch 4096 32780 8 4 0 24 0 32).xs = [2] := by decide +kernel
  refine ⟨by decide +kernel,x,y,t.mpr ?_,u.mpr ?_⟩
  · exact ⟨by unfold Band; decide +kernel,2,by rw [x]; exact List.mem_cons_self,
      by unfold Root Integral; decide +kernel⟩
  · exact ⟨by unfold Band; decide +kernel,2,by rw [y]; exact List.mem_cons_self,
      by unfold Root Integral; decide +kernel⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.RootIsolation
