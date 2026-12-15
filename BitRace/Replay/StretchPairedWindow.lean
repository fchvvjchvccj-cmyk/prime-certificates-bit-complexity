import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Two-sided arithmetic certificate. No machine clock, coverage or hit is assumed.
The source of the radical, trace and Frobenius arguments is the private tree
R0005:
lean/LucasPivot, tools/e0a/HiddenTrace, HiddenLocal and HiddenOrder.
The common-factor direction replaces the all-factor premise of
tools/e3/DuoXPack.oneClass. Neither strict time bound follows from this file.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow

variable {n p F H m : ℕ}

theorem radical {E : ℕ} (hn : 1 < n) (bound : ∀ p : ℕ, p.Prime → p ∣ n → n.factorization p ≤ E)
    (t : ℕ) : ¬ n ∣ t^E ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ t := by
  constructor
  · intro bad
    by_contra h
    apply bad
    have nz : n ≠ 0 := by omega
    by_cases z : t = 0
    · obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd hn.ne'
      have pos := (hp.factorization_pos_of_dvd nz div).trans_le (bound p hp div)
      simp [z,zero_pow pos.ne']
    apply (Nat.factorization_le_iff_dvd nz (pow_ne_zero _ z)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases e : n.factorization p = 0
      · simp [e]
      have dv := Nat.dvd_of_factorization_pos e
      have ht : p ∣ t := by by_contra k;exact h ⟨p,hp,dv,k⟩
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact (bound p hp dv).trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd z ht))
    · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  · rintro ⟨p,hp,dv,k⟩ e
    exact k (hp.dvd_of_dvd_pow (dv.trans e))

/-- One shared factor, not a different witness for each dropped exponent. -/
theorem joint {ι : Type} (hn : 1 < n) (s : Finset ι) (t : ι → ZMod n)
    (check : (∏ i ∈ s, t i) ^ (2 ^ Nat.clog 2 n.size) ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n,
      ∀ i ∈ s, ZMod.castHom dv (ZMod p) (t i) ≠ 0 := by
  let : NeZero n := ⟨by omega⟩
  have bound (r : ℕ) (hr : r.Prime) (_ : r ∣ n) :
      n.factorization r ≤ 2 ^ Nat.clog 2 n.size := by
    have h := (hr.pow_dvd_iff_le_factorization (n := n) (by omega)).mpr
      (le_refl (n.factorization r))
    exact (Nat.lt_size.mpr ((Nat.pow_le_pow_left hr.two_le _).trans
      (Nat.le_of_dvd (by omega) h))).le.trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have nz : ¬n ∣ (∏ i ∈ s, (t i).val) ^ (2 ^ Nat.clog 2 n.size) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, Nat.cast_prod]
    simpa only [ZMod.natCast_zmod_val] using check
  obtain ⟨r,hr,dv,ok⟩ := (radical hn bound _).mp nz
  refine ⟨r,hr,dv,fun i hi eq => ok ?_⟩
  have bad : r ∣ (t i).val := by
    have z := congrArg (ZMod.castHom dv (ZMod r)) (ZMod.natCast_zmod_val (t i))
    rw [map_natCast] at z
    exact (ZMod.natCast_eq_zero_iff _ _).mp (z.trans eq)
  exact bad.trans (Finset.dvd_prod_of_mem (fun j => (t j).val) hi)

section Traces

variable {K : Type*} [CommRing K]

def D (y : K) : ℕ → K
  | 0 => 2
  | 1 => y
  | i+2 => y*D y (i+1)-D y i

theorem traceD {x z : K} (unit : x*z=1) (k : ℕ) :
    D (x+z) k=x^k+z^k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [D]; ring
  | one => simp [D]
  | more k ih jh =>
    rw [D,ih,jh,pow_succ,pow_succ,pow_succ,pow_succ]
    linear_combination (x^k+z^k)*unit

theorem mapD {R : Type*} [CommRing R] (f : K →+* R) (x : K) (i : ℕ) :
    f (D x i) = D (f x) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [D, map_ofNat]
  | one => simp [D]
  | more k ih jh => rw [D, map_sub, map_mul, ih, jh, D]

end Traces

section Fields

variable {K : Type*} [Field K]

theorem sign {x v : K} {p : ℕ} [Fact p.Prime] [CharP K p]
    (unit : x*v=1) (stable : (x+v)^p=x+v) :
    orderOf x ∣ p-1 ∨ orderOf x ∣ p+1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [add_pow_char] at stable
  have e : x^p*v^p=1 := by rw [← mul_pow, unit,one_pow]
  have r : (x^p-x)*(x^p-v)=0 := by linear_combination x^p*stable-e+unit
  rcases mul_eq_zero.mp r with t|t
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (show x≠0 by intro h; simp [h] at unit)
    rw [← pow_succ,Nat.sub_add_cancel hp,one_mul]
    exact sub_eq_zero.mp t
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ',sub_eq_zero.mp t,unit]

theorem rootTest {x v : K} (unit : x*v = 1) (i : ℕ) :
    x^i = 1 ↔ D (x+v) i = 2 := by
  rw [traceD unit]
  have m : x^i*v^i = 1 := by rw [← mul_pow,unit,one_pow]
  constructor
  · intro a
    rw [a,one_mul] at m
    rw [a,m]
    norm_num
  · intro a
    have eq : (x^i-1)^2 = 0 := by linear_combination x^i*a - m
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero eq)

theorem traceSide [Fact p.Prime] (odd : Odd p) (t : ZMod p)
    (top : D t H = 2) (low : ∀ q : ℕ, q.Prime → q ∣ H → D t (H/q) ≠ 2) :
    H ∣ p-1 ∨ H ∣ p+1 := by
  let L := AlgebraicClosure (ZMod p)
  let g := algebraMap (ZMod p) L
  have h2 : (2:L) ≠ 0 := by
    intro eq
    have d : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using eq)
    have u := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp d
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (by rw [u]))
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((g t)^2-4) (by decide : 0 < (2:ℕ))
  let x := (g t+w)/2
  let v := (g t-w)/2
  have eq : x+v = g t := by unfold x v; field_simp; ring
  have unit : x*v = 1 := by unfold x v; field_simp; linear_combination -hw
  have st : (x+v)^p = x+v := by rw [eq, ← map_pow, ZMod.pow_card]
  have iffD (i : ℕ) : x^i = 1 ↔ D t i = 2 := by
    rw [rootTest unit,eq,← mapD]
    have two : g (2 : ZMod p) = 2 := by rw [map_ofNat]
    exact ⟨fun h => g.injective (h.trans two.symm),fun h => (congrArg g h).trans two⟩
  have ord : orderOf x = H := orderOf_eq_of_pow_and_pow_div_prime
    ((iffD H).mpr top) (fun q h d e => low q h d ((iffD _).mp e))
  simpa only [ord] using sign unit st

end Fields

def labels (F H : ℕ) := F.primeFactors.disjSum H.primeFactors

def tag (F H : ℕ) (a t : ZMod n) : ℕ ⊕ ℕ → ZMod n
  | .inl q => a^(F/q)-1
  | .inr q => D t (H/q)-2

structure Certificate (n F H : ℕ) (a t : ZMod n) : Prop where
  big : 1 < n
  odd : Odd n
  left : F ∣ n-1
  right : H ∣ n+1
  topA : a^F = 1
  topT : D t H = 2
  together : (∏ i ∈ labels F H, tag F H a t i) ^ (2 ^ Nat.clog 2 n.size) ≠ 0

variable {a t : ZMod n}

/-- The single common prime supports both orders. No separate witnesses are merged. -/
theorem sides (c : Certificate n F H a t) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ F ∣ p-1 ∧ (H ∣ p-1 ∨ H ∣ p+1) := by
  obtain ⟨r,pr,dv,seen⟩ := joint c.big _ _ c.together
  let : Fact r.Prime := ⟨pr⟩
  let f := ZMod.castHom dv (ZMod r)
  have b := c.big
  have lf : 0 < F := Nat.pos_of_dvd_of_pos c.left (by omega)
  have rh : 0 < H := Nat.pos_of_dvd_of_pos c.right (by omega)
  have x : (f a)^F = 1 := by rw [← map_pow, c.topA, map_one]
  have nz : f a ≠ 0 := by
    intro z
    rw [z,zero_pow lf.ne'] at x
    exact zero_ne_one x
  have ord : orderOf (f a) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime x
    intro q qp d bad
    apply seen (.inl q) (Finset.inl_mem_disjSum.mpr (qp.mem_primeFactors d lf.ne'))
    change f (a^(F/q)-1) = 0
    rw [map_sub, map_pow, map_one, bad, sub_self]
  have ro : Odd r := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact fun h => (Nat.not_even_iff_odd.mpr c.odd) (even_iff_two_dvd.mpr (h.trans dv))
  refine ⟨r,pr,dv,ord ▸ ZMod.orderOf_dvd_card_sub_one nz,traceSide ro (f t) ?_ ?_⟩
  · rw [← mapD, c.topT, map_ofNat]
  · intro q qp d bad
    apply seen (.inr q) (Finset.inr_mem_disjSum.mpr (qp.mem_primeFactors d rh.ne'))
    change f (D t (H/q)-2) = 0
    rw [map_sub, mapD, map_ofNat, bad, sub_self]

theorem directions (c : Certificate n F H a t) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      (p ≡ 1 [MOD F.lcm H] ∨ p ≡ n [MOD F.lcm H]) := by
  obtain ⟨r,pr,dv,fl,left|right⟩ := sides c
  · exact ⟨r,pr,dv,Or.inl (Nat.ModEq.symm ((Nat.modEq_iff_dvd' pr.pos).mpr
      (Nat.lcm_dvd fl left)))⟩
  have a1 : r ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' pr.pos).mpr fl).symm
  have a2 : n ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' c.big.le).mpr c.left).symm
  have more : r+1 ≡ n+1 [MOD H] :=
    (Nat.modEq_zero_iff_dvd.mpr right).trans (Nat.modEq_zero_iff_dvd.mpr c.right).symm
  exact ⟨r,pr,dv,Or.inr (Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨a1.trans a2.symm,Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) more⟩)⟩

/-- For lattice or other cofactor tests: one residue class is enough. -/
theorem cofactor (c : Certificate n F H a t) (no : ¬ n.Prime) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x*y ∧ x ≡ 1 [MOD F.lcm H] ∧ y ≡ n [MOD F.lcm H] := by
  obtain ⟨r,pr,dv,dir⟩ := directions c
  have u := pr.one_lt
  have b := c.big
  have lt : r < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv)
    (fun h => no (h ▸ pr))
  have cp : n.Coprime (F.lcm H) := by
    have v : n.Coprime (n-1) := (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right n)
    have w : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    exact ((v.of_dvd_right c.left).mul_right (w.of_dvd_right c.right)).of_dvd_right
      (Nat.lcm_dvd_mul F H)
  have g := (cp.of_dvd_left dv).symm
  obtain ⟨y,e⟩ := dv
  have i : 1 < y := by
    by_contra! h
    interval_cases y <;> simp only [mul_zero,mul_one] at e <;> omega
  rcases dir with h|h
  · have z := h.mul_right y
    rw [← e,one_mul] at z
    exact ⟨r,y,u,i,e,h,z.symm⟩
  refine ⟨y,r,i,u,e.trans (mul_comm _ _),?_,h⟩
  symm
  apply (Nat.modEq_iff_dvd' i.le).mpr
  apply g.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,mul_one,← e]
  exact (Nat.modEq_iff_dvd' lt.le).mp h

def leastPartner (n m : ℕ) := if n % m ≤ 1 then n % m + m else n % m

theorem partner {y : ℕ} (big : 1 < y) (eq : y ≡ n [MOD m]) : leastPartner n m ≤ y := by
  change y % m = n % m at eq
  rw [leastPartner,← eq]
  split
  · rename_i low
    have left := Nat.mod_add_div y m
    have pos : 1 ≤ y/m := by
      by_contra! t
      rw [Nat.lt_one_iff.mp t,mul_zero,add_zero] at left
      exact (not_le_of_gt big) (left.symm.le.trans low)
    have mul := Nat.mul_le_mul_left m pos
    rw [mul_one] at mul
    exact (Nat.add_le_add_left mul (y % m)).trans_eq left
  · exact Nat.mod_le _ _

/-- The remaining finite checks are literal divisibility tests, not a primality oracle. -/
theorem certify (c : Certificate n F H a t) (U : ℕ)
    (bound : n < (1 + F.lcm H * (U+1)) * leastPartner n (F.lcm H))
    (scan : ∀ j : ℕ, 0 < j → j ≤ U → 1 + F.lcm H * j < n → n % (1 + F.lcm H * j) ≠ 0) :
    n.Prime := by
  by_contra no
  obtain ⟨x,y,u,v,e,h,w⟩ := cofactor c no
  obtain ⟨j,jh⟩ := (Nat.modEq_iff_dvd' u.le).mp h.symm
  have eq : x = 1 + F.lcm H * j := by omega
  have pos : 0 < j := by
    by_contra! z
    rw [show j=0 by omega,mul_zero] at eq
    omega
  have top : j ≤ U := by
    by_contra! high
    have g := Nat.add_le_add_left (Nat.mul_le_mul_left (F.lcm H) high) 1
    rw [← eq] at g
    exact (not_le_of_gt bound) ((Nat.mul_le_mul g (partner v w)).trans_eq e.symm)
  have small : x < n := by rw [e]; exact lt_mul_of_one_lt_right (by omega) v
  rw [eq] at small
  exact scan j pos top small (Nat.mod_eq_zero_of_dvd ⟨y,by rw [← eq,e]⟩)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow
