import BitRace.SmallNormRace

/-! Only the constant and linear coefficient in Y are needed. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset

abbrev Dual := TrivSqZeroExt ℂ ℂ

def point (a b : ℂ) : Dual := ⟨a,b⟩

theorem times (a b c d : ℂ) :
    point a b * point c d = point (a*c) (a*d+c*b) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change a*d+b*c = a*d+c*b
    ring

theorem two_values (S : Finset ℂ) (g : ℂ → ℂ) :
    point ((values S g).coeff 0) ((values S g).coeff 1) =
      ∏ z ∈ S, point (-(g z)) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [values,prod_empty,prod_empty]
    rw [Polynomial.coeff_one,Polynomial.coeff_one]
    norm_num
    rfl
  | @insert x s fresh ih =>
    have e : values (insert x s) g = X*values s g - C (g x)*values s g := by
      rw [values,prod_insert fresh,sub_mul]
      rfl
    rw [e,prod_insert fresh,← ih,times,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
      coeff_X_mul,coeff_X_mul_zero]
    congr 1 <;> ring

def order (k : ℕ) := 2^(k+1)

theorem cyclo (R : Type) [CommRing R] (k : ℕ) :
    cyclotomic (order k) R = X^(2^k)+1 := by
  rw [order,cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [sum_range_succ,add_comm]

noncomputable def group (k : ℕ) := primitiveRoots (order k) ℂ

theorem member (k : ℕ) (z : ℂ) : z ∈ group k ↔ z^(2^k) = -1 := by
  let : NeZero ((order k):ℂ) := ⟨by
    have h : 0 < order k := by unfold order;positivity
    exact_mod_cast h.ne'⟩
  rw [group,mem_primitiveRoots (show 0 < order k by unfold order;positivity),
    ← isRoot_cyclotomic_iff,cyclo,IsRoot.def,eval_add,eval_pow,eval_X,eval_one,
    ← eq_neg_iff_add_eq_zero]

theorem start : group 0 = {-1} := by
  ext z
  rw [member,pow_zero,pow_one,mem_singleton]

theorem halves (k : ℕ) (z : ℂ) : z ∈ group (k+1) ↔ z^2 ∈ group k := by
  rw [member,member,← pow_mul,pow_succ' (2:ℕ) k]

theorem joined (k : ℕ) (u v : ℂ → Dual)
    (eq : ∀ x : ℂ, x ∈ group (k+1) → u x*u (-x)=v (x^2)) :
    ∏ y ∈ group k, v y = ∏ x ∈ group (k+1), u x := by
  classical
  have rise (x) (hx : x ∈ group (k+1)) : x^2 ∈ group k := (halves _ _).mp hx
  rw [← prod_fiberwise_of_maps_to rise u]
  apply prod_congr rfl
  intro y hy
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
  have hx := (halves _ _).mpr hy
  have ne : x ≠ -x := by
    have nz := ((mem_primitiveRoots (show 0 < order (k+1) by unfold order;positivity)).mp
      hx).ne_zero (by unfold order;positivity)
    intro opp
    apply nz
    linear_combination opp/2
  have s : (group (k+1)).filter (fun z => z^2=x^2) = {x,-x} := by
    ext z
    rw [mem_filter,mem_insert,mem_singleton]
    refine ⟨fun h => sq_eq_sq_iff_eq_or_eq_neg.mp h.2,fun h => ?_⟩
    have e := sq_eq_sq_iff_eq_or_eq_neg.mpr h
    exact ⟨(halves _ _).mpr (by rw [e];exact hy),e⟩
  rw [s,prod_insert (by simpa using ne),prod_singleton,eq x hx]

end BitRace.LocalNorm.Halve


/-! The integer coefficients with even and odd indices are each
read into a polynomial of half the length. -/
namespace BitRace.LocalNorm.Halve
open Polynomial

noncomputable def ev (f : ℤ[X]) := contract 2 f
noncomputable def od (f : ℤ[X]) := contract 2 f.divX
noncomputable def atC (f : ℤ[X]) (z : ℂ) := (reduce ℂ f).eval z

theorem unroll (f : ℤ[X]) :
    f = expand ℤ 2 (ev f) + X*expand ℤ 2 (od f) := by
  ext i
  rw [coeff_add]
  have pos : 0 < 2 := by decide
  rcases i with _|i
  · rw [coeff_X_mul_zero,add_zero,coeff_expand pos,ite_eq_left (dvd_zero _),ev,
      coeff_contract pos.ne']
  · rw [coeff_X_mul,coeff_expand pos,coeff_expand pos,ev,od,coeff_contract pos.ne',
      coeff_contract pos.ne',coeff_divX]
    by_cases hi : 2 ∣ i
    · have no : ¬ 2 ∣ i+1 := by omega
      rw [ite_eq_right no,ite_eq_left hi,Nat.div_mul_cancel hi,zero_add]
    · have ok : 2 ∣ i+1 := by omega
      rw [ite_eq_left ok,ite_eq_right hi,Nat.div_mul_cancel ok,add_zero]

theorem eval_parts (f : ℤ[X]) (z : ℂ) :
    atC f z = atC (ev f) (z^2) + z*atC (od f) (z^2) := by
  conv_lhs => rw [atC,reduce,unroll f]
  simp only [atC,reduce,expand_eq_comp_X_pow,Polynomial.map_add,Polynomial.map_mul,
    map_X,map_comp,Polynomial.map_pow,eval_add,eval_mul,eval_comp,eval_X,eval_pow]

theorem at_mod {f g : ℤ[X]} {z : ℂ} (zero : atC g z = 0) : atC (f%ₘg) z = atC f z := by
  unfold atC reduce at *
  rw [modByMonic_eq_sub_mul_div,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,
    zero,zero_mul,sub_zero]

end BitRace.LocalNorm.Halve


/-! Reduce modulo T^(2^k)+1 at every level. Only the constant
and first-order changes in the input to the resultant are kept. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset

structure Pair where
  u : ℤ[X]
  v : ℤ[X]

noncomputable def pointAt (w : Pair) (z : ℂ) := point (atC w.u z) (atC w.v z)

noncomputable def total (k : ℕ) (w : Pair) := ∏ x ∈ group k, pointAt w x

noncomputable def rest (k : ℕ) (w : Pair) : Pair :=
  ⟨w.u %ₘ cyclotomic (order k) ℤ,w.v %ₘ cyclotomic (order k) ℤ⟩

noncomputable def shrink (w : Pair) : Pair :=
  ⟨ev w.u ^ 2 - X * od w.u ^ 2,
    (1+1) * (ev w.u * ev w.v - X * (od w.u * od w.v))⟩

noncomputable def step (k : ℕ) (w : Pair) := rest k (shrink w)

theorem reduced (k : ℕ) (w : Pair) {z : ℂ} (mem : z ∈ group k) :
    pointAt (rest k w) z = pointAt w z := by
  have zero : atC (cyclotomic (order k) ℤ) z = 0 := by
    rw [atC,reduce,map_cyclotomic,cyclo,eval_add,eval_pow,eval_X,eval_one,
      (member _ _).mp mem,neg_add_cancel]
  simp only [pointAt,rest,at_mod zero]

theorem double (w : Pair) (z : ℂ) :
    pointAt w z * pointAt w (-z) = pointAt (shrink w) (z^2) := by
  have eq (f : ℤ[X]) : atC f (-z) = atC (ev f) (z^2)-z*atC (od f) (z^2) := by
    rw [eval_parts f (-z),neg_sq,neg_mul,sub_eq_add_neg]
  rw [pointAt,pointAt,times,eq,eq,eval_parts w.u z,eval_parts w.v z]
  simp only [pointAt,shrink,atC,reduce,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,Polynomial.map_add,Polynomial.map_one,eval_sub,eval_pow,eval_mul,eval_X,eval_add,eval_one]
  congr 1 <;> ring

theorem total_rest (k : ℕ) (w : Pair) : total k (rest k w) = total k w :=
  prod_congr rfl fun _ hx => reduced k w hx

theorem preserves (k : ℕ) (w : Pair) : total k (step k w) = total (k+1) w := by
  rw [step,total_rest]
  exact joined k _ _ (fun x _ => double w x)

noncomputable def finish : ℕ → Pair → Pair
  | 0, w => w
  | k+1, w => finish k (step k w)

theorem exit (k : ℕ) (w : Pair) : pointAt (finish k w) (-1) = total k w := by
  induction k generalizing w with
  | zero => simp [finish,total,start]
  | succ k ih => rw [finish,ih,preserves]

theorem capacity (k : ℕ) (w : Pair) :
    (rest k w).u.natDegree < 2^k ∧ (rest k w).v.natDegree < 2^k := by
  have deg : (cyclotomic (order k) ℤ).natDegree = 2^k := by
    rw [natDegree_cyclotomic,order,Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have ne : cyclotomic (order k) ℤ ≠ 1 := by
    intro bad
    rw [bad,natDegree_one] at deg
    exact (by positivity : 0 < 2^k).ne deg
  exact ⟨(natDegree_modByMonic_lt _ (cyclotomic.monic _ _) ne).trans_eq deg,
    (natDegree_modByMonic_lt _ (cyclotomic.monic _ _) ne).trans_eq deg⟩

end BitRace.LocalNorm.Halve
