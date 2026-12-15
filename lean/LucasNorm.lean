import LucasWindow
import BitRace.Replay.NormNineteen

/-! 用模十九的范数表示构造两组有偏移的整数槽，并接到实际卷积判定。 -/
namespace BitRace.EF.Criterion.LucasNorm

open Polynomial hiding factor
open BitRace.PowerClass Shift.Packed Degree.Projective
open BitRace.NormOrbit.Nineteen
variable {n x y : ℕ}

def bitsFor (n : ℕ) := (n.size+1)/2+1
def bias (n : ℕ) := 2^bitsFor n

noncomputable def slots (n : ℕ) (z : ℤ) (y : ℕ) : Parallel.Vector 19 :=
  fun i => ((factor z (y:ℤ)).coeff i.val + (bias n : ℤ)).toNat

set_option maxHeartbeats 1100000 in
private theorem bound (eq : n=x^2+19*y^2) (z : ℤ) (sign : z = x ∨ z = -(x:ℤ))
    (i : ZMod 19) :
    let a := (factor z (y:ℤ)).coeff i.val;
    -(bias n : ℤ) ≤ a ∧ a ≤ (bias n : ℤ) := by
  have hw : x+5*y < bias n := BitRace.NormOrbit.Nineteen.width eq
  have hi := ZMod.val_lt i
  generalize i.val = k at *
  dsimp only
  simp only [factor,u,v,coeff_add,coeff_C_mul,coeff_sub,coeff_neg,coeff_X_pow,coeff_X,
    coeff_ofNat_mul]
  interval_cases k <;> norm_num <;> omega

theorem represents (eq : n=x^2+19*y^2) (z : ℤ) (sign : z = x ∨ z = -(x:ℤ))
    [Nontrivial (ZMod n)] (unit : IsUnit (2*(y:ZMod n))) :
    Degree.Projective.Represents (factor (z:ZMod n) (y:ZMod n)) (bias n) (slots n z y) := by
  have val (i : ZMod 19) :
      (slots n z y i : ℤ) = (factor z (y:ℤ)).coeff i.val + (bias n : ℤ) :=
    Int.toNat_of_nonneg (by have := (bound eq z sign i).1; omega)
  refine ⟨fun i => by have := val i; have := (bound eq z sign i).2; omega,?_⟩
  have name : centred n (bias n) (slots n z y) =
      fun i => (factor (z:ZMod n) (y:ZMod n)).coeff i.val := by
    funext i
    apply sub_eq_iff_eq_add.mpr
    have e := congrArg (Int.cast : ℤ → ZMod n) (val i)
    rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast] at e
    rw [e]
    congr 1
    change (Int.castRingHom (ZMod n)) _ = _
    rw [← coeff_map]
    simp [factor,u,v]
  rw [name,readback _ (by rw [(top (x := (z:ZMod n)) unit).1];decide)]

structure Valid (n x y : ℕ) : Prop where
  norm : n = x^2+19*y^2
  large : 1 < n
  unit : Nat.Coprime (2*y) n
  cop : n.Coprime 19
  order : 9 ∣ period n 19

theorem units (h : Valid n x y) : IsUnit (2*(y:ZMod n)) := by
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr h.unit

set_option maxHeartbeats 800000 in
theorem correct (h : Valid n x y) (j : ZMod 19) :
    let v := cyc (slots n x y) (slots n (-(x:ℤ)) y)
    Parallel.agree n v (v j) = true ∧ Restricts n 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fact (1 < n) := ⟨h.large⟩
  have p := represents h.norm x (.inl rfl) (units h)
  have q := represents h.norm (-↑x) (.inr rfl) (units h)
  rw [Int.cast_natCast] at p
  rw [Int.cast_neg,Int.cast_natCast] at q
  have l := top (x := (x:ZMod n)) (units h)
  have r := top (x := -(x:ZMod n)) (units h)
  have tot : (factor (x:ZMod n) y).natDegree + (factor (-(x:ZMod n)) y).natDegree =
      Nat.totient 19 := by rw [l.1,r.1,Nat.totient_prime (by decide)]
  have zero : (x:ZMod n)^2+19*(y:ZMod n)^2 = 0 := by
    have eq := congrArg (Nat.cast : ℕ → ZMod n) h.norm
    simpa using eq.symm
  have ok := (criterion p q tot j).mp (by
    rw [l.2,r.2,← pow_two];exact BitRace.NormOrbit.Nineteen.split zero)
  have yes : Parallel.agree n (cyc (slots n x y) (slots n (-↑x) y))
      (cyc (slots n x y) (slots n (-↑x) y) j) = true :=
    by rw [Parallel.agree,decide_eq_true_eq]; exact ok
  refine ⟨yes,Parallel.accepted (F := ⟨factor (x:ZMod n) y,factor (-(x:ZMod n)) y⟩)
    h.cop p q tot (l.2.symm ▸ units h) (r.2.symm ▸ units h) ?_ j yes⟩
  change Nat.gcd (factor (x:ZMod n) y).natDegree _ ∣ _
  rw [l.1,Nat.totient_prime (by decide)]
  exact h.order

end BitRace.EF.Criterion.LucasNorm
