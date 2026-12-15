import BitRace.Replay.StretchMont

/-! A prime-power cut without constructing the large geometric sum.
The reduced substitute for Y=X^(p^r) comes from one binary ladder.
Another ladder evaluates the prime p sum at this substitute, without
ever assuming that Y-1 is invertible in the quotient. -/
namespace BitRace.PowerClass.Stretch.Sparse.Powers
open Polynomial Finset
variable {R : Type} [CommRing R] {P Y Z v w : R[X]}

noncomputable def double (Y v : R[X]) := (Y-1)*v^2+v+v
noncomputable def digitAt (Y : R[X]) (b : Bool) (v : R[X]) :=
  if b then Y*double Y v+1 else double Y v

noncomputable def compute (P Y : R[X]) : Bits → R[X]
  | [] => 1 %ₘ P
  | b::bs => digitAt Y b (compute P Y bs) %ₘ P

noncomputable def g (Y : R[X]) (m : ℕ) := ∑ i ∈ range m, Y^i

theorem twice_at (Y : R[X]) (m : ℕ) : g Y (2*m) = double Y (g Y m) := by
  have eq : Y^m = g Y m*(Y-1)+1 := by rw [g,geom_sum_mul,sub_add_cancel]
  have split : g Y (2*m) = g Y m + Y^m * g Y m := by
    rw [two_mul,g,sum_range_add,g,mul_sum]
    simp only [pow_add]
  rw [split,eq,double]
  ring

theorem one_digit (Z : R[X]) (b : Bool) (bs : Bits) :
    g Z (nat (b::bs)) = digitAt Z b (g Z (nat bs)) := by
  cases b with
  | false => exact twice_at Z (nat bs)
  | true =>
    change g Z (2*nat bs+1) = Z*double Z (g Z (nat bs))+1
    rw [← twice_at,g,g,geom_sum_succ]

theorem transfer (b : Bool) (base : P ∣ Y-Z) (value : P ∣ v-w) :
    P ∣ digitAt Y b v - digitAt Z b w := by
  have eq : P ∣ double Y v - double Z w := by
    rw [show double Y v - double Z w =
      (Y-Z)*v^2 + (v-w)*((Z-1)*(v+w)+2) by unfold double;ring]
    exact dvd_add (dvd_mul_of_dvd_left base _) (dvd_mul_of_dvd_left value _)
  cases b with
  | false => exact eq
  | true =>
    change P ∣ (Y*double Y v+1)-(Z*double Z w+1)
    rw [show (Y*double Y v+1)-(Z*double Z w+1) =
      (Y-Z)*double Y v + Z*(double Y v-double Z w) by ring]
    exact dvd_add (dvd_mul_of_dvd_left base _) (dvd_mul_of_dvd_right eq _)

theorem reduced (m : P.Monic) (base : P ∣ Y-Z) (bs : Bits) :
    compute P Y bs = g Z (nat bs) %ₘ P := by
  induction bs with
  | nil => rw [compute,nat,g,geom_sum_one]
  | cons b bs ih =>
    rw [compute,ih,one_digit]
    exact modByMonic_eq_of_dvd_sub m (transfer b base (dvd_modByMonic_sub _ _))

noncomputable def seed (P : R[X]) (key : Bits) :=
  (ladder P key * (X-1)+1) %ₘ P

theorem seed_correct (m : P.Monic) (key : Bits) :
    P ∣ seed P key - X^nat key := by
  rw [seed,ladder_eq m]
  have eq : (X:R[X])^nat key = geom R (nat key)*(X-1)+1 := by
    rw [geom,geom_sum_mul,sub_add_cancel]
  rw [eq]
  have h := dvd_modByMonic_sub ((geom R (nat key) %ₘ P)*(X-1)+1) P
  have k := dvd_mul_of_dvd_left (dvd_modByMonic_sub (geom R (nat key)) P) (X-1)
  let w := (geom R (nat key) %ₘ P)*(X-1)+1
  rw [← sub_add_sub_cancel (w %ₘ P) w (geom R (nat key)*(X-1)+1)]
  refine dvd_add h ?_
  dsimp only [w]
  rw [add_sub_add_right_eq_sub,← sub_mul]
  exact k

theorem power_test (m : P.Monic) (key bits : Bits) {r : ℕ}
    (prime : (nat bits).Prime) (ok : nat key=(nat bits)^r) :
    compute P (seed P key) bits = 0 ↔ P ∣ cyclotomic ((nat bits)^(r+1)) R := by
  rw [reduced m (seed_correct m key),modByMonic_eq_zero_iff_dvd m,g,
    cyclotomic_prime_pow_eq_geom_sum prime,ok]

theorem bounded [Nontrivial R] (m : P.Monic) (key bits : Bits) :
    (seed P key).degree < P.degree ∧
    (compute P (seed P key) bits).degree < P.degree := by
  rw [reduced m (seed_correct m key)]
  exact ⟨degree_modByMonic_lt _ m,degree_modByMonic_lt _ m⟩

end BitRace.PowerClass.Stretch.Sparse.Powers
