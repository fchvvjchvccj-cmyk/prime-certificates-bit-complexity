import LucasWeave

/-! 无浮点的共同商高位比较、近整数条件和相邻两位的方向约束。 -/
namespace LucasWeave
open BitRace.Hidden

theorem positive {x : ℤ} (hx : 2 ≤ x) (i : ℕ) :
    2 ≤ D x i ∧ D x i ≤ D x (i+1) := by
  induction i with
  | zero => simpa [D] using hx
  | succ i ih =>
    rw [D]
    constructor
    · omega
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show 0 ≤ D x (i+1) by omega)]

theorem ratio {x y : ℤ} (hx : 2 ≤ x) (h : x ≤ y) (i : ℕ) :
    y*D x (i+1)*D y i ≤ x*D y (i+1)*D x i := by
  induction i with
  | zero => simp only [D]; exact le_of_eq (by ring)
  | succ i ih =>
    have hy := hx.trans h
    have a := positive hx i
    have b := positive hy i
    have c : 0 ≤ D x i*D y (i+1)+D y i*D x (i+1) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    rw [D,D]
    have w := mul_le_mul_of_nonneg_right h c
    linear_combination ih + w

theorem high {x y : ℤ} (hx : 2 ≤ x) (h : x ≤ y) (i : ℕ) :
    y^i*D x i ≤ x^i*D y i := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    have a := positive hx i
    have b := positive (hx.trans h) i
    have hp : 0 < D y i := by omega
    have f : 0 ≤ x*D y (i+1) := mul_nonneg (by omega) (by omega)
    have g : 0 ≤ y^i := pow_nonneg (by omega) _
    apply le_of_mul_le_mul_right _ hp
    rw [pow_succ,pow_succ]
    linear_combination (y^i) * ratio hx h i + (x * D y (i+1)) * ih

theorem productLaw {p a u v : ℕ} (hp : 0 < p)
    (e : 1+p*a=(1+p*u)*(1+p*v)) : a=p*(u*v)+u+v := by
  apply Nat.eq_of_mul_eq_mul_left hp
  have h : 1+p*a=1+p*(p*(u*v)+u+v) := by rw [e];ring
  exact Nat.add_left_cancel h

theorem sumBound {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : u+v ≤ u*v+1 := by
  cases u with
  | zero => omega
  | succ u =>
    cases v with
    | zero => omega
    | succ v => nlinarith

theorem smallGap {p a u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (e : a=p*(u*v)+u+v) :
    p*(u*v)<a ∧ p*(u+v)≤a+p := by
  constructor
  · omega
  · have k := Nat.mul_le_mul_left p (sumBound hu hv)
    rw [Nat.mul_add p (u*v) 1,mul_one] at k
    omega

theorem low {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    {p x q y : R} {m : ℕ} (h : D x m=p*q+y) :
    g y=D (g x) m-g p*g q := by
  rw [← LucasDelta.mapD,h,map_add,map_mul]
  ring

theorem compatibility {j a b x y : ℤ} (ha : a ∣ j-x) (hb : b ∣ j-y)
    {d : ℤ} (da : d ∣ a) (db : d ∣ b) : d ∣ x-y := by
  rw [show x-y=(j-y)-(j-x) by ring]
  exact dvd_sub (db.trans hb) (da.trans ha)

end LucasWeave
