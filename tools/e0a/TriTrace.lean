import ForkCover

/-! 三迹固定关系的整系数恒等式和任意重数的可见性。 -/
namespace BitRace.Tri
open BitRace.Hidden BitRace.GaussGate

variable {R : Type*} [CommRing R]

def test (x y z : R) := x^2+y^2+z^2-x*y*z-4

theorem triple (x z : R) (j : ℕ) :
    test x (D x (j+1)) z = (z-D x (j+2))*(z-D x j) := by
  have recD (i : ℕ) : D x (i+2)=x*D x (i+1)-D x i := by rw [D]
  have c : D x j * D x (j+2) = D x (j+1)^2+x^2-4 := by
    induction j with
    | zero => simp [D];ring
    | succ j ih =>
      rw [recD (j+1),recD j]
      rw [recD j] at ih
      linear_combination ih
  unfold test
  rw [recD j] at c ⊢
  linear_combination -c

theorem twice (x : R) (j k : ℕ) :
    test x (D x (j+1)) (D x k) =
    (x-2)^2*((slope x k-slope x (j+2))*(slope x k-slope x j)) := by
  have e (m : ℕ) : D x k-D x m=(x-2)*(slope x k-slope x m) := by
    rw [mul_sub,←factor,←factor]; ring
  rw [triple,e,e j]
  ring

theorem visible {n : ℕ} (pos : 0<n) (x a y : ZMod n) (m : ℕ)
    (ne : (x-a)^m≠0) (ann : (x-a)^m*y=0)
    (safe : ∀ q, Nat.Prime q → ∀ dv : q ∣ n, ZMod.castHom dv (ZMod q) x =
      ZMod.castHom dv (ZMod q) a → ZMod.castHom dv (ZMod q) y ≠ 0) :
    ∃ q, Nat.Prime q ∧ ∃ dv : q ∣ n, ZMod.castHom dv (ZMod q) x ≠
      ZMod.castHom dv (ZMod q) a := by
  let : NeZero n := ⟨pos.ne'⟩
  let t := (x-a)^m
  have nz : addOrderOf t ≠ 1 := by
    intro h
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf t ∣ 1 by rw [h])
    exact ne (by simpa using u : t=0)
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd nz
  have dv : p ∣ n := e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  refine ⟨p,hp,dv,fun h => safe p hp dv h ?_⟩
  rw [←ZMod.natCast_zmod_val y,map_natCast,ZMod.natCast_eq_zero_iff]
  exact e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm];exact ann))

theorem liftTest {n : ℕ} [NeZero n] (x : ZMod n) (j k w : ℕ)
    (hit : test x (D x (j+1)) (D x k)=0) :
    test (D x w) (D (D x w) (j+1)) (D (D x w) k)=0 := by
  have mul (a b : ZMod n) : a-b ∣ D a w-D b w := by
    induction w using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more i h l =>
      rw [show D a (i+2)=a*D a (i+1)-D a i by rw [D],
        show D b (i+2)=b*D b (i+1)-D b i by rw [D]]
      convert dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_refl (a-b)) (D a (i+1)))
        (dvd_mul_of_dvd_right l b)) h using 1
      ring
  ·
    have com (l : ℕ) : D (D x w) l=D (D x l) w := by
      have h (a b : ℕ) := (TwinTrace.congruences x a b 1 (by decide)).2.1
      rw [h,h,mul_comm]
    rw [triple,com,com (j+2),com j]
    rw [triple] at hit
    have z := mul_dvd_mul (mul (D x k) (D x (j+2))) (mul (D x k) (D x j))
    rwa [hit,zero_dvd_iff] at z

end BitRace.Tri
