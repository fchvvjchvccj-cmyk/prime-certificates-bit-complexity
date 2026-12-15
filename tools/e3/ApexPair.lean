import tools.e3.ApexLow
namespace BitRace.Apex
open BitRace.OrbitGrid
set_option maxHeartbeats 1500000

theorem inv {R : Type*} [CommRing R] (x P t r : R) :
    let E := 1+P*x
    let C := 1+P*t
    let L := 1+P*E*r
    let D := E*L
    let N := t-x-E^2*r*(1-r)
    P*N = D*(r-1)+C-E*r ∧
    P^2*N = 1+P*C-(2+P*E)*L+L^2 := by
  dsimp
  constructor <;> ring

theorem stress (q z T : ℚ) :
    direct (3*q) q (1/2) 0 (3*q/2) 6 (9*q) z T =
    -q*((z-3*T)^2/4+3*T^2/8) := by
  unfold direct
  ring

theorem old {q : ℚ} (hq : 0 ≤ q) (z T J : ℚ) :
    branch (2*q) q (1/2) 1 (5*q/2) 7 (7*q/2) z T +
    gain (2*q) q (1/2) 6 (9*q/2) z J ≤ -q*((z-1)^2/16+5/16) := by
  unfold branch gain
  linarith only [mul_nonneg hq (sq_nonneg (T-1/4)),
    mul_nonneg hq (sq_nonneg (J-(z-1)/4))]

theorem advance {q A D L : ℚ} (ha : A ≤ 2*q+5*q/2-q/2)
    (hd : D ≤ 2*q+5*q/2-q/2) (mix : L = A+D) :
    L ≤ 8*q ∧ q/4 ≤ direct (3*q) q (1/2) 0 (3*q/2) 6 L 3 1 := by
  unfold direct
  constructor <;> linarith

end BitRace.Apex
