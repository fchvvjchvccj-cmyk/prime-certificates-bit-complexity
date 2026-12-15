import LoDrop
namespace BitRace.Low

theorem unitPoly {R : Type*} [CommRing R] (x : R) :
    (x^6-1)*(x^2+1)+2*(x^2+1)=(x^4-x^2+1)*(x^2+1)^2 := by ring

theorem unitPolyAux {R : Type*} [CommRing R] (x : R) :
    (x^4-x^2+1)-(x^2+1)*(x^2-2)=3 := by ring

theorem geo {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    x^(12*s)-1=(x^4-x^2+1)*(x^6-1)*(x^2+1)*
      ∑ i ∈ Finset.range s, (x^12)^i := by
  rw [pow_mul, ← lift, mul_comm]
  exact (geom_sum_mul (x^12) s).symm

theorem geoResidue {R : Type*} [CommRing R] (x : R) (s : ℕ)
    (h : x^4-x^2+1=0) :
    (x^6-1)*(x^2+1)*(∑ i ∈ Finset.range s, (x^12)^i)=
      (-2*(x^2+1))*s := by
  have t : x^12=1 := sub_eq_zero.mp (by rw [lift,h];ring)
  have m : (x^6-1)*(x^2+1)= -2*(x^2+1) := by
    linear_combination unitPoly x + (x^2+1)^2*h
  simp [m,t]

theorem scale {R : Type*} [CommRing R] (x : R)
    (h : x^4-x^2+1=0) : (-2*(x^2+1))*(x^2-2)=6 := by
  linear_combination -2*h

/-- 零起点支的每一个坐标均有公因子。 -/
def seq {R : Type*} [CommRing R] (k : R) : ℕ → R
| 0 => 0
| 1 => 1
| j+2 => k*seq k (j+1) - seq k j

theorem step {R : Type*} [CommRing R] (k : R) (i j : ℕ) :
    seq k (i+j+1)=seq k (i+1)*seq k (j+1)-seq k i*seq k j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq];ring
  | more j a b =>
    change k*seq k (i+j+1+1)-seq k (i+j+1)=_
    rw [← Nat.add_assoc i j 1] at b
    rw [a,b]
    have c : seq k (j+2+1)=k*seq k (j+2)-seq k (j+1) := rfl
    have d : seq k (j+2)=k*seq k (j+1)-seq k j := rfl
    rw [c,d]
    ring

theorem divSeq {R : Type*} [CommRing R] (k : R) (i j : ℕ) (h : i ∣ j) :
    seq k i ∣ seq k j := by
  obtain ⟨m,rfl⟩ := h
  induction m with
  | zero => simp [seq]
  | succ m ih =>
    cases i with
    | zero => simp [seq]
    | succ i =>
      rw [Nat.mul_succ, ← Nat.add_assoc, step]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

end BitRace.Low
