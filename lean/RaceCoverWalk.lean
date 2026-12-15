import RaceDuoDelayed

/-! 每个已知素因子只处理一次。零差允许缩小指数，非零差并入一次最终互素检查。 -/
namespace BitRace.PlusTrace.Cover
variable {R : Type} [CommRing R] [DecidableEq R]
variable {k d q s : ℕ} {l : List ℕ}

def walk (x : R) (k : ℕ) : List ℕ → ℕ × R
  | [] => (k,1)
  | q::l =>
    let z := EuclidStrip.binary x (k*l.prod)-1
    if z=0 then walk x k l
    else
      let w := walk x (k*q) l
      (w.1,z*w.2)

theorem promote (hp : q.Prime) (hk : 0<k) (h : k ∣ d)
    (hu : d ∣ k*(q*s)) (hn : ¬d ∣ k*s) : k*q ∣ d := by
  obtain ⟨m,rfl⟩ := h
  apply Nat.mul_dvd_mul_iff_left hk |>.mpr
  by_contra hh
  have hc := (hp.coprime_iff_not_dvd.mpr hh).symm
  exact hn (Nat.mul_dvd_mul_left k (hc.dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left hk).mp hu)))

theorem exactOrder (x : R) {K : Type} [Field K] (g : R →+* K)
    (h : ∀ q ∈ l, Nat.Prime q) (hk : 0<k) (lo : k ∣ orderOf (g x))
    (hi : orderOf (g x) ∣ k*l.prod) (hu : IsUnit (walk x k l).2) :
    (walk x k l).1=orderOf (g x) := by
  induction l generalizing k with
  | nil =>
    rw [List.prod_nil,mul_one] at hi
    exact Nat.dvd_antisymm lo hi
  | cons q l ih =>
    have hp := h q (by simp)
    have ht : ∀ r ∈ l, Nat.Prime r := fun r hr => h r (by simp [hr])
    rw [List.prod_cons] at hi
    simp only [walk,EuclidStrip.binary_eq] at hu ⊢
    split
    next hz =>
      rw [ite_eq_left hz] at hu
      have hd := congrArg g (sub_eq_zero.mp hz)
      rw [map_pow,map_one] at hd
      exact ih ht hk lo (orderOf_dvd_iff_pow_eq_one.mpr hd) hu
    next hz =>
      rw [ite_eq_right hz] at hu
      obtain ⟨hz',hw⟩ := IsUnit.mul_iff.mp hu
      have hn : ¬orderOf (g x) ∣ k*l.prod := by
        intro he
        have ha := (hz'.map g).ne_zero
        rw [map_sub,map_pow,map_one,orderOf_dvd_iff_pow_eq_one.mp he,sub_self] at ha
        contradiction
      exact ih ht (Nat.mul_pos hk hp.pos) (promote hp hk lo hi hn)
        (by rwa [mul_assoc]) hw

theorem nonzero {K : Type} [Field K] [DecidableEq K] (x : K) (k : ℕ) (l : List ℕ) :
    IsUnit (walk x k l).2 := by
  induction l generalizing k with
  | nil => exact isUnit_one
  | cons q l ih =>
    rw [walk]
    dsimp only
    split
    · exact ih k
    next h => exact (isUnit_iff_ne_zero.mpr h).mul (ih _)

theorem divisor (x : R) (k : ℕ) (l : List ℕ) : (walk x k l).1 ∣ k*l.prod := by
  induction l generalizing k with
  | nil => simp [walk]
  | cons q l ih =>
    rw [walk,List.prod_cons]
    dsimp only
    split
    · exact (ih k).trans (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _))
    · rw [← mul_assoc];exact ih _

end BitRace.PlusTrace.Cover
