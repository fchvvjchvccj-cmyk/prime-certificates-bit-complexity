import RaceMinus

/-! 扭元降阶差的非零乘积一定能在某个剩余域读出。 -/
namespace BitRace.Minus
variable {A : Type*} [CommRing A]

theorem regularDrop {x : A} {d : ℕ} (a : x^d=1) (b : IsUnit (d : A)) :
    ∃ w : A, x-1=(x-1)^2*w := by
  let s := ∑ i ∈ Finset.range d, x^i
  have e : (x-1)*s=0 := by
    rw [mul_comm,geom_sum_mul,a,sub_self]
  have t : x-1 ∣ (d : A)-s := by
    have h : (d : A)-s=∑ i ∈ Finset.range d, (1-x^i) := by
      simp [Finset.sum_sub_distrib,s]
    rw [h]
    apply Finset.dvd_sum
    intro i _
    refine ⟨-(∑ j ∈ Finset.range i, x^j), ?_⟩
    rw [mul_neg,mul_comm,geom_sum_mul,neg_sub]
  obtain ⟨z,hz⟩ := t
  obtain ⟨u,hu⟩ := b.exists_right_inv
  refine ⟨z*u,?_⟩
  linear_combination -(x-1)*hu + (x-1)*u*hz + u*e

theorem regularProduct {x y : A} (a : ∃ w, x=x^2*w) (b : ∃ w, y=y^2*w) :
    ∃ w, x*y=(x*y)^2*w := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u*v,by linear_combination y*hu + x^2*u*hv⟩

theorem survives {x : A} (a : ∃ w, x=x^2*w) (b : x≠0) : ¬ IsNilpotent x := by
  obtain ⟨w,hw⟩ := a
  rintro ⟨n,h⟩
  have t (i : ℕ) : x=x^(i+1)*w^i := by
    induction i with
    | zero => simp
    | succ i e =>
      rw [pow_succ x, pow_succ w]
      linear_combination e + x^i*w^i*hw
  apply b
  simpa [pow_succ,h] using t n

#print axioms regularDrop
#print axioms regularProduct
#print axioms survives
end BitRace.Minus
