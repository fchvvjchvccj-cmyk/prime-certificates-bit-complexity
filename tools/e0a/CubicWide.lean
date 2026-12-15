import CubicRatio

/-! 任意次数和任意分母次数的捕获，模整除条件使用平移后的多项式恒等式。 -/
namespace BitRace.CubicGate.Actual.Parts
open Finset

def polyW (h t : ℕ) (a : ℕ → ℤ) (n x : ℤ) : ℤ :=
  ∑ i ∈ range (h+1), a i*n^(t-i)*x^i

theorem translateW {h F r x : ℕ} {P : ℤ → ℤ} {c : ℕ → ℤ}
    (eq : ∀ z, P (r+z) = ∑ i ∈ range (h+1), c i*z^i)
    (dv : ∀ i ≤ h, (F:ℤ)^(h-i) ∣ c i) (rx : x ≡ r [MOD F]) :
    (F:ℤ)^h ∣ P x := by
  obtain ⟨k,hk⟩ := rx.symm.dvd
  rw [show (x:ℤ)=r+F*k by linarith,eq]
  apply Finset.dvd_sum
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨d,e⟩ := dv i le
  rw [e,mul_pow]
  refine ⟨d*k^i,?_⟩
  rw [show (F:ℤ)^h=(F:ℤ)^(h-i)*F^i by rw [← pow_add,Nat.sub_add_cancel le]]
  ring

theorem captureW {h t F n x y U V : ℕ} {a : ℕ → ℤ}
    (cp : n.Coprime F) (e : n=x*y) (xu : x≤U) (yv : y≤V)
    (g : (F:ℤ)^h ∣ polyW h t a n x)
    (ht : (∑ i ∈ range (h+1), |a i| * (V:ℤ)^(t-i)*(U:ℤ)^(i-t)) < (F:ℤ)^h) :
    polyW h t a n x=0 := by
  let w : ℤ := ∑ i ∈ range (h+1), a i*(y:ℤ)^(t-i)*(x:ℤ)^(i-t)
  have ew : polyW h t a n x=(x:ℤ)^t*w := by
    unfold polyW w
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [e,Nat.cast_mul,mul_pow]
    have hx : (x:ℤ)^(t-i)*(x:ℤ)^i=(x:ℤ)^t*(x:ℤ)^(i-t) := by
      rw [← pow_add,← pow_add,show t-i+i=t+(i-t) by omega]
    linear_combination a i*(y:ℤ)^(t-i)*hx
  rw [ew] at g ⊢
  have c := cp.of_dvd_left (show x ∣ n from ⟨y,e⟩)
  have cc : IsCoprime ((F:ℤ)^h) ((x:ℤ)^t) := by
    have bx := Nat.gcd_eq_gcd_ab (F^h) (x^t)
    rw [show Nat.gcd (F^h) (x^t)=1 from (c.symm.pow_left h).pow_right t] at bx
    exact ⟨Nat.gcdA (F^h) (x^t),Nat.gcdB (F^h) (x^t),by
      push_cast at bx; rw [mul_comm _ ((F:ℤ)^h),mul_comm _ ((x:ℤ)^t)]; exact bx.symm⟩
  have dv := cc.dvd_of_dvd_mul_left g
  have hw : |w| < (F:ℤ)^h := by
    have x' : (x:ℤ)≤U := by exact_mod_cast xu
    have y' : (y:ℤ)≤V := by exact_mod_cast yv
    apply lt_of_le_of_lt _ ht
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    simp only [abs_mul,abs_pow,Int.abs_natCast]
    gcongr
  have wz : w=0 := by
    by_contra ne
    have da : (F:ℤ)^h ∣ |w| := by
      rcases le_total 0 w with l|l
      · rwa [abs_of_nonneg l]
      rwa [abs_of_nonpos l,dvd_neg]
    exact (not_le_of_gt hw) (Int.le_of_dvd (abs_pos.mpr ne) da)
  rw [wz,mul_zero]

theorem sixthBound (F U V : ℕ) :
    7^7*V^3*U^10 < F^21 ↔ (6+1)^(6+1)*V^(2*(2+1)/2)*U^((6-2)*(6-2+1)/2)
      < F^(6*(6+1)/2) := by rfl

end BitRace.CubicGate.Actual.Parts
