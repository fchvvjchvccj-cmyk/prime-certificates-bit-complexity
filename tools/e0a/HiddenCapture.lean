import LatticeFinish

/-! 未知阶只在证明中出现，平移系数只用已知模数。 -/
namespace BitRace.Hidden
open Finset BitRace.CubicGate.Actual.Parts

theorem upgrade {F C e a x h t : ℕ} {P : ℤ → ℤ} {c : ℕ → ℤ}
    (ec : e ∣ C) (hit : x ≡ a [MOD F*e])
    (expand : ∀ z, P (a+z) = ∑ i ∈ range (h+1), c i*z^i)
    (dv : ∀ i ≤ h, (F:ℤ)^(h-i)*C^(t-i) ∣ c i) :
    (F:ℤ)^h*e^t ∣ P x := by
  obtain ⟨z,hz⟩ := hit.symm.dvd
  push_cast at hz
  rw [show (x:ℤ) = a+F*e*z by linarith,expand]
  apply dvd_sum
  intro i hi
  have il := Nat.le_of_lt_succ (mem_range.mp hi)
  have em : (e:ℤ)^(t-i) ∣ (C:ℤ)^(t-i) :=
    pow_dvd_pow_of_dvd (by exact_mod_cast ec) _
  have part : (F:ℤ)^(h-i)*e^(t-i) ∣ c i :=
    dvd_trans (mul_dvd_mul (dvd_refl _) em) (dv i il)
  rw [mul_pow,mul_pow]
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_trans _ (mul_dvd_mul part (dvd_refl _))
  rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel il]
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))

theorem catchUnknown {n F C e B a x y U V h t k : ℕ} {c T : ℕ → ℤ}
    (cp : n.Coprime (F*C)) (ec : e ∣ C) (be : B ≤ e)
    (eq : n=x*y) (xu : x≤U) (yv : y≤V)
    (hit : x ≡ a [MOD F*e])
    (expand : ∀ z, polyW h k c n ((a:ℤ)+z) = ∑ i ∈ range (h+1), T i*z^i)
    (dv : ∀ i ≤ h, (F:ℤ)^(h-i)*C^(t-i) ∣ T i)
    (height : (∑ i ∈ range (h+1), |c i| *(V:ℤ)^(k-i)*(U:ℤ)^(i-k)) < (F:ℤ)^h*B^t) :
    polyW h k c n x=0 := by
  let m := F^h*e^t
  have co : n.Coprime m := by
    exact Nat.Coprime.mul_right (cp.of_dvd_right (dvd_mul_right F C) |>.pow_right h)
      ((cp.of_dvd_right (dvd_trans ec (dvd_mul_left C F))).pow_right t)
  have g : (m:ℤ)^1 ∣ polyW h k c n x := by
    simp only [pow_one,m,Nat.cast_mul,Nat.cast_pow]
    exact upgrade (P:=fun z => polyW h k c n z) ec hit expand dv
  have ht : (∑ i ∈ range (h+1), |c i| *(V:ℤ)^(k-i)*(U:ℤ)^(i-k)) < (m:ℤ) := by
    simp only [m,Nat.cast_mul,Nat.cast_pow]
    exact height.trans_le (by gcongr)
  let w : ℤ := ∑ i ∈ range (h+1), c i*(y:ℤ)^(k-i)*(x:ℤ)^(i-k)
  have ew : polyW h k c n x=(x:ℤ)^k*w := by
    unfold polyW w
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [eq,Nat.cast_mul,mul_pow]
    have hx : (x:ℤ)^(k-i)*(x:ℤ)^i=(x:ℤ)^k*(x:ℤ)^(i-k) := by
      rw [← pow_add,← pow_add,show k-i+i=k+(i-k) by omega]
    linear_combination c i*(y:ℤ)^(k-i)*hx
  rw [pow_one,ew] at g
  rw [ew]
  have xx := (co.of_dvd_left (show x ∣ n from ⟨y,eq⟩)).symm.pow_right k
  have cc : IsCoprime (m:ℤ) ((x:ℤ)^k) := by
    have bx := Nat.gcd_eq_gcd_ab m (x^k)
    rw [xx.gcd_eq_one] at bx
    exact ⟨Nat.gcdA m (x^k),Nat.gcdB m (x^k),by
      push_cast at bx; rw [mul_comm _ ((m:ℤ)),mul_comm _ ((x:ℤ)^k)]; exact bx.symm⟩
  have hw : |w| < (m:ℤ) := by
    have x' : (x:ℤ)≤U := by exact_mod_cast xu
    have y' : (y:ℤ)≤V := by exact_mod_cast yv
    apply lt_of_le_of_lt _ ht
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    simp only [abs_mul,abs_pow,Int.abs_natCast]
    gcongr
  have z : w=0 := by
    by_contra ne
    have d := cc.dvd_of_dvd_mul_left g
    have da : (m:ℤ) ∣ |w| := by
      rcases le_total 0 w with l|l
      · rwa [abs_of_nonneg l]
      rwa [abs_of_nonpos l,dvd_neg]
    exact (not_le_of_gt hw) (Int.le_of_dvd (abs_pos.mpr ne) da)
  rw [z,mul_zero]

end BitRace.Hidden
