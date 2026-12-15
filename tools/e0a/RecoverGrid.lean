import HiddenEnd

/-! 双重整除格的整数捕获及统一窗口消去。 -/
namespace BitRace.Recover
open Finset

theorem localPower {N r t m d : ℕ} {z : ℤ} {c : ℕ → ℤ}
    (dv : r ∣ N) (eq : (r:ℤ) ∣ (t:ℤ)-z)
    (coef : ∀ i ≤ d, (N:ℤ)^(m-i) ∣ c i) :
    (r:ℤ)^m ∣ ∑ i ∈ range (d+1), c i*((t:ℤ)-z)^i := by
  apply dvd_sum
  intro i hi
  have h := dvd_trans (pow_dvd_pow_of_dvd (show (r:ℤ) ∣ N by exact_mod_cast dv) (m-i))
    (coef i (Nat.le_of_lt_succ (mem_range.mp hi)))
  refine dvd_trans ?_ (mul_dvd_mul h (pow_dvd_pow_of_dvd eq i))
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem center {C H t : ℕ} {z : ℤ} (dv : H*t+1 ∣ C)
    (inv : (C:ℤ) ∣ H*z+1) :
    ((H*t+1:ℕ):ℤ) ∣ (t:ℤ)-z := by
  have u : ((H*t+1:ℕ):ℤ) ∣ H*z+1 :=
    dvd_trans (by exact_mod_cast dv : ((H*t+1:ℕ):ℤ) ∣ (C:ℤ)) inv
  have v := dvd_sub (dvd_mul_of_dvd_right u (t:ℤ))
    (dvd_mul_of_dvd_right (dvd_refl ((H*t+1:ℕ):ℤ)) z)
  push_cast at *
  convert v using 1
  ring

theorem capture {C M H t L U a b d : ℕ} {z : ℤ} {c A : ℕ → ℤ}
    (dv : H*t+1 ∣ C) (dm : t ∣ M) (inv : (C:ℤ) ∣ H*z+1)
    (lo : L ≤ t) (hi : t ≤ U)
    (shift : (∑ i ∈ range (d+1), c i*(t:ℤ)^i) =
      ∑ i ∈ range (d+1), A i*((t:ℤ)-z)^i)
    (ac : ∀ i ≤ d, (C:ℤ)^(a-i) ∣ A i)
    (bc : ∀ i ≤ d, (M:ℤ)^(b-i) ∣ c i)
    (height : (∑ i ∈ range (d+1), |c i| * (U:ℤ)^i) < (H:ℤ)^a*L^(a+b)) :
    (∑ i ∈ range (d+1), c i*(t:ℤ)^i) = 0 := by
  let w := ∑ i ∈ range (d+1), c i*(t:ℤ)^i
  have cp : IsCoprime ((H*t+1:ℕ):ℤ) (t:ℤ) := by
    refine ⟨1,-(H:ℤ),?_⟩
    push_cast
    ring
  have ha : ((H*t+1:ℕ):ℤ)^a ∣ w := by
    unfold w
    rw [shift]
    exact localPower dv (center dv inv) ac
  have hb : (t:ℤ)^b ∣ w := by
    simpa only [sub_zero,w] using localPower (z:=0) (t:=t) dm (by simp) bc
  have both := cp.pow.mul_dvd ha hb
  have wt : |w| < ((H*t+1:ℕ):ℤ)^a*(t:ℤ)^b := by
    refine lt_of_le_of_lt ?_ (height.trans_le ?_)
    · unfold w
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      simp only [abs_mul,abs_pow,Int.abs_natCast]
      gcongr
    · rw [pow_add,← mul_assoc,← mul_pow]
      push_cast
      have ht : (H:ℤ)*L ≤ (H:ℤ)*t+1 := by
        exact le_trans (by gcongr : (H:ℤ)*L ≤ (H:ℤ)*t) (by omega)
      gcongr
  by_contra ne
  have v : ((H*t+1:ℕ):ℤ)^a*(t:ℤ)^b ∣ |w| := by
    rcases le_total 0 w with l|l
    · rwa [abs_of_nonneg l]
    rwa [abs_of_nonpos l,dvd_neg]
  exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr ne) v)) wt

theorem uniform {d a b L W k H : ℕ} (pos : 0<L) (bal : d=2*(a+b))
    (room : k*W^(d*(d+1)) < H^(2*a*(d+1))) :
    k*(L*W)^(d*(d+1)) < H^(2*a*(d+1))*L^(2*(a+b)*(d+1)) := by
  rw [mul_pow,mul_comm (L^(d*(d+1))),← mul_assoc]
  rw [← bal]
  exact Nat.mul_lt_mul_of_pos_right room (by positivity)

theorem slice {r H J K u d v E l M : ℕ}
    (eq : r-1=H*J*3^u*d) (le : u≤K) (ed : d ∣ l*E)
    (mul : M=3^K*(l*E)*v) (pos : 0<H*J) :
    (r-1)/(H*J) ∣ M := by
  rw [eq,mul_assoc (H*J),Nat.mul_div_cancel_left _ pos,mul]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (pow_dvd_pow 3 le) ed) _

theorem deficit {d E : ℕ} :
    d ∣ d / Nat.gcd d E * E := by
  have g := Nat.gcd_dvd_left d E
  have v := Nat.mul_dvd_mul_left (d / Nat.gcd d E) (Nat.gcd_dvd_right d E)
  rwa [Nat.div_mul_cancel g] at v

end BitRace.Recover
