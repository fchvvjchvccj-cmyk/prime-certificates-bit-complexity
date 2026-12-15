import tools.e3.JointSplit
namespace BitRace.JointGrid
set_option maxHeartbeats 900000
variable {a b k g w m : ℤ}

/-- 当 y 正次数项带 x² 时，从常数项产生另一个未知约数。 -/
theorem second (root : k^2 ∣ a+b*k) (ma : a ∣ m)
    (center : m^2 ∣ a+b*w) (common : IsCoprime (b/g) m)
    (gb : g ∣ b) : k ∣ m ∧ k^2 ∣ g*(k-w) := by
  have ka : k ∣ a := by
    have u := (dvd_pow_self k (by decide : 2≠0)).trans root
    simpa using dvd_sub u (dvd_mul_left k b)
  have km := ka.trans ma
  have h := dvd_sub root ((pow_dvd_pow_of_dvd km 2).trans center)
  obtain ⟨u,v,id⟩ := common
  have t : k^2 ∣ b*(k-w) := by convert h using 1;ring
  have eq : g*(k-w) = (u*(2-u*(b/g)))*(b*(k-w))+v^2*(g*(k-w))*m^2 := by
    have d := Int.ediv_mul_cancel gb
    calc
      _ = (1-(1-u*(b/g))^2+v^2*m^2)*(g*(k-w)) := by
        rw [show 1-u*(b/g)=v*m by linear_combination -id];ring
      _ = _ := by
        rw [show b*(k-w)=(b/g)*g*(k-w) by rw [d]]
        ring
  refine ⟨km,?_⟩
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right t _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd km 2) _)

theorem secondPower {b i : ℕ} {s : ℤ} (km : k ∣ m)
    (dw : k^2 ∣ g*(k-w)) (ds : m^(b-2*i) ∣ s) :
    k^b ∣ g^i*s*(k-w)^i := by
  have e := mul_dvd_mul ((pow_dvd_pow_of_dvd km _).trans ds) (pow_dvd_pow_of_dvd dw i)
  rw [← pow_mul,← pow_add,mul_pow] at e
  rw [mul_comm (g^i),mul_assoc]
  exact (pow_dvd_pow k (by omega)).trans e
end BitRace.JointGrid
