import RaceIntervalSplit
import RaceIntervalKey
import RaceIntervalCut

/-! 两段覆盖、平方重数与异侧阶。窗口只对乘子取下界。 -/
namespace BitRace.Sieve
open BitRace.Interval
variable {A C H i j f E B n : ℕ}

def Box (A C H d : ℕ) : Prop :=
  H^2 ≤ d ∧ H*C ≤ (A*H+1)*d+H^2 ∧ (A*H-1)*d ≤ H*C+H^2

def bulk (C : ℕ) (S : Finset ℕ) := Nat.gcd C (∏ d ∈ S, d)
def cover (C H : ℕ) (S : Finset ℕ) :=
  Nat.lcm (Nat.gcd C (H-1).factorial) (bulk C S)

theorem splitKey {s : ℤ} (sp : |s|≤1) (pf : 0<f) (fc : f ∣ C)
    (pi : 0 < i) (pj : 0 < j) (fi : f ∣ i) (fj : f ∣ j)
    (eq : (C:ℤ)=A*(↑(i*j):ℤ)+j+s*i)
    (S : Finset ℕ) (full : ∀ d, Box A C H d → d ∈ S) :
    (f ∣ Nat.gcd C (H-1).factorial ∨ f^2 ∣ bulk (C^2) S) ∧
    f ∣ cover C H S ∧ cover C H S ∣ C := by
  refine ⟨?_,?_,Nat.lcm_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)⟩
  · by_cases h : f < H
    · exact Or.inl (Nat.dvd_gcd fc (Nat.dvd_factorial pf (by omega)))
    have k := full _ (brackets sp (le_trans (not_lt.mp h) (Nat.le_of_dvd pi fi))
      (le_trans (not_lt.mp h) (Nat.le_of_dvd pj fj)) rfl eq)
    exact Or.inr (Nat.dvd_gcd (pow_dvd_pow_of_dvd fc 2) (by
      rw [sq]; exact (Nat.mul_dvd_mul fi fj).trans (Finset.dvd_prod_of_mem _ k)))
  by_cases h : f < H
  · exact (Nat.dvd_gcd fc (Nat.dvd_factorial pf (by omega))).trans (Nat.dvd_lcm_left ..)
  have k := full _ (brackets sp (le_trans (not_lt.mp h) (Nat.le_of_dvd pi fi))
    (le_trans (not_lt.mp h) (Nat.le_of_dvd pj fj)) rfl eq)
  exact (Nat.dvd_gcd fc ((fi.trans (dvd_mul_right ..)).trans
    (Finset.dvd_prod_of_mem (fun d : ℕ => d) k))).trans (Nat.dvd_lcm_right ..)

theorem missing (pa : 0<A) (ev : E ∣ A*C) :
    ∃ g d f : ℕ, g=Nat.gcd A E ∧ A=g*d ∧ E=g*f ∧ f.Coprime d ∧ f ∣ C := by
  have pos := Nat.gcd_pos_of_pos_left E pa
  have cp := Nat.coprime_div_gcd_div_gcd pos
  have aa := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A E)).symm
  have ee := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A E)).symm
  refine ⟨_,_,_,rfl,aa,ee,cp.symm,cp.symm.dvd_of_dvd_mul_left ?_⟩
  apply (Nat.mul_dvd_mul_iff_left pos).mp
  rw [←mul_assoc,←aa,←ee]
  exact ev

/-- 异侧只需要知道阶整除 B。小乘子须兼顾两种方向，大乘子可共用乘积。 -/
def cross (A B H : ℕ) (S : Finset ℕ) :=
  Nat.gcd B ((∏ t ∈ Finset.Ico 1 H, (A*t)*(A*t+2)) * (A*(∏ d ∈ S, d)))

theorem opposite (pi : 0 < i) (pj : 0 < j) (ev : E ∣ B)
    (eq : C=A*(i*j)+j+i)
    (dir : (E ∣ A*i ∧ E ∣ A*j+2) ∨ (E ∣ A*i+2 ∧ E ∣ A*j))
    (S : Finset ℕ) (full : ∀ d, Box A C H d → d ∈ S) :
    E ∣ cross A B H S := by
  apply Nat.dvd_gcd ev
  have small (t : ℕ) (p : 0<t) (h : t<H) (v : E ∣ A*t ∨ E ∣ A*t+2) :
      E ∣ ∏ u ∈ Finset.Ico 1 H, (A*u)*(A*u+2) := by
    have m : t ∈ Finset.Ico 1 H := Finset.mem_Ico.mpr ⟨p,h⟩
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ m)
    exact v.elim (fun w => dvd_mul_of_dvd_left w _) (fun w => dvd_mul_of_dvd_right w _)
  by_cases a : i<H
  · exact dvd_mul_of_dvd_left (small i pi a (by tauto)) _
  by_cases b : j<H
  · exact dvd_mul_of_dvd_left (small j pj b (by tauto)) _
  have z := full (i*j) (brackets (s:=1) (by decide) (by omega : H ≤ i) (by omega : H ≤ j)
    rfl (by rw [one_mul];exact_mod_cast eq))
  have d : E ∣ A*(i*j) := by
    rcases dir with h|h
    · rw [←mul_assoc];exact dvd_mul_of_dvd_left h.1 _
    rw [mul_comm i,←mul_assoc];exact dvd_mul_of_dvd_left h.2 _
  exact dvd_mul_of_dvd_right (d.trans (Nat.mul_dvd_mul_left A
    (Finset.dvd_prod_of_mem (fun d : ℕ => d) z))) _

end BitRace.Sieve
