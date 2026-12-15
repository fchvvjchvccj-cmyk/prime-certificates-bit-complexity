import RaceSquareEnd

/-! 自适应整除查询在最大真输入上的必经路径。只作询问模型下界。 -/
namespace BitRace.Square
open BitRace.CubicGate.Actual.Parts

theorem key {g q b : ℕ} (pg : 0<g) (pr : q.Prime) (u : b ∣ g*q)
    (no : ¬ b ∣ g) : rem b g=q := by
  have h : rem b g ∣ q := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right b pg)
    rwa [restore,Nat.dvd_gcd_mul_iff_dvd_mul]
  rcases (Nat.dvd_prime pr).mp h with a|a
  · have t := restore b g
    rw [a,mul_one] at t
    exact (no (t ▸ Nat.gcd_dvd_right b g)).elim
  exact a

theorem path {g N : ℕ} (Q : Finset ℕ) (pg : 0<g) (gd : g ∣ N)
    (correct : ∀ y, y ∣ N → (∀ b ∈ Q, b ∣ g ↔ b ∣ y) → y ∣ g)
    (q : ℕ) (pr : q.Prime) (dv : q ∣ N/g) :
    ∃ b ∈ Q, rem b g=q := by
  by_contra none
  have a : g*q ∣ N := by
    have t := Nat.mul_dvd_mul_left g dv
    rwa [Nat.mul_div_cancel' gd] at t
  have h : g*q ∣ g := correct _ a (by
    intro b hb
    refine ⟨fun u => u.trans (dvd_mul_right ..),fun h => ?_⟩
    by_contra no
    exact none ⟨b,hb,key pg pr h no⟩)
  have t := Nat.le_of_dvd pg h
  nlinarith [pr.one_lt]

end BitRace.Square
