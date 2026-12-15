import RaceSquareKey

/-! 接受路径的全部相容指标。正查询用任意精确公倍约束 A 表示。 -/
namespace BitRace.Interval
open BitRace.CubicGate.Actual.Parts
variable {A N M I q T : ℕ}

theorem strip (b A d : ℕ) (ap : 0<A) :
    b ∣ A*d ↔ rem b A ∣ d := by
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul]
  nth_rw 1 [←restore b A]
  exact Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right b ap)

def Fits (A N : ℕ) (no : Finset ℕ) (I : ℕ) : Prop :=
  A ∣ I ∧ I ∣ N ∧ ∀ b ∈ no, ¬b ∣ I

theorem compatible (eq : N=A*M) (pa : 0<A) (no : Finset ℕ) :
    Fits A N no I ↔ ∃ d, I=A*d ∧ d ∣ M ∧ ∀ b ∈ no, ¬rem b A ∣ d := by
  subst N
  constructor
  · rintro ⟨⟨d,rfl⟩,h,w⟩
    exact ⟨d,rfl,(Nat.mul_dvd_mul_iff_left pa).mp h,
      fun b hb u => w b hb ((strip b A d pa).mpr u)⟩
  · rintro ⟨d,rfl,h,w⟩
    exact ⟨dvd_mul_right ..,Nat.mul_dvd_mul_left A h, fun b hb u => w b hb ((strip b A d pa).mp u)⟩

theorem necessary {no : Finset ℕ} (eq : N=A*M) (pa : 0<A)
    (ok : Fits A N no I) (sound : ∀ y, Fits A N no y → T<N/y)
    (pr : q.Prime) (dv : q ∣ M) (small : M/q≤T) :
    ∃ b ∈ no, rem b A=q := by
  by_contra miss
  have test : Fits A N no (A*q) := by
    refine ⟨dvd_mul_right ..,by rw [eq];exact Nat.mul_dvd_mul_left _ dv,?_⟩
    intro b hb h
    exact miss ⟨b,hb,Square.key pa pr h (fun v => ok.2.2 b hb (v.trans ok.1))⟩
  have less := sound _ test
  rw [eq,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ pa] at less
  omega

theorem extract {no : Finset ℕ} (eq : N=A*M) (pa : 0<A) (pn : 0<N)
    (ok : Fits A N no I) (sound : ∀ y, Fits A N no y → T<N/y)
    (pr : q.Prime) (dv : q ∣ N) (small : N/q≤T) :
    ∃ b ∈ no, rem b A=q := by
  have en := Nat.div_le_div_left (Nat.le_of_dvd (by
    exact Nat.pos_of_dvd_of_pos ok.2.1 pn) ok.1) (show 0<A from pa) (a:=N)
  have d : q ∣ M := by
    rcases pr.dvd_mul.mp (eq ▸ dv : q ∣ A*M) with d|d
    · have y := Nat.div_le_div_left (Nat.le_of_dvd pa d) pr.pos (a:=N)
      exact False.elim (by have := sound I ok;omega)
    exact d
  have le : M≤N := by rw [eq];nlinarith
  exact necessary eq pa ok sound pr d ((Nat.div_le_div_right le).trans small)

end BitRace.Interval
