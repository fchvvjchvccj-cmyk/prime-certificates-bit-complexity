import SqMod
import SqSplit
namespace BitRace.Sq
variable {k d i t : ℕ}

theorem cop (hk : 3≤k) (de : d^2=k+1) (h : ¬3 ∣ i) : d.Coprime (U k i) := by
  have dd : d ∣ k+1 := de ▸ dvd_pow_self _ (by decide : 2≠0)
  rcases (off hk h).1 with a|a
  · have u := Nat.gcd_dvd_right d (U k i)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right u).mp ((Nat.gcd_dvd_left _ _).trans (dd.trans a)))
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,a.of_dvd dd,←Nat.gcd_rec]
  simp

theorem modSq (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0<8)
  interval_cases x%8 <;> decide

theorem sqThree (x : ℕ) : x^2%3≠2 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0<3)
  interval_cases x%3 <;> decide

theorem vm (hk : 3≤k) (de : d^2=k+1) (ed : 2 ∣ d) (h : ¬3 ∣ i) : V k i%4=3 := by
  have l : 4 ∣ k+1 := by rw [←de];exact pow_dvd_pow_of_dvd ed 2
  have := l.trans (off hk h).2
  omega

theorem cleanOff (hk : 3≤k) (de : d^2=k+1) (ed : 2 ∣ d) (h : ¬3 ∣ i) (hi : 1 < i)
    (eq : d*U k i=3*t^2) : False := by
  have c := cop hk de h
  obtain ⟨g,hg⟩ : ∃ g, 4 ∣ d ∧ g=d := by
    rcases classify eq c with ⟨x,r⟩|⟨x,r⟩ <;> have := modSq x <;> exact ⟨d,by omega,rfl⟩
  have e : 8 ∣ k+1 := by
    rw [←de]; exact (show 8 ∣ 4^2 by decide).trans (pow_dvd_pow_of_dvd hg.1 2)
  have s : ∃ x, U k i=x^2 := by
    rw [mul_comm] at eq
    rcases classify eq c.symm with a|⟨x,r⟩
    · exact a
    have := modSq x
    rcases (off hk h).1 with a|a
    · have := e.trans a;omega
    · have p : U k i%8=1 := a.of_dvd e
      omega
  obtain ⟨x,hx⟩ := s
  by_cases ev : 2 ∣ i
  · obtain ⟨j,rfl⟩ := ev
    have v := vm hk de ed (show ¬3 ∣ j from fun l => h (dvd_mul_of_dvd_right l _))
    have cp : (V k j).Coprime (U k j) := by
      apply Nat.coprime_of_dvd
      intro p hp pv pu
      have r := dvd_pow pu (by decide : 2≠0)
      have z := dvd_add (dvd_pow pv (by decide : 2≠0)) (dvd_mul_of_dvd_right r 4)
      rw [det hk j] at z
      have b := (Nat.dvd_add_left (dvd_mul_of_dvd_right r (k^2))).mp z
      have u : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from b)
      rcases (Nat.dvd_prime Nat.prime_two).mp u with l|l
      · exact hp.ne_one l
      rw [l] at pv;omega
    rw [(twice hk j).1] at hx
    obtain ⟨y,hy⟩ := extract hx cp
    have := modSq y;omega
  obtain ⟨a,u,l⟩ := oddNeg hk hi ev
  rw [hx] at l
  exact noSq (vm hk de ed u) l
end BitRace.Sq
