import TwinLocal

/-! 共同的错误方向对乘法封闭，重因子无需另分情况。 -/
namespace BitRace.TwinTrace

def Signed (m x : ℕ) := m ∣ x-1 ∨ m ∣ x+1

theorem mul {m x y : ℕ} (xp : 0 < x) (yp : 0 < y)
    (a : Signed m x) (b : Signed m y) : Signed m (x*y) := by
  rcases a with a|a <;> rcases b with b|b
  · left
    rw [show x*y-1=(x-1)*y+(y-1) by
      have h : x-1+1=x := by omega
      have t := congrArg (· * y) h
      rw [add_mul,one_mul] at t
      omega]
    exact dvd_add (dvd_mul_of_dvd_left a _) b
  · right
    rw [show x*y+1=(x-1)*y+(y+1) by
      have h : x-1+1=x := by omega
      nlinarith]
    exact dvd_add (dvd_mul_of_dvd_left a _) b
  · right
    rw [show x*y+1=(x+1)*y-(y-1) by rw [add_mul,one_mul]; omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left a _) b
  · left
    rw [show x*y-1=(x+1)*y-(y+1) by rw [add_mul,one_mul]; omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left a _) b

theorem closed {m n : ℕ} (pos : 0<n)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → Signed m p) : Signed m n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · left; simp [h]
    let p := n.minFac
    have pr : p.Prime := Nat.minFac_prime h
    have dv : p ∣ n := Nat.minFac_dvd n
    obtain ⟨q,hq⟩ := dv
    have qp : 0<q := Nat.pos_of_mul_pos_left (by rw [← hq]; exact pos : 0<p*q)
    have lt : q<n := by nlinarith [pr.one_lt]
    have qd : q ∣ n := ⟨p,by rw [hq,mul_comm]⟩
    have s := ih q lt qp (fun l pl d => all l pl (dvd_trans d qd))
    exact hq.symm ▸ mul pr.pos qp (all p pr ⟨q,hq⟩) s

theorem wrong {n F c : ℕ} (big : 4 ≤ F) (split : n+1=F*(2*c+1)) :
    ¬ Signed (2*F) n := by
  have h : n+1=2*F*c+F := by rw [split];ring
  rintro (a|a)
  · have z := Nat.dvd_sub a (dvd_mul_right (2*F) c)
    rw [show n-1-2*F*c=F-2 by omega] at z
    have := Nat.le_of_dvd (by omega : 0 < F-2) z
    omega
  · have z := Nat.dvd_sub a (dvd_mul_right (2*F) c)
    rw [show n+1-2*F*c=F by omega] at z
    have := Nat.le_of_dvd (by omega : 0 < F) z
    omega

theorem select {n M B : ℕ} (pos : 0<n) (bad : ¬Signed B n)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → Signed M p ∨ Signed B p) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Signed M p := by
  by_contra! no
  exact bad (closed pos (fun p pr dv => (all p pr dv).resolve_left (no p pr dv)))

theorem sizePrime {n M : ℕ} (bound : n+1<M*M) (dv : M ∣ n+1)
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Signed M p) (pos : 1<n) : n.Prime := by
  obtain ⟨p,pr,⟨q,eq⟩,dir⟩ := wit
  by_cases one : q=1
  · rwa [eq,one,mul_one]
  have pq : 1<q := by
    have h : q ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
    omega
  obtain ⟨x,hx,lt,⟨y,prod⟩,hit⟩ :=
    BitRace.Hidden.complementary eq pr.one_lt pq dv dir
  have x1 := (Nat.modEq_iff_dvd' hx.le).mp hit.symm
  have u := Nat.le_of_dvd (by omega : 0<x-1) x1
  have ym := Nat.dvd_sub dv (dvd_mul_of_dvd_left x1 y)
  rw [show n+1-(x-1)*y=y+1 by
    have h : x-1+1=x := by omega
    have t := congrArg (· * y) h
    rw [add_mul,one_mul] at t
    omega] at ym
  have v := Nat.le_of_dvd (by omega : 0<y+1) ym
  have h₁ : (M+1)*y ≤ x*y := by gcongr; omega
  have h₂ : (M+1)*M ≤ (M+1)*(y+1) := Nat.mul_le_mul_left _ v
  nlinarith

end BitRace.TwinTrace
