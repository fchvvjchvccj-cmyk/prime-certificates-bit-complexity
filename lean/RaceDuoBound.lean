import RaceDuoDensity

/-! 两个投影阶分别整除相邻整数。即使它们在不同的因子上受到限制，
    也能将两道低阶检查的半径降到立方根量级。 -/
namespace BitRace.PlusTrace.Duo
variable {n p q x y T : ℕ}

def radius (b : ℕ) := 2^(b/3)

theorem room (n : ℕ) : n < 4*(radius n.size)^3 := by
  rw [radius,← pow_mul,show 4=(2:ℕ)^2 by decide,← pow_add,← Nat.size_le]
  omega

theorem halfDvd (d m : ℕ) (hd : 2*d ∣ m) : d ∣ m/2 := by
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by rw [hk,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]⟩

theorem merge (hc : x.Coprime y) {d : ℕ} (hx : 2*x ∣ d) (hy : 2*y ∣ d) :
    2*(x*y) ∣ d := by
  have he : 2 ∣ d := (dvd_mul_right _ _).trans hx
  have hm := hc.mul_dvd_of_dvd_of_dvd (halfDvd _ _ hx) (halfDvd _ _ hy)
  exact (Nat.mul_div_cancel' he) ▸ Nat.mul_dvd_mul_left 2 hm

theorem incompatible (hn : n=p*q) (hp : 1<p) (hpq : p≤q)
    (hw : n < 4*T^3) (hx : T<x) (hy : T<y)
    (h₁ : 2*x ∣ n-1) (h₂ : 2*x ∣ p-1)
    (h₃ : 2*y ∣ n+1) (h₄ : 2*y ∣ p-1 ∨ 2*y ∣ p+1) : False := by
  have hq : 1<q := by omega
  have hn₀ : q≤n := hn.symm ▸ Nat.le_mul_of_pos_left q (by omega)
  have hc : x.Coprime y := by
    have he : (n+1)/2=(n-1)/2+1 := by omega
    have h : ((n-1)/2).Coprime ((n+1)/2) := by rw [he,Nat.coprime_self_add_right];simp
    exact (h.of_dvd_left (halfDvd _ _ h₁)).of_dvd_right (halfDvd _ _ h₃)
  have ha : 2*T ≤ p := by have := Nat.le_of_dvd (by omega : 0<p-1) h₂;omega
  have hb : 2*(x*y) ≤ q := by
    rcases h₄ with h|h
    · have := Nat.le_of_dvd (by omega : 0<p-1) (merge hc h₂ h)
      omega
    · have hd : 2*x ∣ q-1 := by
        have he : n-1-(p-1)*q=q-1 := by rw [Nat.sub_mul,one_mul,← hn];omega
        rw [← he]
        exact Nat.dvd_sub h₁ (dvd_mul_of_dvd_left h₂ _)
      have hf : 2*y ∣ q-1 := by
        have he : (p+1)*q-(n+1)=q-1 := by rw [add_mul,one_mul,← hn];omega
        rw [← he]
        exact Nat.dvd_sub (dvd_mul_of_dvd_left h _) h₃
      have := Nat.le_of_dvd (by omega : 0<q-1) (merge hc hd hf)
      omega
  have hb' := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx.le hy.le)).trans hb
  exact hw.not_ge (by rw [hn,show 4*T^3=2*T*(2*(T*T)) by ring];exact Nat.mul_le_mul ha hb')

end BitRace.PlusTrace.Duo
