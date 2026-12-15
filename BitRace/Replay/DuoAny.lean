import RaceDuoBound

/-! 只用同一个真因子和它的补因子。两个投影不再要求选到最小素因子，
    并允许使用不同的阶下界。 -/

namespace BitRace.PlusTrace.Duo.Free

variable {n p q x y U V : ℕ}

theorem coprime (hn : 1<n) (h₁ : 2*x ∣ n-1) (h₂ : 2*y ∣ n+1) : x.Coprime y := by
  have he : (n+1)/2=(n-1)/2+1 := by omega
  have h : ((n-1)/2).Coprime ((n+1)/2) := by rw [he,Nat.coprime_self_add_right];simp
  exact (h.of_dvd_left (halfDvd _ _ h₁)).of_dvd_right (halfDvd _ _ h₂)

/-- 一个因子至少为 2x+1，另一个至少为 2xy+1。 -/
theorem size (hn : n=p*q) (hp : 1<p) (hq : 1<q)
    (h₁ : 2*x ∣ n-1) (h₂ : 2*x ∣ p-1)
    (h₃ : 2*y ∣ n+1) (h₄ : 2*y ∣ p-1 ∨ 2*y ∣ p+1) :
    (2*x+1)*(2*(x*y)+1) ≤ n := by
  have hn₀ : q≤n := hn.symm ▸ Nat.le_mul_of_pos_left q (by omega)
  have hc := coprime (by omega : 1<n) h₁ h₃
  have hd : 2*x ∣ q-1 := by
    have he : n-1-(p-1)*q=q-1 := by rw [Nat.sub_mul,one_mul,← hn];omega
    rw [← he]
    exact Nat.dvd_sub h₁ (dvd_mul_of_dvd_left h₂ _)
  rcases h₄ with h|h
  · have := Nat.le_of_dvd (by omega : 0<p-1) (merge hc h₂ h)
    have := Nat.le_of_dvd (by omega : 0<q-1) hd
    rw [hn,mul_comm p]
    exact Nat.mul_le_mul (by omega) (by omega)
  · have hf : 2*y ∣ q-1 := by
      have he : (p+1)*q-(n+1)=q-1 := by rw [add_mul,one_mul,← hn];omega
      rw [← he]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left h _) h₃
    have := Nat.le_of_dvd (by omega : 0<q-1) (merge hc hd hf)
    have := Nat.le_of_dvd (by omega : 0<p-1) h₂
    rw [hn]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem incompatible (hn : n=p*q) (hp : 1<p) (hq : 1<q)
    (hw : n < 4*U^2*V) (hx : U<x) (hy : V<y)
    (h₁ : 2*x ∣ n-1) (h₂ : 2*x ∣ p-1)
    (h₃ : 2*y ∣ n+1) (h₄ : 2*y ∣ p-1 ∨ 2*y ∣ p+1) : False := by
  apply hw.not_ge
  apply le_trans _ (size hn hp hq h₁ h₂ h₃ h₄)
  rw [show 4*U^2*V=2*U*(2*(U*V)) by ring]
  exact Nat.mul_le_mul (by omega) ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx.le hy.le)).trans
    (Nat.le_succ _))

end BitRace.PlusTrace.Duo.Free
