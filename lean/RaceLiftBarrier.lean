import RaceLiftGain

/-! 对任意固定的奇数小因子表，总有无限多个大素数使后继奇部与它互素。
    该下界仅用于仍逐项试除的实现。 -/
namespace BitRace.PlusTrace.Lift
open Band

theorem transfer {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  apply Nat.coprime_of_dvd
  intro q hq ha hm
  have hv := (h.dvd_iff hm).mp ha
  have ht := (hb.of_dvd_left hv).of_dvd_right hm
  exact hq.ne_one (by simpa [Nat.Coprime] using ht)

theorem avoid (L m : ℕ) (ho : Odd m) :
    ∃ p > L, p.Prime ∧ p%8=3 ∧ (p+1).Coprime m := by
  have he : Nat.Coprime 8 m := (Nat.coprime_two_right.mpr ho).symm.pow_left 3
  obtain ⟨a,h₁,h₂⟩ := Nat.chineseRemainder he 3 1
  have hc : a.Coprime (8*m) :=
    (transfer h₁ (by decide : Nat.Coprime 3 8)).mul_right
      (transfer h₂ (Nat.coprime_one_left _))
  have hm : 0 < m := by obtain ⟨i,hi⟩ := ho;omega
  obtain ⟨p,hp,pr,hh⟩ := Nat.forall_exists_prime_gt_and_modEq L (by positivity) hc
  have h8 : p ≡ 3 [MOD 8] := (hh.of_dvd (dvd_mul_right _ _)).trans h₁
  have ht : p+1 ≡ 1+1 [MOD m] := ((hh.of_dvd (dvd_mul_left _ _)).trans h₂).add_right 1
  exact ⟨p,hp,pr,h8,transfer ht (Nat.coprime_two_right.mpr ho).symm⟩

theorem noDepth {p : ℕ} (h : (p+1).Coprime 3) (h8 : p%8=3) (B : ℕ) :
    depth B ((p+1)/4)=0 := by
  by_contra hn
  have hd := (dvd_pow_self 3 hn).trans (depth_dvd B ((p+1)/4))
  have he : 3 ∣ p+1 := by omega
  have : Nat.Coprime 3 3 := h.of_dvd_left he
  exact (by decide : ¬Nat.Coprime 3 3) this

theorem barrier (L m : ℕ) (hodd : Odd m) :
    ∃ p > L, ∃ u, p.Prime ∧ p%8=3 ∧ (p+1).Coprime m ∧
      (∀ B, depth B ((p+1)/4)=0) ∧ p+1=4*u ∧ Odd u ∧ p.size^2 < span 2 u ∧
      small p 4 (span 2 u) = false ∧ window p 4 u (span 2 u) = false ∧
      ∀ t : ℕ, (Fin (span 2 u-1) ↪ Fin t) → CM.V p.size < t ∧ CM.U p.size < t := by
  obtain ⟨p,hp,pr,h8,hc⟩ := avoid (L+2^64) (3*m) ((show Odd (3:ℕ) by decide).mul hodd)
  have hd : (p+1).Coprime 3 := hc.of_dvd_right (dvd_mul_right _ _)
  have hm : (p+1).Coprime m := hc.of_dvd_right (dvd_mul_left _ _)
  let u := (p+1)/4
  have he : p+1=4*u := by unfold u;omega
  have ho : Odd u := Nat.odd_iff.mpr (by unfold u;omega)
  have hb : 64 < p.size := Nat.lt_size.mpr (by omega)
  have hs : p.size ≤ 2+u.size := by
    rw [Nat.size_le,pow_add]
    have := Nat.lt_size_self u
    omega
  have hl : p.size^2 < span 2 u := by
    by_contra! h
    have ht : 2^p.size ≤ 128 * (span 2 u)^2 := by
      rw [show 128=(2:ℕ)^7 by decide,span,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hk := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    rw [← pow_mul] at hk
    exact (big _ hb.le).not_ge (ht.trans hk)
  have hw := clear (F := 4) (u := u) (H := span 2 u) pr
  rw [sieve,Bool.or_eq_false_iff] at hw
  exact ⟨p,by omega,u,pr,h8,hm,noDepth hd h8,he,ho,hl,hw.1,hw.2,fun _ => overLimit hb.le hl⟩

end BitRace.PlusTrace.Lift
