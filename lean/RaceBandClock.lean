import RaceBoth

/-! 固定余数类的素数会遍历整个候选窗口。
    仅对每项至少有一个独占指令位置的实现收取这笔费用。 -/
namespace BitRace.PlusTrace.Band

open Route Replay Replay.TwoTests
variable {n u t : ℕ}

theorem big (b : ℕ) (hb : 64 ≤ b) : 128*b^4 < (2:ℕ)^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have he : (b+1)^4 < 2*b^4 := by
      have hs := Nat.pow_le_pow_left (by omega : 8*(b+1) ≤ 9*b) 4
      have : 0 < b^4 := by positivity
      nlinarith only [hs,this]
    rw [pow_succ (2:ℕ) b]
    omega

theorem late (L : ℕ) : ∃ n > L, ∃ u, n.Prime ∧ n%8=3 ∧ 64 ≤ n.size ∧
    n+1 = 4*u ∧ Odd u ∧ n.size^2 < span 2 u ∧
    small n 4 (span 2 u) = false ∧ window n 4 u (span 2 u) = false := by
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (L+2^64)
    (by decide : (8:ℕ) ≠ 0) (by decide : Nat.Coprime 3 8)
  have h8 : p%8=3 := hm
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
  exact ⟨p,by omega,u,pr,h8,hb.le,he,ho,hl,hw⟩

theorem overLimit (hb : 64 ≤ n.size) (hn : n.size^2 < span 2 u)
    (paid : Fin (span 2 u - 1) ↪ Fin t) : CM.V n.size < t ∧ CM.U n.size < t := by
  have ht := Fintype.card_le_of_embedding paid
  simp only [Fintype.card_fin] at ht
  have ht₁ : n.size^2 ≤ t := by omega
  have hu : CM.U n.size < t := by nlinarith [CM.U_upper n.size]
  exact ⟨(CM.V_le_U _).trans_lt hu,hu⟩

/-- 新后端可以复用已有的一位重放树，计时仍由真实执行证明提供。 -/
def adapt {S : Type} (M : S → Cmd S) (q : Bool → S) (W : ℕ → ℕ)
    (run : ∀ n : ℕ, Runs M (q (usePlus n.bits)) [] n.bits.reverse []
      (ticks (W n) (both n))) : Backend S where
  code := M
  entry := q
  work := W
  trace n := by rw [← same];exact run n

end BitRace.PlusTrace.Band
