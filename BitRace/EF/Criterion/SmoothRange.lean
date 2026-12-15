import BitRace.EF.Criterion.SmoothCount

/-! 从显式位长起，b²/12 以内的小素数已经足够构成超过平方根个短分数。 -/

namespace BitRace.EF.Criterion.Smooth

open Nat

def cutoff (b : ℕ) := b^2/12
def slots (n H : ℕ) := Nat.log H (n-1)/2
def base (b : ℕ) := 3*b/10

variable {n b H N k W : ℕ}

theorem log_control (hb : 2^20 ≤ b) (hh : H = cutoff b) (hw : W = H.size) :
    8 ≤ H ∧ 32 ≤ W ∧ 100*W ≤ b ∧ 40*W^2 < b := by
  have hx : 2^32 ≤ H := by
    have he := Nat.pow_le_pow_left hb 2
    unfold cutoff at hh
    omega
  have h₁ : 32 < W := hw.symm ▸ Nat.lt_size.mpr hx
  have h₂ : W ≤ b.size*2 := by
    rw [hw,Nat.size_le,pow_mul]
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide : 2 ≠ 0))
    rw [hh,cutoff]
    exact Nat.div_le_self _ _
  have step (i : ℕ) (hi : 20 ≤ i) : 160*(i+1)^2 < 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ 2]; nlinarith
  have hh' : 20 < b.size := Nat.lt_size.mpr hb
  have h₃ := (step (b.size-1) (by omega)).trans_le (Nat.lt_size.mp (by omega : b.size-1 < b.size))
  rw [Nat.sub_add_cancel (by omega)] at h₃
  have h₄ : 40*W^2 < b := by nlinarith only [Nat.pow_le_pow_left h₂ 2,h₃]
  exact ⟨by omega,h₁.le,by nlinarith,h₄⟩

theorem choose_slots (hn : 2 ≤ n) (hs : b = n.size) (hh : 8 ≤ H) (hw : W = H.size)
    (hw' : 32 ≤ W) (hl : 100*W ≤ b) (hq : 40*W^2 < b) (hk : k = slots n H) :
    H^(k+k) < n ∧ n ≤ H^((k+1)*2) ∧ 20*W ≤ k ∧ 20*(k+1)*W ≤ 11*b := by
  have he : k = Nat.log H (n-1)/2 := hk
  have h₁ : H^(k+k) < n := by
    have hv := Nat.pow_log_le_self H (by omega : n-1 ≠ 0)
    exact lt_of_le_of_lt ((Nat.pow_le_pow_right (by omega : 0 < H)
      (by omega : k+k ≤ Nat.log H (n-1))).trans hv) (by omega)
  have h₂ : n ≤ H^((k+1)*2) := by
    have hv := Nat.lt_pow_succ_log_self (by omega : 1 < H) (n-1)
    exact (by omega : n ≤ H^(Nat.log H (n-1)).succ).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h₃ : 20*W ≤ k := by
    have hp : H^(2*(20*W)) < n := by
      apply lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_size_self H) (by omega))
      rw [← pow_mul,← hw,← Nat.lt_size,← hs]
      nlinarith
    have := Nat.le_log_of_pow_le (by omega : 1 < H) (show H^(2*(20*W)) ≤ n-1 by omega)
    omega
  have hh' : 2^(W-1) ≤ H := Nat.lt_size.mp (by omega)
  have h₄ := (Nat.pow_le_pow_left hh' (k+k)).trans_lt (h₁.trans (Nat.lt_size_self n))
  rw [← pow_mul,← hs,Nat.pow_lt_pow_iff_right (by decide : 1 < 2),Nat.sub_mul,one_mul] at h₄
  refine ⟨h₁,h₂,h₃,?_⟩
  have he' : W*(k+k) < b+(k+k) := by omega
  nlinarith only [he',hl,Nat.mul_le_mul_right k hw']

theorem base_fit (hb : 2^20 ≤ b) (hh : H = cutoff b) (hw : W = H.size)
    (hp : H ≤ W*(N+1)) (hk : 20*(k+1)*W ≤ 11*b) :
    (k+1)*base b ≤ 2*(N-k+1-k) ∧ 21*H ≤ 20*(base b)^2 := by
  have ht : b^2 < 12*(H+1) ∧ 12*H ≤ b^2 := by unfold cutoff at hh; omega
  have hl : 10*base b ≤ 3*b ∧ 3*b ≤ 10*base b+9 := by unfold base; omega
  have hs := (log_control hb hh hw).2.1
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < W by omega)
    have he : N+1 ≤ N-k+1-k + (k+k) := by omega
    have hf : 200*(W*((k+1)*base b)) ≤ 33*b^2 := by
      nlinarith only [Nat.mul_le_mul hk hl.1]
    nlinarith only [ht.1,hp,hk,Nat.mul_le_mul_left W he,hf,
      Nat.mul_le_mul_left b hb,hb,Nat.zero_le W]
  · nlinarith only [ht.2,Nat.pow_le_pow_left hl.2 2,hl.1,Nat.mul_le_mul_left b hb,hb]

theorem gain (h : 21*H ≤ 20*(base b)^2) (hw : W = H.size)
    (hh : 0 < H) (hk : 20*W ≤ k) :
    H^(k+1) < (base b ^ k)^2 := by
  have amp : 2^W*20^k ≤ 21^k := by
    have step : 2^W*20^(20*W) ≤ 21^(20*W) := by
      rw [pow_mul,pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
    rw [hj,pow_add,pow_add,mul_left_comm]
    exact (by rw [mul_left_comm,← mul_assoc]; exact
      Nat.mul_le_mul step (Nat.pow_le_pow_left (by decide) _))
  apply Nat.lt_of_mul_lt_mul_left (a := 20^k)
  rw [pow_right_comm (base b)]
  calc
    _ = H * 20^k * H^k := by rw [pow_succ]; ring
    _ < 2^W * 20^k * H^k := by
      gcongr
      rw [hw]
      exact Nat.lt_size_self _
    _ ≤ 21^k * H^k := Nat.mul_le_mul_right _ amp
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left h _

theorem capacity (hn : 2 ≤ n) (hb : 2^20 ≤ n.size) (hh : H = cutoff n.size)
    (hk : k = slots n H) (hp : N = (pool H).card) :
    H^(k+k) < n ∧ n < ((N.choose k)*((N-k).choose k))^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := log_control hb hh rfl
  obtain ⟨hfit,high,lower,upper⟩ := choose_slots hn rfl h₁ rfl h₂ h₃ h₄ hk
  obtain ⟨hj,hs⟩ := base_fit hb hh rfl (hp.symm ▸ population h₁) upper
  have hc := many_subsets hj
  have hc' := hc.trans (Nat.choose_le_choose _ (Nat.sub_le _ _))
  have hg := gain hs rfl (by omega) lower
  rw [pow_mul] at high
  rw [sq (base n.size ^ k)] at hg
  exact ⟨hfit,high.trans_lt (Nat.pow_lt_pow_left (hg.trans_le
    (Nat.mul_le_mul hc' hc)) (by decide))⟩

end BitRace.EF.Criterion.Smooth
