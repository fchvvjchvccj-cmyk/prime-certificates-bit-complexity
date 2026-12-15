import BitRace.EF.Criterion.Compact
import BitRace.EF.Criterion.ProductBudget

/-! 固定轮筛之后仍能进入大素数 q 分支的奇合数。这里不假设存在无穷多安全素数。
    只对按指定顺序进行投影和检查的程序给出延迟路径。 -/

namespace BitRace.EF.Criterion.Late

open BitRace.Replay.Composite Window

variable {n q u M : ℕ}

theorem high (hn : n = q*u+1) (hq : 256*(u+1) < q) :
    n < (2 ^ scale 2 n.size) ^ 8 ∧ (2 ^ scale 2 n.size)^4 ≤ q := by
  have hf := scale_fits (by decide : 2 ≤ 2) n
  have hh := (scale_bounds (by decide : 2 ≤ 2) n.size).2
  have h₀ : 0 < n := by omega
  have hs := Nat.size_pos.mpr h₀
  have he : 2 ^ n.size ≤ 2 * n := by
    calc
      _ = 2 * 2 ^ (n.size-1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
  refine ⟨hf, (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp ?_⟩
  calc
    _ = 2 ^ (scale 2 n.size * 8) := by rw [← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (7 + n.size) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^7 * (2*n) := by rw [pow_add]; exact Nat.mul_le_mul_left _ he
    _ ≤ _ := by nlinarith only [hn,hq,Nat.mul_le_mul_right q hq.le]

def Delay (M n q u : ℕ) : Prop :=
  n = q*u+1 ∧ n % 2 = 1 ∧ n.Coprime M ∧ ¬ n.Prime ∧ q.Prime ∧
  (2 ^ scale 2 n.size)^4 ≤ q ∧ (∀ j, ¬ Hit q u j) ∧
  1 < 2^u ∧ 2^u < n ∧ ¬ (2^u % n) ^ q ≡ 1 [MOD n] ∧
  n.size ≤ q.size + u.size + 1

theorem family (hm : 0 < M) (b : ℕ) :
    ∃ q : ℕ, let u := 2*M
             let n := q*u+1
             b < n.size ∧ Delay M n q u := by
  let u := 2*M
  have hu : 0 < u := by unfold u; omega
  obtain ⟨q,hq,hb,he⟩ := Nat.exists_prime_gt_modEq_one (k := u+1)
    (2^b + 2^u + 256*(u+1)) (by omega)
  let n := q*u+1
  have hn : n = q*u+1 := rfl
  have hq' : 256*(u+1) < q := lt_of_le_of_lt (Nat.le_add_left _ _) hb
  have h₂b : 2^b + 2^u < q := lt_of_le_of_lt (Nat.le_add_right _ _) hb
  clear hb
  have hl := Nat.le_mul_of_pos_right q hu
  have h₀ : 1 < n := by omega
  have hc : ¬ n.Prime := by
    intro hp
    have hd : u+1 ∣ n := by
      have hm' : n ≡ u+1 [MOD u+1] := by simpa only [hn,one_mul] using (he.mul_right u).add_right 1
      exact (hm'.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    have := hp.eq_one_or_self_of_dvd _ hd
    omega
  have hy : 1 < 2^u := Nat.one_lt_two_pow hu.ne'
  have hy' : 2^u < n := (Nat.le_add_left _ _).trans_lt (h₂b.trans_le (hl.trans (Nat.le_succ _)))
  obtain ⟨h₁,h₂⟩ := high hn hq'
  refine ⟨q,Nat.lt_size.mpr ((Nat.le_add_right _ _).trans (h₂b.le.trans (hl.trans (Nat.le_succ _)))),hn,?_,?_,hc,hq,h₂,?_,hy,hy',?_,?_⟩
  · have : n = 2*(q*M)+1 := by rw [hn]; unfold u; ring
    change n % 2 = 1
    omega
  · have hd : M ∣ q*u := dvd_mul_of_dvd_right (dvd_mul_left M 2) q
    exact Nat.Coprime.of_dvd_right hd (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  · intro j h
    have hj := h.1
    change j < (u-1)/q at hj
    rw [Nat.div_eq_of_lt (by omega : u-1 < q)] at hj
    omega
  · intro h
    rw [Nat.mod_eq_of_lt hy'] at h
    exact hc (k_two hq hn h₁ h₂ hy hy' h)
  · have hs := Binary.pred_size h₀
    rw [hn, Nat.add_sub_cancel] at hs
    exact hs.trans (Nat.succ_le_succ (Binary.size_mul _ _))

end BitRace.EF.Criterion.Late
