import BitRace.Replay.FactorPrime

/-! 选择固定控制可容纳的最大幂块。单个至多 128 位的固定素因子，
    提取、额外一次恢复帧与八步字门合计不超过 b²/512。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

open Marked.MontGuard
variable {q j k v b i : ℕ}

/-- 控制表确定时即取定，执行中无需求对数。 -/
def span (K q : ℕ) := Nat.log q (2^K-1)

theorem window_aux {l c : ℕ} (hl : 0 < l) (hk : l+c ≤ K)
    (h : 1 < q) (small : q ≤ 2^c) :
    0 < span K q ∧ q^span K q < 2^K ∧ 2^l ≤ q^span K q := by
  have large : 2^c < (2:ℕ)^K := Nat.pow_lt_pow_right (by decide) (by omega)
  have plus := Nat.lt_pow_succ_log_self h (2^K-1)
  have room := Nat.pow_log_le_self q (show 2^K-1≠0 by omega)
  unfold span
  refine ⟨Nat.log_pos h (by omega),by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^c by positivity)
  rw [← pow_add]
  rw [pow_succ] at plus
  have bound : 2^K ≤ q^(Nat.log q (2^K-1))*q := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
    (bound.trans (Nat.mul_le_mul_left _ small))

theorem window (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^128) :
    0 < span K q ∧ q^span K q < 2^K ∧ 2^16256 ≤ q^span K q :=
  window_aux (by decide : 0 < 16256) hk hq.one_lt small

theorem layers {c : ℕ} (hq : q.Prime) (bound : 2^c ≤ q^j)
    (eq : n-1=q^k*v) (hv : 0 < v) : c*(k/j) < n.size := by
  apply Nat.lt_size.mpr
  calc
    _ = ((2:ℕ)^c)^(k/j) := pow_mul _ _ _
    _ ≤ (q^j)^(k/j) := Nat.pow_le_pow_left bound _
    _ ≤ q^k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq.pos (Nat.mul_div_le _ _)
    _ ≤ q^k*v := Nat.le_mul_of_pos_right _ hv
    _ ≤ n := eq.symm.le.trans (Nat.sub_le _ _)

theorem short (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^128)
    (eq : n-1=q^k*v) (hv : 0 < v) :
    16256*(k/span K q) < n.size := by
  exact layers hq (window hk hq small).2.2 eq hv

theorem trip (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    Sweep.cost (wide K) (limbs b K) ≤ 23*b := by
  let N := limbs b K
  have H : K*N ≤ b+K+1 := Nat.mul_div_le (b+K+1) K
  have L := Nat.mul_le_mul_right N hk
  change 4*(5*K+1+1)*N+4 ≤ 23*b
  rw [show 4*(5*K+1+1)*N+4=20*(K*N)+8*N+4 by ring]
  omega

theorem budget (hk : 16384 ≤ K) (hb : 8*K ≤ b) (left : 16256*i < b) :
    512*(bill K (limbs b K) i + Sweep.cost (wide K) (limbs b K) + 8) ≤ b^2 := by
  have ratio : 512*((i+3)*23+1) ≤ b := by omega
  have base := trip hk hb
  let C := Sweep.cost (wide K) (limbs b K)
  calc
    _ = 512*((i+3)*C+8) := by unfold bill C;ring
    _ ≤ 512*((i+3)*(23*b)+b) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ base) (by omega))
    _ = 512*((i+3)*23+1)*b := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ ratio

theorem paid (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^128)
    (eq : n-1=q^k*v) (hv : 0 < v) :
    512*(bill K (limbs n.size K) (k/span K q) + Sweep.cost (wide K) (limbs n.size K) + 8)
      ≤ n.size^2 := budget hk hb (short hk hq small eq hv)

end BitRace.Frame.Factor
