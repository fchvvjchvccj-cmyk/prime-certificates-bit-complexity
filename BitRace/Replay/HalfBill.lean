import BitRace.Replay.HalfJob
import LucasPair

/-! 仅对按二进制展开且每个平方实际支付双轮合并扫描价的实现给出限制。
    首投影与末次回验分开计算，不把所有奇次乘法等同为平方。 -/

namespace BitRace.ShortOrder.SquarePart.Cost

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Dispatch Marked.MontGuard Replay
variable {n K N b T v j c t M : ℕ}

/-- 指数从第一个一开始，其后 j 位需要 j 次平方。 -/
theorem first (hn : 1<n) (eq : n-1=T^2*v) (bits : v*T < 2^(j+1)) :
    n.size ≤ 2*(j+1) := by
  have hv : 0<v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eq
    omega
  have h : n-1 ≤ (v*T)^2 := by
    rw [eq,mul_pow,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  apply Nat.size_le.mpr
  rw [mul_comm, pow_mul]
  have ht : 0<T := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at eq
    simp at eq
    omega
  have pn : n ≤ (v*T)^2+1 := by omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (show v*T+1 ≤ 2^(j+1) from bits) 2)
  nlinarith [Nat.mul_pos hv ht]

theorem last (hn : 1<n) (eq : n-1=T^2*v) (small : v<T)
    (bits : T < 2^(j+1)) : n.size ≤ 3*(j+1) := by
  apply Nat.size_le.mpr
  rw [mul_comm,pow_mul]
  exact (over_cube eq hn small).trans_le (Nat.pow_le_pow_left bits.le _)

theorem rate {r : ℕ} (fit : b ≤ K*N) (sized : r*K ≤ 6*j) :
    r*b^2 ≤ j*LucasPair.price K N := by
  have le : N ≤ 2*((N+1)/2) := by omega
  calc
    _ ≤ r*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
    _ = r*K*(K*N^2) := by ring
    _ ≤ 6*j*(K*N^2) := Nat.mul_le_mul_right _ sized
    _ = 6*j*K*N*N := by ring
    _ ≤ 6*j*K*N*(2*((N+1)/2)) := Nat.mul_le_mul_left _ le
    _ = j*(((N+1)/2)*(12*K*N)) := by ring
    _ ≤ _ := by
      rw [LucasPair.price_eq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))

theorem first_bill (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hn : 1<n) (eq : n-1=T^2*v) (bits : v*T < 2^(j+1)) :
    23*n.size^2 ≤ j*LucasPair.price K (limbs n.size K) := by
  have := first hn eq bits
  exact rate (by have := (Marked.MontGuard.layout hk hb).2.1;omega) (by omega)

theorem last_bill (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hn : 1<n) (eq : n-1=T^2*v) (small : v<T) (bits : T < 2^(j+1)) :
    15*n.size^2 ≤ j*LucasPair.price K (limbs n.size K) := by
  have := last hn eq small bits
  exact rate (by have := (Marked.MontGuard.layout hk hb).2.1;omega) (by omega)

theorem strict (hb : 256 ≤ b) (hc : c ≤ b) (pay : 15*b^2 ≤ t) :
    CM.V b+c+WordScan.width b < Dispatch.fixed K b+t+1 := by
  have h₁ := (CM.V_lt_U (by omega : 65 ≤ b)).trans (CM.U_lt_mul_pred (by omega))
  have h₂ := WordScan.width_small hb
  have h₃ : b*(b-1) ≤ b^2 := by rw [sq];gcongr;omega
  have h₄ : b ≤ b^2 := Nat.le_self_pow (by decide : 2≠0) _
  omega

theorem obstruction {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S) {z : Bits} (live : reached K M n z)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hc : c ≤ n.size)
    (hn : 1<n) (eq : n-1=T^2*v) (small : v<T)
    (bits : v*T < 2^(j+1) ∨ T < 2^(j+1))
    (pay : j*LucasPair.price K (limbs n.size K) ≤ J.steps n z) :
    ¬ J.Remaining n c := by
  have hb := hm.trans live.1
  have lower : 15*n.size^2 ≤ J.steps n z := by
    apply le_trans _ pay
    rcases bits with l|r
    · exact (Nat.mul_le_mul_right _ (by decide : 15≤23)).trans (first_bill hk hb hn eq l)
    · exact last_bill hk hb hn eq small r
  exact fun h => (strict (K := K) (by omega) hc lower).not_ge (h z live)

end BitRace.ShortOrder.SquarePart.Cost
