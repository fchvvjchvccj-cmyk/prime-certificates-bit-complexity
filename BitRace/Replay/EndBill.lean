import BitRace.Replay.SameCost
import BitRace.Replay.CacheBill

/-! 计入分段和每段实际做完的平方。二次末验免去的立方不在回验指数中。 -/

namespace BitRace.ShortOrder.SquarePart.Cost

open EndSign Marked.MontGuard Replay
variable {n K H v k j c b : ℕ} {ls : List ℕ}

/-- 首指数减半之后仍留下至少约半个位长的平方数。 -/
theorem halves (h : Fits n 3 k v) (ho : Odd n)
    (a : left v (3^k) < 2^(j+1)) : n.size ≤ 2*(j+2) := by
  apply first h.pos h.eq (j:=j+1)
  rw [cofactor ho (Odd.pow (by decide : Odd (3:ℕ))) h.eq,pow_succ 2 (j+1)]
  exact Nat.mul_lt_mul_of_pos_right a (by decide)

/-- 回验按 T/3 单独计。只需已实际执行这一段，不要求首段采用相同表示。 -/
theorem thirds (h : Fits n 3 k v) (a : 3^k/3 < 2^(j+1)) : n.size ≤ 3*(j+3) := by
  apply last h.pos h.eq h.small (j:=j+2)
  rw [←Nat.div_mul_cancel (split h),show j+2+1=(j+1)+2 by omega,pow_add]
  omega

theorem segments (hk : 16384 ≤ K) (hb : 8*K ≤ b) (hh : 2*H ≤ limbs b K)
    (many : b ≤ 3*(ls.sum+3)) :
    15*b^2 ≤ 2*cache K H (limbs b K) ls := by
  let N := limbs b K
  have low := (Marked.MontGuard.layout hk hb).2.1
  calc
    _ ≤ 15*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N;omega) _)
    _ = 15*K*(K*N^2) := by ring
    _ ≤ 6*ls.sum*(K*N^2) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*ls.sum*K*N^2 := by ring
    _ ≤ _ := cash hh _ _

theorem separate (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hh : 2*H ≤ limbs n.size K)
    (h : Fits n 3 k v) (ho : Odd n)
    (bits : left v (3^k) < 2^(ls.sum+1) ∨ 3^k/3 < 2^(ls.sum+1))
    (hc : c ≤ n.size) :
    CM.V n.size+c < cache K H (limbs n.size K) ls := by
  have many : n.size ≤ 3*(ls.sum+3) := by
    rcases bits with a|a
    · have := halves h ho a;omega
    · exact thirds h a
  have paid := segments hk hb hh many
  have up := (CM.V_lt_U (by omega : 65≤n.size)).trans (CM.U_lt_mul_pred (by omega))
  have lo : n.size*(n.size-1) ≤ n.size^2 := by rw [sq];gcongr;omega
  have := Nat.le_self_pow (by decide : 2≠0) n.size
  omega

end BitRace.ShortOrder.SquarePart.Cost
