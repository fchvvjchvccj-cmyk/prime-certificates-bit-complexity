import BitRace.Replay.CarryLoss
import BitRace.Replay.CarryDecision
import BitRace.Replay.FixedRootCount
import BitRace.Replay.SixJob

/-! 一次短投影后最多 d 次平方。在每个素数上的失败集合恰为同一固定指数的根。
    不计算精确阶，不需要寻找二次非剩余，也不需要投影指数的分解。 -/

namespace BitRace.ShortOrder.Carry

open Replay.Composite Replay.Mirror ShortOrder.Prefix.Shift ShortOrder.Prefix.Reuse
open ShortOrder.Triples Dispatch

variable {n p k r m a w d u : ℕ}

def trial (n a w d : ℕ) := (rise ((a : ZMod n)^w) (d+1)).isSome

theorem match_iff (hp : p.Prime) (lo : 0 < a) (lt : a < p) (ht : 2 < p)
    (eq : p-1=w*2^(d+1)) :
    trial p a w d = true ↔ (a : ZMod p)^w ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (a : ZMod p) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt lo lt
    ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [trial,Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,h⟩ e
    have ne := (rise_found h).2
    rw [e,one_pow] at ne
    exact neg_ne ht ne.symm
  · intro ne
    exact rise_complete hp ne (by rw [← pow_mul,← eq,ZMod.pow_card_sub_one_eq_one nz])

theorem accept (hn : 2 < n) (eq : n = 2^(r+1+d)*u+1) (no : ¬ Visible n (2^(r+1)))
    (hit : trial n a (u*2^r) d = true) : n.Prime := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp hit
  have root : ((a : ZMod n)^(u*2^t))^(2^r) = -1 := by
    rw [← pow_mul, show u*2^t*2^r=u*2^r*2^t by ring,pow_mul]
    exact (rise_found h).2
  have param : n = 2^(r+1)*(2^d*u)+1 := by rw [eq,pow_add _ (r+1),mul_assoc]
  by_contra bad
  exact no (visible_power Nat.prime_two param (witness hn root) bad)

theorem thin (min : 3*d+2 ≤ m) (edge : 2*m ≤ k+3*d)
    (upper : 2*k+7*d+2 ≤ 5*m) (exc : k ≠ 2*m+2)
    (eq : n = sparse m k) (hit : trial n a ((2^k+1)*2^(m-d-1)) d = true) : n.Prime := by
  have hn := size (by omega) eq
  apply accept hn (r := m-d-1) _ _ hit
  · rw [show m-d-1+1+d=m by omega];exact eq
  · rw [eq,show m-d-1+1=m-d by omega]
    exact reduced min edge upper exc

theorem exponent (eq : n = 2^(r+1+d)*u+1) :
    n-1 = u*2^r*2^(d+1) := by
  rw [eq,Nat.add_sub_cancel,show r+1+d = r+(d+1) by omega,pow_add]
  ring

theorem failed (hp : p.Prime) (lo : 0 < a) (lt : a < p) (ht : 2 < p)
    (eq : p-1=w*2^(d+1)) (no : trial p a w d ≠ true) : (a : ZMod p)^w = 1 :=
  of_not_not (fun ne => no ((match_iff hp lo lt ht eq).mpr ne))

/-- 容忍的拟合误差为 d 层。每个达到门槛的输入只使用原字，不再抽样。 -/
def slack (b : ℕ) := loss b - 1

theorem number (b : ℕ) : slack b + 1 = loss b := by unfold slack loss;omega

end BitRace.ShortOrder.Carry
