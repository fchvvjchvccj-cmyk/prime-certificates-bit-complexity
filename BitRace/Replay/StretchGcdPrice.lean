import BitRace.Replay.StretchBraid

/-! Even if the previous short computation is not shared and the
partial-hit branch is implemented by a third call, its entire
8J matrix-and-observer sweep allowance fits. This is a cost calculation only. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Exchange Fork Nineteen

def debit (K J : ℕ) :=
  Fork.bill K J small large + Seek.cost K J small + (8*J+2)*Mont.cycle K J

theorem bound_debit (K J : ℕ) :
    debit K J ≤ 2*nineteen K J := by
  have s := (Seek.bound K J small).trans (Atlas.raw_price K J small)
  have l := (Seek.bound K J large).trans (Atlas.raw_price K J large)
  rw [show small.length=4 from rfl] at s
  rw [show large.length=7 from rfl] at l
  have top : debit K J ≤ 111+(59*J+129)*Mont.cycle K J := by
    unfold debit Fork.bill
    linarith only [s,l]
  refine top.trans ?_
  rw [nineteen_eq,Mont.cycle]
  exact (Nat.le_add_right _ ((676*K+236)*J^2+(3744*K+1168)*J+(4216*K+1037))).trans_eq
    (by ring)

theorem residual_time {K J n : ℕ} (hk : 16384≤K) (hb : 8*K≤n.size)
    (width : J=(n.size+K+1)/K) :
    Belt.time K J n (debit K J+3*nineteen K J+n.size^2/400) ≤ 16*n.size^2/25 := by
  have room := Belt.reserve hk hb width
  have cost := bound_debit K J
  apply (Belt.exact_cap hk hb width _).mpr
  intro _
  unfold Belt.residual Mux.space
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend
