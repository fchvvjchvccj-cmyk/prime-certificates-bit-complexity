import RaceStrideWindow
import RaceStrideBridge
import RaceStepAudit

/-! 有限回归使用第十二轮已核验的素数。算术操作数和冻结机器片段步数分栏。 -/
namespace BitRace.PlusTrace.Turn.AuditStride
open Step.Audit (bigP alt)
open Stride History

theorem numeric :
    cycles 131072=10922 ∧ 288*cycles 131072^2-2*cycles 131072*debit 131072=17133035584 ∧
    6*3*21844^2-tax 131072 (2*21844)=8567216736 ∧
    6*4*16383^2-tax 131072 (2*16383)=6425150408 ∧
    6*6*10922^2-tax 131072 (2*10922)=4283084080 := by decide +kernel

theorem sample (D : ℕ) :
    ∃ y : Bits, produce D bigP (Order.pack 130 1)=some y ∧
      verifyLog D bigP y=true ∧ y.length=1053 := by
  have hz : (Order.pack 130 1).length=Step.width bigP := by rw [Order.size,Step.Audit.direct.2.2]
  have he : (Order.issue D bigP (Order.pack 130 1)).isSome=true := by
    rw [Order.exactHit hz,Order.unpack (by decide : 1<2^130)]
    exact Step.Audit.direct.2.1
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp he
  have hv := Order.passes hy
  refine ⟨y,by rw [produce_eq,hy],by rw [verify_eq];exact hv,?_⟩
  rw [Order.accept,Order.select,Step.Audit.direct.1] at hv
  exact (Order.accepted hv).2.1.trans (by decide +kernel : bigP.size=1053)

def report (d : ℕ) :=
  let l := 35/d
  let len := ((history bigP alt d l 2).getD []).length
  let x := (produce d bigP (Order.pack 130 1)).getD []
  (d,len,operations 2026 1031 104,operations 1 1031 (35+d),
    len*(3*1053+2),fetchTime 1053 l,verifyLog d bigP x)

#eval [1,5,7,35].map report
#guard [1,5,7,35].map report ==
  [(1,104,(1050,319),(360,108),328744,76942,true),
   (5,21,(1050,319),(400,120),66381,17918,true),
   (7,15,(1050,319),(420,126),47415,13702,true),
   (35,3,(1050,319),(700,210),9483,5270,true)]
#guard extraMul alt.E+extraMul alt.Q == 536
#guard [0,1,5,7,8,35,69].all fun d =>
  let z := Order.pack 130 1
  let y := (produce d bigP z).getD []
  produce d bigP z == Order.issue d bigP z && verifyLog d bigP y &&
    !verifyLog d bigP (false::y) && !verifyLog d bigP y.tail &&
    !verifyLog d bigP (Order.pack 1053 0) && !verifyLog d bigP (Order.pack 1053 bigP)
#guard (List.range 256).all fun n =>
  let z := Order.pack (Step.width n) 0
  (produce 1 n z).isSome == decide n.Prime
#guard !inspect 153 2 2 1 (19^19%153)
#guard [1,2,3,4,6].all fun w => finish 101 w (3:ZMod 101) == 1

#print axioms BitRace.PlusTrace.Turn.Stride.tail
#print axioms BitRace.PlusTrace.Turn.Stride.sparse
#print axioms BitRace.PlusTrace.Turn.Stride.cap
#print axioms BitRace.PlusTrace.Turn.Stride.segment
#print axioms BitRace.PlusTrace.Turn.Stride.ledger
#print axioms BitRace.PlusTrace.Turn.Stride.cost
#print axioms BitRace.PlusTrace.Turn.Stride.exactTotal
#print axioms BitRace.PlusTrace.Turn.Stride.regularTotal
#print axioms BitRace.PlusTrace.Turn.Stride.extraTotal
#print axioms BitRace.PlusTrace.Turn.Stride.manyHard
#print axioms BitRace.PlusTrace.Turn.Stride.margin
#print axioms BitRace.PlusTrace.Turn.Stride.compiled
#print axioms BitRace.PlusTrace.Turn.Stride.slope
#print axioms BitRace.PlusTrace.Turn.Stride.peak
#print axioms BitRace.PlusTrace.Turn.Stride.atLeast
#print axioms BitRace.PlusTrace.Turn.Stride.perPair
#print axioms BitRace.PlusTrace.Turn.Stride.expandCost
#print axioms BitRace.PlusTrace.Turn.Stride.rawFloor
#print axioms BitRace.PlusTrace.Turn.Stride.rawCompiled
#print axioms BitRace.PlusTrace.Turn.Stride.transition
#print axioms BitRace.PlusTrace.Turn.Stride.endpoints
#print axioms BitRace.PlusTrace.Turn.Stride.fullPower
#print axioms BitRace.PlusTrace.Turn.History.seeded
#print axioms BitRace.PlusTrace.Turn.History.shift
#print axioms BitRace.PlusTrace.Turn.History.extract
#print axioms BitRace.PlusTrace.Turn.History.depth
#print axioms BitRace.PlusTrace.Turn.History.draw_eq
#print axioms BitRace.PlusTrace.Turn.History.count
#print axioms BitRace.PlusTrace.Turn.History.sameWord
#print axioms BitRace.PlusTrace.Turn.History.passes
#print axioms BitRace.PlusTrace.Turn.History.frame_size
#print axioms BitRace.PlusTrace.Turn.History.skip
#print axioms BitRace.PlusTrace.Turn.History.emit
#print axioms BitRace.PlusTrace.Turn.History.fetch
#print axioms BitRace.PlusTrace.Turn.History.insert
#print axioms BitRace.PlusTrace.Turn.History.wired
#print axioms BitRace.PlusTrace.Turn.History.ticket
#print axioms BitRace.PlusTrace.Turn.History.fast_eq
#print axioms BitRace.PlusTrace.Turn.History.power_eq
#print axioms BitRace.PlusTrace.Turn.History.start_eq
#print axioms BitRace.PlusTrace.Turn.History.walk_eq
#print axioms BitRace.PlusTrace.Turn.History.history_eq
#print axioms BitRace.PlusTrace.Turn.History.inspect_eq
#print axioms BitRace.PlusTrace.Turn.History.produce_eq
#print axioms BitRace.PlusTrace.Turn.History.verify_eq
#print axioms BitRace.PlusTrace.Turn.History.sound
#print axioms BitRace.PlusTrace.Turn.History.complete
#print axioms BitRace.PlusTrace.Turn.History.rate
#print axioms BitRace.PlusTrace.Turn.History.emitted
#print axioms BitRace.PlusTrace.Turn.AuditStride.numeric
#print axioms BitRace.PlusTrace.Turn.AuditStride.sample

end BitRace.PlusTrace.Turn.AuditStride
