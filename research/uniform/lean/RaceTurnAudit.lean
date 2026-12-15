import RaceTurnLag
import RaceStepAudit

/-! 核对回退、独立阶证书、定长传输和分块开销。样例的平方数只计二进制幂链。 -/
namespace BitRace.PlusTrace.Turn.Audit
open Step.Audit (bigP alt)

theorem sample (D : ℕ) :
    ∃ y : Bits, Order.generate D bigP (Order.pack 130 1)=some y ∧
      Order.accept D bigP y=true ∧ y.length=1053 := by
  have hz : (Order.pack 130 1).length=Step.width bigP := by rw [Order.size,Step.Audit.direct.2.2]
  have he : (Order.issue D bigP (Order.pack 130 1)).isSome=true := by
    rw [Order.exactHit hz,Order.unpack (by decide : 1<2^130)]
    exact Step.Audit.direct.2.1
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp he
  have hv := Order.passes hy
  refine ⟨y,by rw [Order.generate_eq,hy],hv,?_⟩
  rw [Order.accept,Order.select,Step.Audit.direct.1] at hv
  exact (Order.accepted hv).2.1.trans (by decide +kernel : bigP.size=1053)

theorem constants :
    windows 131072=32766 ∧ reserve 131072=118 ∧
    12*32766^2=12883329072 ∧ 131064*131063=17177641032 ∧
    12883329072+1-(11454294698+allowance 131072 65532)=1412520279 ∧
    17177641032+1-(11454294698+allowance 131072 131064)=5690842431 := by
  decide +kernel

def stats (D : ℕ) :=
  letI : NeZero bigP := ⟨by decide +kernel⟩
  let x := Strip.binary (2:ZMod bigP) alt.E
  let k := (Order.scan 1031 D 69 x).getD 70
  let sq := fun i => (1031^i : ℕ).size-1
  let gen := (2026:ℕ).size-1 + sq 35 + k/D*sq D + sq (69-k) + sq (if 35≤k then k-35 else k)
  let y := (Order.generate D bigP (Order.pack 130 1)).getD []
  (D,k,gen,sq 35+sq D,y.length,Order.accept D bigP y)

#eval [1,5,35,69].map stats
#guard [1,5,35,69].map stats ==
  [(1,68,1380,360,1053,true),(5,65,1350,400,1053,true),
   (35,35,1050,700,1053,true),(69,0,1050,1040,1053,true)]
#guard Cover.rows 8 153
#guard [1,5,35,69].all fun D =>
  let z := Order.pack 130 1
  let y := (Order.generate D bigP z).getD []
  Order.accept D bigP y && !Order.accept D bigP (true::y) && !Order.accept D bigP y.tail &&
    !Order.accept D bigP (Order.pack 1053 0) && !Order.accept D bigP (Order.pack 1053 bigP)
#guard (19^19%153)^4%153 == 118 && 118^2%153 == 1 && !Order.check 153 2 2 1 (19^19%153)
#guard (List.range 256).all fun n =>
  let z := Order.pack (Step.width n) 0
  (Order.generate 1 n z).isSome == decide n.Prime

#print axioms BitRace.PlusTrace.Turn.countBoth
#print axioms BitRace.PlusTrace.Turn.changeVar
#print axioms BitRace.PlusTrace.Turn.rotated
#print axioms BitRace.PlusTrace.Turn.direct
#print axioms BitRace.PlusTrace.Turn.tail
#print axioms BitRace.PlusTrace.Turn.pair
#print axioms BitRace.PlusTrace.Turn.density
#print axioms BitRace.PlusTrace.Turn.most
#print axioms BitRace.PlusTrace.Turn.price
#print axioms BitRace.PlusTrace.Turn.bill
#print axioms BitRace.PlusTrace.Turn.link
#print axioms BitRace.PlusTrace.Turn.align
#print axioms BitRace.PlusTrace.Turn.distance
#print axioms BitRace.PlusTrace.Turn.Trace.segment
#print axioms BitRace.PlusTrace.Turn.Trace.ledger
#print axioms BitRace.PlusTrace.Turn.Trace.combine
#print axioms BitRace.PlusTrace.Turn.Trace.cost
#print axioms BitRace.PlusTrace.Turn.twin_total
#print axioms BitRace.PlusTrace.Turn.single_total
#print axioms BitRace.PlusTrace.Turn.strict
#print axioms BitRace.PlusTrace.Turn.lower
#print axioms BitRace.PlusTrace.Turn.forced
#print axioms BitRace.PlusTrace.Turn.family
#print axioms BitRace.PlusTrace.Turn.compiled
#print axioms BitRace.PlusTrace.Turn.fallback_total
#print axioms BitRace.PlusTrace.Turn.pair_exposed
#print axioms BitRace.PlusTrace.Turn.single_exposed
#print axioms BitRace.PlusTrace.Turn.Order.sound
#print axioms BitRace.PlusTrace.Turn.Order.accepted
#print axioms BitRace.PlusTrace.Turn.Order.scan_hit
#print axioms BitRace.PlusTrace.Turn.Order.located
#print axioms BitRace.PlusTrace.Turn.Order.recover_eq
#print axioms BitRace.PlusTrace.Turn.Order.same
#print axioms BitRace.PlusTrace.Turn.Order.verified
#print axioms BitRace.PlusTrace.Turn.Order.exactHit
#print axioms BitRace.PlusTrace.Turn.Order.passes
#print axioms BitRace.PlusTrace.Turn.Order.safe
#print axioms BitRace.PlusTrace.Turn.Order.complete
#print axioms BitRace.PlusTrace.Turn.Order.loss
#print axioms BitRace.PlusTrace.Turn.Order.lag_eq
#print axioms BitRace.PlusTrace.Turn.Order.rolling_eq
#print axioms BitRace.PlusTrace.Turn.Order.generate_eq
#print axioms BitRace.PlusTrace.Turn.Emit.fuel
#print axioms BitRace.PlusTrace.Turn.Emit.wired
#print axioms BitRace.PlusTrace.Turn.Emit.output
#print axioms BitRace.PlusTrace.Turn.Receive.full
#print axioms BitRace.PlusTrace.Turn.Receive.mismatch
#print axioms BitRace.PlusTrace.Turn.Receive.wired
#print axioms BitRace.PlusTrace.Turn.Receive.reject
#print axioms BitRace.PlusTrace.Turn.Audit.sample
#print axioms BitRace.PlusTrace.Turn.Audit.constants

end BitRace.PlusTrace.Turn.Audit
