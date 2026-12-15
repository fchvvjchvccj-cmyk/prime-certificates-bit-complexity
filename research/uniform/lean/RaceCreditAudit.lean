import RaceCreditExamples
import RaceCreditBridge

/-! 固定样例和大位长下的费用换算。程序时钟从已认证记录所在的入口起算。 -/
namespace BitRace.OrbitEnd.Credit

theorem numeric :
    price 19 16384 12=638597624 ∧ budget 131072=10995116277 ∧
    48*131072^2=824633720832 ∧ 12*131072^3/16384=1649267441664 ∧
    min (131072/75) (4*16384/75)=873 ∧ 131072-873=130199 := by decide +kernel

theorem regression :
    stats 1033 1 (bundle 2 2 [(47,12)])=(11,8,28,21,50) ∧
    stats 39367 1 (bundle 3 2 [(7,17267),(37,2021)])=(16,12,40,30,71) ∧
    stats 6997 9 (select 6997 9 higher)=(124,79,253,87,341) ∧
    stats 49 1 (select 49 1 [2,3])=(5,3,11,11,23) := by decide +kernel

#guard (List.range 1024).all fun n =>
  let L := select n 3 [2,3,5,7,11,13,17,19,23]
  value (tape L) == total L &&
    time 3 L n.bits ≤ 5*total L + 4*n.size + 3
#guard (List.range 256).all fun a =>
  (List.range 16).all fun x =>
    !verify a 2 1 x [(3,3)] || decide a.Prime

end BitRace.OrbitEnd.Credit

#print axioms BitRace.OrbitEnd.Credit.side
#print axioms BitRace.OrbitEnd.Credit.lifted
#print axioms BitRace.OrbitEnd.Credit.witness
#print axioms BitRace.OrbitEnd.Credit.Packet.divides
#print axioms BitRace.OrbitEnd.Credit.Packet.separate
#print axioms BitRace.OrbitEnd.Credit.Packet.lower
#print axioms BitRace.OrbitEnd.Credit.Packet.old
#print axioms BitRace.OrbitEnd.Credit.Packet.topTwo
#print axioms BitRace.OrbitEnd.Credit.independent
#print axioms BitRace.OrbitEnd.Credit.product
#print axioms BitRace.OrbitEnd.Credit.enough
#print axioms BitRace.OrbitEnd.Credit.batch
#print axioms BitRace.OrbitEnd.Credit.prefixSafe
#print axioms BitRace.OrbitEnd.Credit.heavy
#print axioms BitRace.OrbitEnd.Credit.fits
#print axioms BitRace.OrbitEnd.Credit.selected
#print axioms BitRace.OrbitEnd.Credit.safe
#print axioms BitRace.OrbitEnd.Credit.one
#print axioms BitRace.OrbitEnd.Credit.append
#print axioms BitRace.OrbitEnd.Credit.repeated
#print axioms BitRace.OrbitEnd.Credit.count
#print axioms BitRace.OrbitEnd.Credit.duration
#print axioms BitRace.OrbitEnd.Credit.takeB
#print axioms BitRace.OrbitEnd.Credit.takeA
#print axioms BitRace.OrbitEnd.Credit.table
#print axioms BitRace.OrbitEnd.Credit.fixed
#print axioms BitRace.OrbitEnd.Credit.stop
#print axioms BitRace.OrbitEnd.Credit.readB
#print axioms BitRace.OrbitEnd.Credit.readA
#print axioms BitRace.OrbitEnd.Credit.fuel
#print axioms BitRace.OrbitEnd.Credit.wire
#print axioms BitRace.OrbitEnd.Credit.capacity
#print axioms BitRace.OrbitEnd.Credit.length
#print axioms BitRace.OrbitEnd.Credit.body
#print axioms BitRace.OrbitEnd.Credit.header
#print axioms BitRace.OrbitEnd.Credit.push
#print axioms BitRace.OrbitEnd.Credit.load
#print axioms BitRace.OrbitEnd.Credit.execute
#print axioms BitRace.OrbitEnd.Credit.bounded
#print axioms BitRace.OrbitEnd.Credit.terminal
#print axioms BitRace.OrbitEnd.Credit.early
#print axioms BitRace.OrbitEnd.Credit.squareBound
#print axioms BitRace.OrbitEnd.Credit.perSlot
#print axioms BitRace.OrbitEnd.Credit.oneBill
#print axioms BitRace.OrbitEnd.Credit.Call.fits
#print axioms BitRace.OrbitEnd.Credit.Call.floor
#print axioms BitRace.OrbitEnd.Credit.Call.blocks
#print axioms BitRace.OrbitEnd.Credit.Schedule.linear
#print axioms BitRace.OrbitEnd.Credit.Schedule.quadratic
#print axioms BitRace.OrbitEnd.Credit.Schedule.capShare
#print axioms BitRace.OrbitEnd.Credit.Schedule.capCount
#print axioms BitRace.OrbitEnd.Credit.Schedule.mix
#print axioms BitRace.OrbitEnd.Credit.Schedule.fullCost
#print axioms BitRace.OrbitEnd.Credit.Schedule.fixedCost
#print axioms BitRace.OrbitEnd.Credit.exceeds
#print axioms BitRace.OrbitEnd.Credit.compiled
#print axioms BitRace.OrbitEnd.Credit.sign
#print axioms BitRace.OrbitEnd.Credit.constrain
#print axioms BitRace.OrbitEnd.Credit.root
#print axioms BitRace.OrbitEnd.Credit.liftOne
#print axioms BitRace.OrbitEnd.Credit.mixed
#print axioms BitRace.OrbitEnd.Credit.checked
#print axioms BitRace.OrbitEnd.Credit.sound
#print axioms BitRace.OrbitEnd.Credit.smallPrice
#print axioms BitRace.OrbitEnd.Credit.totalPrice
#print axioms BitRace.OrbitEnd.Credit.first
#print axioms BitRace.OrbitEnd.Credit.firstPrime
#print axioms BitRace.OrbitEnd.Credit.second
#print axioms BitRace.OrbitEnd.Credit.secondPrime
#print axioms BitRace.OrbitEnd.Credit.ninth
#print axioms BitRace.OrbitEnd.Credit.strictGain
#print axioms BitRace.OrbitEnd.Credit.charged
#print axioms BitRace.OrbitEnd.Credit.wired
#print axioms BitRace.OrbitEnd.Credit.hybrid
#print axioms BitRace.OrbitEnd.Credit.trimmed
#print axioms BitRace.OrbitEnd.Credit.numeric
#print axioms BitRace.OrbitEnd.Credit.regression
