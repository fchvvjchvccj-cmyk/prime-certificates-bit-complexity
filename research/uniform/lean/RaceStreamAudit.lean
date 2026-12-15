import RaceStreamBridge

/-! 数值审计。区分局部约束、终检布尔值和独立的素性结论。 -/
namespace BitRace.OrbitEnd

theorem exampleGate :
    width 2659 {2,3,5,7}=1260 ∧
    check 11 2 2659 1260=true ∧ pass 11 2 2659 1260=true ∧
    pass 11 1 2659 1260=false ∧ pass 11 2 49 36=false ∧
    pass 11 2 49 100=false ∧ pass 11 2 49 57=true := by decide +kernel

theorem examplePrime (ok : ∀ h ∈ ({2,3,5,7} : Finset ℕ), Local 2659 h) :
    Nat.Prime 2659 :=
  safe (m:=11) (r:=2) (by decide) ok (by rw [exampleGate.1];exact exampleGate.2.2.1)

#guard (List.range 2048).all fun n =>
  let S : Finset ℕ := {2,3,5,7}
  let w := width n S
  !(2≤n && (List.range (n+1)).all fun p =>
    !(decide p.Prime && decide (p ∣ n)) ||
      [2,3,5,7].all fun h => n^2%h==1 && (p%h==1 || p%h==n%h)) ||
    !pass 11 2 n w || decide n.Prime

end BitRace.OrbitEnd

namespace BitRace.PlusTrace.Turn.Stream
theorem numeric :
    due 131072 (quota 131072 64)=326382649344 ∧
    due 131072 (quota 131072 1024)=20995375104 ∧
    (3^8:ℕ).size=13 ∧ 2*131072+2=262146 := by decide +kernel

#guard (List.range 32).all fun n =>
  (List.range 8).all fun a =>
    [0,1,7,8,9,63,64,1031].all fun e => pow3 (a:ZMod n) e == (a:ZMod n)^e
#guard !inspect 153 2 2 1 (19^19%153)
#guard (List.range 256).all fun n =>
  let z := Order.pack (Step.width n) 0
  let y := (History.produce 1 n z).getD []
  verify 1 n y == History.verifyLog 1 n y &&
    verify 1 n (false::y) == History.verifyLog 1 n (false::y)

end BitRace.PlusTrace.Turn.Stream

#print axioms BitRace.PlusTrace.Turn.Stream.difference
#print axioms BitRace.PlusTrace.Turn.Stream.Chart.cover
#print axioms BitRace.PlusTrace.Turn.Stream.Chart.bound
#print axioms BitRace.PlusTrace.Turn.Stream.short
#print axioms BitRace.PlusTrace.Turn.Stream.density
#print axioms BitRace.PlusTrace.Turn.Stream.majority
#print axioms BitRace.PlusTrace.Turn.Stream.join
#print axioms BitRace.PlusTrace.Turn.Stream.Decoder.represented
#print axioms BitRace.PlusTrace.Turn.Stream.Decoder.exposed
#print axioms BitRace.PlusTrace.Turn.Stream.charge
#print axioms BitRace.PlusTrace.Turn.Stream.Sweeps.bill
#print axioms BitRace.PlusTrace.Turn.Stream.hard
#print axioms BitRace.PlusTrace.Turn.Stream.paths
#print axioms BitRace.PlusTrace.Turn.Stream.fits
#print axioms BitRace.PlusTrace.Turn.Stream.cubic
#print axioms BitRace.PlusTrace.Turn.Stream.threshold
#print axioms BitRace.PlusTrace.Turn.Stream.compiled
#print axioms BitRace.PlusTrace.Turn.Stream.coefficients
#print axioms BitRace.PlusTrace.Turn.Stream.bounded
#print axioms BitRace.PlusTrace.Turn.Stream.step
#print axioms BitRace.PlusTrace.Turn.Stream.valid
#print axioms BitRace.PlusTrace.Turn.Stream.small
#print axioms BitRace.PlusTrace.Turn.Stream.fused
#print axioms BitRace.PlusTrace.Turn.Stream.window
#print axioms BitRace.PlusTrace.Turn.Stream.correct
#print axioms BitRace.PlusTrace.Turn.Stream.replaceFast
#print axioms BitRace.PlusTrace.Turn.Stream.repeated_eq
#print axioms BitRace.PlusTrace.Turn.Stream.equivalent
#print axioms BitRace.PlusTrace.Turn.Stream.agrees
#print axioms BitRace.PlusTrace.Turn.Stream.sound
#print axioms BitRace.PlusTrace.Turn.Stream.complete
#print axioms BitRace.PlusTrace.Turn.Stream.numeric
#print axioms BitRace.OrbitEnd.eitherSide
#print axioms BitRace.OrbitEnd.localDivides
#print axioms BitRace.OrbitEnd.merged
#print axioms BitRace.OrbitEnd.obstruction
#print axioms BitRace.OrbitEnd.existsPair
#print axioms BitRace.OrbitEnd.terminal
#print axioms BitRace.OrbitEnd.direct
#print axioms BitRace.OrbitEnd.combine
#print axioms BitRace.OrbitEnd.sound
#print axioms BitRace.OrbitEnd.live
#print axioms BitRace.OrbitEnd.primeLocal
#print axioms BitRace.OrbitEnd.supply
#print axioms BitRace.OrbitEnd.exactness
#print axioms BitRace.OrbitEnd.answer
#print axioms BitRace.OrbitEnd.squareLocal
#print axioms BitRace.OrbitEnd.fixed
#print axioms BitRace.OrbitEnd.safe
#print axioms BitRace.OrbitEnd.shift
#print axioms BitRace.OrbitEnd.beginAt
#print axioms BitRace.OrbitEnd.table
#print axioms BitRace.OrbitEnd.pair
#print axioms BitRace.OrbitEnd.fuel
#print axioms BitRace.OrbitEnd.terminalTime
#print axioms BitRace.OrbitEnd.fixedCap
#print axioms BitRace.OrbitEnd.wired
#print axioms BitRace.OrbitEnd.answerAt
#print axioms BitRace.OrbitEnd.exampleGate
#print axioms BitRace.OrbitEnd.examplePrime
