import RacePlusFast
import RaceCoverBarrier
import RaceCoverRate
open BitRace.EF.Criterion.QuotientCover
#print axioms prime_iff
#print axioms fromOrder
#print axioms guards
#print axioms rate
#print axioms reduce
#print axioms first_band
#print axioms mont_limit
#print axioms missed_deadline
#eval [0,1,2,3,4,5,9,15,17,25,31,49,97,121,341,561].map fun n =>
  (n,choose 1024 n [])
#guard (List.range 601).all fun n => choose 1024 n [] == decide n.Prime
#guard (List.range 101).all fun t => (band t).length == t - t / 2

namespace PlusAudit
open BitRace.PlusTrace
#print axioms forces
#print axioms criterion
#print axioms parameters
#print axioms BitRace.PlusTrace.sound
#print axioms winners
#print axioms rounding
#print axioms late
#print axioms charged
#print axioms cubic_clock
#print axioms late_clock

/-- 对有限样例核对成功数，精确计数限于这些样例。 -/
def checkCounts : Bool :=
  (List.range 4).all fun s =>
    (List.range 20).all fun t =>
      let u := 2*t+1
      let F := 2^(s+2)
      let n := F*u-1
      let good := ((List.range n).filter (fun a => BitRace.PlusTrace.test n a s u)).length
      good == (if n.Prime ∧ u < F^2 then 2^s*u else 0)

#guard checkCounts
#guard ((List.range 151).filter (fun a => BitRace.PlusTrace.test 151 a 1 19)).length == 38
end PlusAudit
