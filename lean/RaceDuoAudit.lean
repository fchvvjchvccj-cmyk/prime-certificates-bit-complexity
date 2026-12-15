import RaceDuoDelayed

/-! 第八轮的公理、正例、晚拒反例和小范围回归检查。 -/
namespace BitRace.PlusTrace.Duo.Audit

#print axioms BitRace.PlusTrace.Duo.eligible
#print axioms BitRace.PlusTrace.Duo.density
#print axioms BitRace.PlusTrace.Duo.incompatible
#print axioms BitRace.PlusTrace.Duo.fits
#print axioms BitRace.PlusTrace.Duo.passes
#print axioms BitRace.PlusTrace.Duo.check_iff
#print axioms BitRace.PlusTrace.Duo.sound
#print axioms BitRace.PlusTrace.Duo.split_count
#print axioms BitRace.PlusTrace.Duo.count
#print axioms BitRace.PlusTrace.Duo.late_bound
#print axioms BitRace.PlusTrace.Duo.success
#print axioms BitRace.PlusTrace.Duo.gate
#print axioms BitRace.PlusTrace.Duo.attempt_eq
#print axioms BitRace.PlusTrace.Duo.safe
#print axioms BitRace.PlusTrace.Duo.complete
#print axioms BitRace.PlusTrace.Duo.fullRate
#print axioms BitRace.PlusTrace.Duo.lateRate
#print axioms BitRace.PlusTrace.Duo.Uniform.accepts
#print axioms BitRace.PlusTrace.Duo.Uniform.profit
#print axioms BitRace.PlusTrace.Duo.frozen
#print axioms BitRace.PlusTrace.Duo.Uniform.mass_bound
#print axioms BitRace.PlusTrace.Duo.Uniform.reachable
#print axioms BitRace.PlusTrace.Duo.beyond
#print axioms BitRace.PlusTrace.Duo.failure
#print axioms BitRace.PlusTrace.Duo.table
#print axioms BitRace.PlusTrace.Duo.unbounded
#print axioms BitRace.PlusTrace.Duo.delayedLeaf

def samples : List ℕ := [34359738473,34359738451,34359738421,34359738599]
def report (p : ℕ) :=
  (p,p%72,side (height p.size),((List.range 12).filter fun a => openWord p a),
    (List.range 12).filter fun a => choose p a)
#eval samples.map report
#eval report 64424509445
#eval [11,13,17,19,23,37,101,257,521,1031].map fun p =>
  (p,((List.range p).filter fun a => openWord p a).length,
    ((List.range p).filter fun a => attempt p a).length)

#guard Cross.width 2 (34359738452/4) 3 == 10923
#guard choose 34359738451 4
#guard samples.all fun p => (List.range 12).any fun a => choose p a

/-- 雅可比预筛、总幂、总迹同时通过的合数，不能省去后端。 -/
def bad : ℕ := (4^19-1)/3
local instance : NeZero bad := ⟨by decide⟩
#guard bad == 91625968981 && bad.size == 37 && bad % 174763 == 0
#guard openWord bad 2
#guard EuclidStrip.binary (2:ZMod bad) (bad-1) == 1
#guard (pair (2:ZMod bad) (bad+1)).1 == 2
#guard !(choose bad 2)
#guard (List.range 256).all fun n =>
  (List.range 12).all fun a => !(attempt n a) || decide n.Prime
#guard (List.range 4096).all fun n => choose n 0 == decide n.Prime

end BitRace.PlusTrace.Duo.Audit
