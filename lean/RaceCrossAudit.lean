import RaceCrossBarrier

/-! 核对判定、读入、两条强根分支及弱根误用反例。 -/
namespace BitRace.PlusTrace.Cross.Audit
open Band
#print axioms Cross.atIndex
#print axioms Cross.criterion
#print axioms Cross.ceil
#print axioms Cross.four
#print axioms Cross.root_prime
#print axioms Cross.force
#print axioms Cross.joint_iff
#print axioms Cross.choose_iff
#print axioms Cross.Free.caught
#print axioms Cross.Free.basic_iff
#print axioms Cross.applyRoot_iff
#print axioms Cross.dispatch_iff
#print axioms Cross.all
#print axioms Cross.Read.tags
#print axioms Cross.Read.exactTag
#print axioms Cross.Read.run
#print axioms Cross.Read.Core.accept
#print axioms Cross.Read.Core.full
#print axioms Cross.Read.Core.mass
#print axioms Cross.Read.Core.verify
#print axioms Cross.Read.Core.generate
#print axioms Cross.Read.Core.frozen
#print axioms Cross.actual
#print axioms Cross.barrier
#print axioms Cross.lateComposite

#guard [0,1,2,8].all fun B => (List.range 4096).all fun n =>
  Cross.test B n == decide n.Prime &&
    (n.bits.foldl Read.advance (Read.init B)).1 == Read.cut B n

/-- 只用于检查强根分支的样例。 -/
def details (n : ℕ) :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let k := (n+1)/4
    let s := Route.ones (k-1).bits
    let u := k / 2^s
    let j := Lift.depth 8 (n-1)
    let z := Cross.root n
    let G := if j≥2 ∧ z^2+z+1=0 then 3^j else 1
    let H := span (s+2) u
    let A := Cross.width (s+2) u G
    let C := Cross.front G ((n-1)/(2*G))
    (n,s+2,j,G,H,A,C)
  else (n,n,n,n,n,n,n)

/-- 故意放宽到弱根，观察错误接受。 -/
def bad (n : ℕ) : Bool :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let k := (n+1)/4
    let s := Route.ones (k-1).bits
    let u := k/2^s
    let j := Lift.depth 8 (n-1)
    Cross.root n == 1 && Cross.choose n s u (3^j)
  else false

#guard 15976747 = 4273*3739
#guard bad 15976747 && !(Cross.test 8 15976747)
#guard details 4483 = (4483,2,3,27,16,1,1)
#guard details 8839 = (8839,3,2,9,8,1,2)
#guard [4483,8839,101203].all fun n => Cross.test 8 n
#guard Lift.depth 8 (101203-1)=1 ∧ span 2 (101204/4)=64 ∧ width 2 (101204/4) 3=22

end BitRace.PlusTrace.Cross.Audit
