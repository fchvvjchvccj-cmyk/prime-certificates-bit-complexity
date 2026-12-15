import RaceLiftBarrier

/-! 对照有限输入，核查弱根误用的两个反例与强根的窗口变化。 -/
namespace BitRace.PlusTrace.Lift.Audit
open Band Prefix
#print axioms six
#print axioms weakOrUp
#print axioms weakOrDown
#print axioms forceUp
#print axioms forceDown
#print axioms plusSound
#print axioms minusSound
#print axioms Lift.plus_iff
#print axioms Lift.minus_iff
#print axioms route_iff
#print axioms Lift.all
#print axioms saving
#print axioms barrier
#print axioms Read.head
#print axioms Read.run
#print axioms Read.Core.accept
#print axioms Read.Core.full
#print axioms Read.Core.mass
#print axioms Read.Core.verify
#print axioms Read.Core.generate
#print axioms Read.Core.frozen

#guard [0,1,4,8].all fun B => (List.range 4096).all fun n =>
  decideLift B n == decide n.Prime &&
  Read.output (n.bits.foldl Read.advance (Read.Tag.first (B := B))) == depth B ((n+1)/4)

def unsafeWindow (n : ℕ) : Bool :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let k := (n+1)/4
    let s := Route.ones (k-1).bits
    let j := depth 8 k
    let u := k/2^s
    let w := u/3^j
    if j=0 ∨ n%2=0 then false else
    if n%4=3 then
      let t := up n (seed (pick n).1) s (j-1) w
      decide (t=0) && !(sieve n (scale s (j-1)) w (width s (j-1) w))
    else
      let z := down n (Minus.base n) s (j-1) w
      decide (z= -1) && !(Minus.sieve n (scale s (j-1)) w (width s (j-1) w))
  else false

#guard 527 = 17*31 ∧ 3277 = 29*113
#guard [527,3277].all fun n => unsafeWindow n && !(decideLift 8 n)

def report (n : ℕ) :=
  if h : n>0 then
    letI : NeZero n := ⟨h.ne'⟩
    let k := (n+1)/4
    let s := Route.ones (k-1).bits
    let j := depth 8 k
    let u := k/2^s
    let w := u/3^j
    let strong := if n%4=3 then
        decide ((up n (seed (pick n).1) s (j-1) w)^2=3)
      else
        let z := down n (Minus.base n) s (j-1) w
        decide (z^2+1=z)
    let use := j>0 && strong
    (n,j,use,span (s+2) u,if use then width s (j-1) w else span (s+2) u)
  else (n,n,false,n,n)

#guard report 8747 = (8747,7,true,16,1)
#guard report 1621 = (1621,4,true,8,1)
#guard report 2917 = (2917,6,false,8,8)
#eval [107,109,527,971,1187,1619,1621,2917,3277,8747].map report

end BitRace.PlusTrace.Lift.Audit
