import RaceRadixStep

/-! 通过自由二次代数比较虚部，不从平方相等推导符号。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist PlusTrace
variable {R : Type} [CommRing R]

theorem half (a : R) (j : ℕ) : V a (2*j+1)=a*W (V a 2) j := by
  induction j with
  | zero => simp [W,(start a).2]
  | succ j ih =>
    rw [W,show 2*(j+1)+1=2*j+1+2 by omega,
      show V a (2*j+1+2)=a*V a (2*j+1+1)-V a (2*j+1) from Inline.recurrence ..,
      show 2*j+1+1=2*(j+1) by omega,ih,
      ←show V (V a 2) (j+1)=V a (2*(j+1)) from Inline.compose ..]
    ring

theorem wmap {S : Type} [CommRing S] (f : R →+* S) (a : R) (j : ℕ) :
    f (W a j)=W (f a) j := by
  induction j with
  | zero => simp [W]
  | succ j ih => rw [W,W,map_sub,ih];unfold V;rw [(pair_map f _ _).1]

theorem multiply (a : R) (j i : ℕ) :
    W a (j+(2*j+1)*i)=W a j*W (V a (2*j+1)) i := by
  let T := QuadraticAlgebra R (a+2) 0
  let t : T := ⟨0,1⟩
  let f := algebraMap R T
  have base : V t 2=f a := by
    rw [twice,sq]
    apply QuadraticAlgebra.ext <;> simp [t,f,T]
  have comp : V (V t (2*j+1)) 2=f (V a (2*j+1)) := by
    rw [←show V (V t 2) (2*j+1)=V (V t (2*j+1)) 2 by
      unfold V;rw [Inline.compose,mul_comm,Inline.compose],base]
    exact (pair_map f a _).1.symm
  have e : t*f (W a (j+(2*j+1)*i))=t*f (W a j*W (V a (2*j+1)) i) := by
    rw [map_mul,wmap,wmap,wmap,←base,←half,
      show 2*(j+(2*j+1)*i)+1=(2*j+1)*(2*i+1) by ring,
      ←show V (V t (2*j+1)) (2*i+1)=V t ((2*j+1)*(2*i+1)) from Inline.compose ..,
      half,comp,half,mul_assoc]
  simpa [t,f,T] using congrArg QuadraticAlgebra.im e

theorem agrees (j : ℕ) : down (W (-5:R) j)=W (-5:R) (7*j+3) := by
  rw [show 7*j+3=j+(2*j+1)*3 by ring,multiply]
  have h : V (-5:R) (2*j+1)=seed (W (-5:R) j) := by
    have e := oddSquare (-5:R) j
    unfold seed
    linear_combination e
  rw [h]
  generalize W (-5:R) j=z
  have e : V (seed z) 3=seed z*V (seed z) 2 - V (seed z) 1 := Inline.recurrence _ 1
  rw [W,W,W,W,e,twice,(start _).2]
  unfold down cubic
  ring
end BitRace.OrbitEnd.Joint.SumGate.Radix
