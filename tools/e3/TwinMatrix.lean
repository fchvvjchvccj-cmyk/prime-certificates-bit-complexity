import RaceCoupledTail
import Mathlib
namespace BitRace.Replay.Composite.TwinTape
open Columns Clock
noncomputable section
set_option exponentiation.threshold 16384

/-- 控制器整数均截到有符号八字。批内推演仅产生有限控制转移。 -/
def K : ℕ := 16384
def B : ℤ := 2^K
abbrev I := ↥(Finset.Icc (-(B^8)) (B^8))
instance : Fintype I := Finset.fintypeCoeSort _
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 4096
def small (x : ℤ) : I :=
  ⟨max (-(B^8)) (min (B^8) x),Finset.mem_Icc.mpr
    ⟨le_max_left _ _,max_le (neg_le_self (by unfold B; positivity)) (min_le_left _ _)⟩⟩

structure Summary where
  lo : I
  ly : I
  hi : I
  hy : I
  tx : I
  ty : I
  size : I
  cut : Bool
  nz : Bool
  big : Bool
  deriving Fintype

def empty : Summary := ⟨small 0,small 0,small 0,small 0,small 0,small 0,small 0,false,false,false⟩

def sample (s : Summary) (x y : ℤ) : Summary :=
  let low := fun (u : I) (d : ℤ) => if s.size.val < 2 then small (u.val+d*B^s.size.val.toNat) else u
  let i := min 7 (s.size.val+1)
  let t := s.tx.val/B+x*B^5
  let v := s.ty.val/B+y*B^5
  let set := decide (x≠0 ∨ y≠0)
  let high := fun (u : I) (d : ℤ) => if set then small (d/B^(6-i.toNat)) else u
  ⟨low s.lo x,low s.ly y,high s.hi t,high s.hy v,small t,small v,small i,
   if set then decide (i>6) else s.cut,s.nz || decide (x≠0),s.big || decide (y>1 ∨ i>1 ∧ y≠0)⟩

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  den : ℤ
  sgn : ℤ

def chi (z : ℤ) : ℤ := if z%8=3 ∨ z%8=5 then -1 else 1

def batch (s : Summary) : ℕ → Mat → Mat
  | 0,m => m
  | j+1,m =>
    let ⟨a,b,c,d,t,e⟩ := m
    let r := (a*s.lo.val+b*s.ly.val)/t%8
    let l := (c*s.lo.val+d*s.ly.val)/t%8
    let h := (a-c)*s.hi.val+(b-d)*s.hy.val
    if r%2=0 then batch s j ⟨a,b,2*c,2*d,2*t,e*chi l⟩
    else if |h| ≤ (if s.cut then 2*t else 0) then ⟨a-c,b-d,2*c,2*d,2*t,e*chi l⟩
    else if h>0 then batch s j ⟨a-c,b-d,2*c,2*d,2*t,e*chi l⟩
    else batch s j ⟨c-a,d-b,2*a,2*b,2*t,e*chi r*(if r%4=3 ∧ l%4=3 then -1 else 1)⟩

structure Action where
  a : I
  b : I
  c : I
  d : I
  den : I
  sgn : I
  minus : Bool
  deriving Fintype

def action (s : Summary) (sign : I) (minus : Bool) : Action :=
  let m := batch s K ⟨1,0,0,1,1,sign.val⟩
  let fold := fun z => small (if minus then -z else z)
  ⟨fold m.a,small m.b,fold m.c,small m.d,small m.den,small m.sgn,minus⟩

end
end BitRace.Replay.Composite.TwinTape
