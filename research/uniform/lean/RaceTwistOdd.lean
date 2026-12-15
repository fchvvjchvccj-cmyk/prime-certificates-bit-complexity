import RaceSumScale
import RaceInlineTrace
import LucasIdeal

/-! 奇次迹的平方因子，在任意交换环上工作。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open PlusTrace
variable {R : Type} [CommRing R]
abbrev V (a : R) (j : ℕ) := (pair a j).1

def W (a : R) : ℕ → R
  | 0 => 1
  | j+1 => V a (j+1) - W a j

theorem start (a : R) : V a 0=2 ∧ V a 1=a := by
  unfold V
  rw [show pair a 1=pair a (2*0+1) from rfl,Tree.odd]
  simp [pair]
  ring

theorem twice (a : R) : V a 2=a^2-2 := by
  rw [show 2=0+2 from rfl,show V a (0+2)=a*V a 1-V a 0 from Inline.recurrence a 0,
    (start a).1,(start a).2,sq]

theorem cross (a : R) (j : ℕ) : V a (2*j+1)=V a j*V a (j+1)-a := by
  obtain ⟨x,y,p,s⟩ := Inline.roots a
  let f := algebraMap R (QuadraticAlgebra R (-1) a)
  apply (show Function.Injective f from QuadraticAlgebra.algebraMap_injective)
  change x+y=f a at s
  simp only [V,map_sub,map_mul,(pair_map f _ _).1,←s,Inline.pair_eq p]
  exact (Inline.cross p j).symm

theorem adjacent (a : R) (j : ℕ) : (a+2)*W a j=V a (j+1)+V a j := by
  induction j with
  | zero => simp [W,(start a).1,(start a).2]
  | succ j ih =>
    rw [W]
    have e : V a (j+2)=a*V a (j+1)-V a j := Inline.recurrence a j
    linear_combination -ih - e

theorem oddSquare (a : R) (j : ℕ) : V a (2*j+1)+2=(a+2)*W a j^2 := by
  induction j with
  | zero => simp [W,(start a).2]
  | succ j ih =>
    rw [cross] at ih
    rw [cross,W]
    have e : V a (j+2)=a*V a (j+1)-V a j := Inline.recurrence a j
    linear_combination ih + V a (j+1)*e + 2*V a (j+1)*adjacent a j

theorem doubleDiff (a : R) (d : ℕ) :
    V (V a 2) d-2=(V a d-2)*(V a d+2) := by
  have e : V (V a 2) d=V (V a d) 2 := by
    unfold V
    rw [Inline.compose,mul_comm,Inline.compose]
  rw [e,twice];ring

theorem preserve {a : R} {d j : ℕ} (two : IsUnit (2:R)) (top : V a (d*(2*j+1))=2) :
    IsUnit (V a d+2) ∧ LucasIdeal.Same (V (V a 2) d-2) (V a d-2) := by
  have e := oddSquare (V a d) j
  rw [show V (V a d) (2*j+1)=V a (d*(2*j+1)) from Inline.compose ..,top] at e
  have unit : IsUnit (V a d+2) := isUnit_of_mul_isUnit_left (e ▸
    (show IsUnit (2+2:R) by rw [show (2+2:R)=2*2 by ring];exact two.mul two))
  rw [doubleDiff]
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp unit
  exact ⟨unit,⟨w,by rw [mul_assoc,hw,mul_one]⟩,dvd_mul_right ..⟩

end BitRace.OrbitEnd.Joint.SumGate.Twist
