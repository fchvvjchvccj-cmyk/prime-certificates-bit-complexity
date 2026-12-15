import tools.e3.JointGate
import tools.e3.ProbeCases
namespace BitRace.Joint
open Signed Probe

theorem good :
    D (8:ZMod 61) 15=0 ∧ D (9:ZMod 61) 15=0 ∧
    D (8:ZMod 61) 5=53 ∧ D (9:ZMod 61) 3=31 ∧
    D (8:ZMod 61) 3=0 ∧ D (9:ZMod 61) 5=0 ∧
    D (8:ZMod 61) 5 * D (9:ZMod 61) 3 ≠ 0 := by decide +kernel

theorem prime61 : Nat.Prime 61 := by
  let t : ℕ → ℕ := fun r => if r=3 then 8 else 9
  apply sound (j:=2) (k:=15) (S:={3,5}) (v:=fun _ => 1) (T:=t) (h:=fun r => 15/r)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
  all_goals simp [t]
  all_goals first | exact shortClear (by decide) (by decide) | exact ⟨1,1,by decide,by decide⟩ | decide +kernel

set_option maxRecDepth 32000 in
theorem wrong :
    9061=13*41*17 ∧ ¬Nat.Prime 9061 ∧
    D (5066:ZMod 9061) 2265=0 ∧ D (5066:ZMod 9061) 755=4182 ∧
    D (5066:ZMod 9061) 453=6188 ∧ (4182:ZMod 9061)≠0 ∧ (6188:ZMod 9061)≠0 ∧
    (4182:ZMod 9061)*6188=0 := by
  have a := value 5066 9061 2265
  have b := value 5066 9061 755
  have c := value 5066 9061 453
  simp only [Nat.cast_ofNat] at a b c
  rw [a,b,c]
  refine ⟨by decide,fun pr => ?_,?_⟩
  · have d := (Nat.dvd_prime pr).mp (show 13 ∣ 9061 by decide)
    omega
  decide +kernel

theorem clear9061 : Clear 60 9061 := by
  rintro d dv big small ⟨s,k,sq,eq⟩
  have bd : d≤95 := by nlinarith
  have a : (s-1)*(s+1)=0 := by linear_combination sq
  rcases mul_eq_zero.mp a with z|z
  · have h : s=1 := by omega
    rw [h] at eq
    have y : d=61 := by omega
    subst d; revert dv; decide
  have h : s= -1 := by omega
  rw [h] at eq
  have y : d=59 := by omega
  subst d; revert dv; decide
end BitRace.Joint
