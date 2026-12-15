import tools.e3.ForceLoop

/-! 证书直接给出 b 位 Montgomery 代表。按完整读取再反转装栈的实现计价。 -/
namespace BitRace.Replay.Composite.ForceLoop
open BitRace.EF.Criterion Sweep LucasSweep LucasWatch

def cols (b : ℕ) := (b+16385)/16384
def width (b : ℕ) := (3*16384+2)*cols b

def load (b : ℕ) := (b+1)+b+(width b+1)+(width b+2)+(width b+1)
def total (b s : ℕ) := load b + s + fee 16384 (cols b) s + 1

theorem formula (b s : ℕ) :
    total b s = 2*b+3*width b+6+s*(cols b*(196616*cols b+4)+2) := by
  unfold total load fee LucasSweep.bill cost bits
  ring

theorem cap {b : ℕ} (big : 131072 ≤ b) : 5*total b 362 ≤ 2*b^2 := by
  have hi : 8*16384*cols b ≤ 9*b+8 := by unfold cols;omega
  have a := Nat.mul_le_mul hi hi
  have g := Nat.mul_le_mul big (le_refl b)
  rw [formula,width]
  linarith only [hi,a,g,big,Nat.zero_le (cols b)]

theorem fits {b : ℕ} (big : 131072 ≤ b) : total b 362 < CM.V b := by
  have h := CM.V_lower (by omega : 65 ≤ b)
  have c := cap big
  omega

theorem front {b : ℕ} : load b + 1 ≤ total b 362 := by
  unfold total;omega

theorem barrier {b s : ℕ} (big : 131072 ≤ b) (many : 911 ≤ s) :
    CM.V b < total b s := by
  have a : b ≤ 16384*cols b := by unfold cols;omega
  have x := Nat.mul_le_mul a a
  have g := Nat.mul_le_mul big (le_refl b)
  have h := CM.U_upper b
  have l := CM.V_le_U b
  have c := Nat.mul_le_mul_right (cols b*(196616*cols b+4)+2) many
  rw [formula]
  linarith only [c,x,g,h,l,big,Nat.zero_le (cols b),Nat.zero_le (width b)]

end BitRace.Replay.Composite.ForceLoop
