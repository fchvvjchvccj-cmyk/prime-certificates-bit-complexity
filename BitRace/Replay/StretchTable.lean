import BitRace.Replay.StretchExit
import Mathlib.Data.ZMod.Basic

/-! Explicit affine vectors, in degree order, for a degree-nine split at 19.
The levels of the convolution are checked in the kernel. Only the real fixed
dimensions occur in these tables; D represents a potentially unbounded stream. -/
namespace BitRace.PowerClass.Stretch.Nineteen

abbrev Slot := ZMod 19
abbrev Vector := Slot → ℕ

def a (j : Slot) : ℕ :=
  match j.val with
  | 0 => 5
  | 1 => 4
  | 2 => 11
  | 3 => 6
  | 4 => 0
  | 5 => 10
  | 6 => 12
  | 7 => 3
  | 8 => 6
  | 9 => 9
  | _ => 7

def b (j : Slot) : ℕ :=
  match j.val with
  | 1 => 0
  | 3 => 76
  | 4 => 0
  | 5 => 0
  | 6 => 76
  | 8 => 0
  | _ => 38

def c (j : Slot) : ℕ :=
  match j.val with
  | 0 => 5
  | 1 => 8
  | 2 => 11
  | 3 => 2
  | 4 => 4
  | 5 => 14
  | 6 => 8
  | 7 => 3
  | 8 => 10
  | 9 => 9
  | _ => 7

def d (j : Slot) : ℕ :=
  match j.val with
  | 1 => 76
  | 3 => 0
  | 4 => 76
  | 5 => 76
  | 6 => 0
  | 8 => 76
  | _ => 38

def weight (j : Slot) : ℕ :=
  match j.val with
  | 2 => 7
  | 4 => 4
  | 5 => 8
  | 6 => 9
  | 7 => 2
  | 8 => 5
  | 9 => 12
  | 10 => 5
  | 11 => 2
  | 12 => 9
  | 13 => 8
  | 14 => 4
  | 16 => 7
  | _ => 6

def left (D : ℕ) : Vector := fun i => a i + b i*D
def right (D : ℕ) : Vector := fun i => c i + d i*D
def shift (D : ℕ) := 7 + 38*D
def root (D : ℕ) := 2 + 38*D
def norm (D : ℕ) := (root D)^2 + 19

theorem dimensions : ∀ i : Slot,
    a i ≤ 14 ∧ b i ≤ 76 ∧ c i ≤ 14 ∧ d i ≤ 76 := by decide +kernel

theorem shifted (D : ℕ) (i : Slot) :
    left D i ≤ 2*shift D ∧ right D i ≤ 2*shift D := by
  obtain ⟨x,y,z,w⟩ := dimensions i
  have l := Nat.mul_le_mul_right D y
  have r := Nat.mul_le_mul_right D w
  unfold left right shift
  omega

theorem tails : ∀ i : Slot, 9 < i.val →
    a i = 7 ∧ b i = 38 ∧ c i = 7 ∧ d i = 38 := by decide +kernel

theorem top (D : ℕ) :
    left D 9 = shift D + 2 ∧ right D 9 = shift D + 2 := by
  have head : a 9 = 9 ∧ b 9 = 38 ∧ c 9 = 9 ∧ d 9 = 38 := by decide +kernel
  simp only [left,right,head.1,head.2.1,head.2.2.1,head.2.2.2,shift]
  omega

def cyclic (f g : Vector) (j : Slot) := ∑ i : Slot, f i * g (j-i)

set_option maxHeartbeats 1000000 in
theorem constants : ∀ i : Slot, cyclic a c i + weight i * 23 = 1073 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem linear : ∀ i : Slot, cyclic b c i + cyclic a d i + weight i * 152 = 11020 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem square : ∀ i : Slot, cyclic b d i + weight i * 1444 = 36100 := by decide +kernel

end BitRace.PowerClass.Stretch.Nineteen
