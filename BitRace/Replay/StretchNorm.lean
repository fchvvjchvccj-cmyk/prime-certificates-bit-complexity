import BitRace.Replay.StretchTable
import BitRace.Replay.StretchOrbit

/-! The common comparator has no false positives here: the difference
between slots zero and two is exactly the norm, without modular division. -/
namespace BitRace.PowerClass.Stretch.Nineteen

theorem expand_cyclic (D : ℕ) (i : Slot) :
    cyclic (left D) (right D) i =
      cyclic a c i + (cyclic b c i + cyclic a d i)*D + cyclic b d i*D^2 := by
  unfold cyclic
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold left right
  ring

def centre (D : ℕ) := 1073 + 11020*D + 36100*D^2

theorem common (D : ℕ) (i : Slot) :
    cyclic (left D) (right D) i + weight i * norm D = centre D := by
  rw [expand_cyclic,centre,← constants i,← linear i,← square i]
  unfold norm root
  ring

theorem witness (D : ℕ) :
    cyclic (left D) (right D) 0 = cyclic (left D) (right D) 2 + norm D := by
  have lo := common D 0
  have hi := common D 2
  rw [show weight 0 = 6 by decide +kernel] at lo
  rw [show weight 2 = 7 by decide +kernel] at hi
  omega

theorem criterion (D n : ℕ) (j : Slot) :
    (∀ i, cyclic (left D) (right D) i % n = cyclic (left D) (right D) j % n)
      ↔ n ∣ norm D := by
  constructor
  · intro ok
    have eq : cyclic (left D) (right D) 0 ≡ cyclic (left D) (right D) 2 [MOD n] :=
      (ok 0).trans (ok 2).symm
    rw [witness,← ZMod.natCast_eq_natCast_iff,Nat.cast_add] at eq
    exact (ZMod.natCast_eq_zero_iff _ _).mp (add_left_cancel (eq.trans (add_zero _).symm))
  · intro hit i
    have same (k : Slot) : cyclic (left D) (right D) k % n = centre D % n := by
      conv_rhs => rw [← common D k]
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hit _),Nat.add_zero,
        Nat.mod_mod]
    exact (same i).trans (same j).symm

theorem local_result {D n : ℕ} (res : n%19=4) (odd : Odd n) (j : Slot)
    (yes : ∀ i, cyclic (left D) (right D) i % n = cyclic (left D) (right D) j % n) :
    1 < 19 ∧ n.Coprime 19 ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ i < orderOf (n : ZMod 19), p ≡ n^i [MOD 19] :=
  orbit (t:=root D) res odd ((criterion D n j).mp yes)

end BitRace.PowerClass.Stretch.Nineteen
