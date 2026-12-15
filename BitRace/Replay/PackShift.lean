import BitRace.Replay.PackCenter
import BitRace.Replay.PackField

/-! Use the same vector in every slot permutation. Only the
packed products change. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset Polynomial
variable {h n a B U : ℕ} [NeZero h]

noncomputable def rotate (unit : a.Coprime h) : ZMod h ≃ ZMod h :=
  let u := ZMod.unitOfCoprime a unit
  { toFun := fun i => ↑u⁻¹ * i
    invFun := fun i => ↑u * i
    left_inv := fun i => by dsimp only;rw [← mul_assoc,Units.mul_inv,one_mul]
    right_inv := fun i => by dsimp only;rw [← mul_assoc,Units.inv_mul,one_mul] }

theorem same_mass (x : ZMod h → ℕ) (a : Flat U x) (e : ZMod h ≃ ZMod h) :
    Flat U (x ∘ e) := ⟨fun i => a.1 (e i),(Equiv.sum_comp e x).trans a.2⟩

theorem block [Nontrivial (ZMod n)] (x : ZMod h → ℕ) (mass : Flat U x)
    (big : h*(2*U)^2+1 < B) (unit : a.Coprime h) :
    let f := pol (centred n U x)
    let z := pack B x * pack B (x ∘ rotate unit)
    X^h-1 ∣ f * perm h a f ↔ ∀ j : ZMod h, residue n h U B z j := by
  dsimp only
  rw [permutes _ unit,check]
  exact forall_congr' fun i => (compare x _ mass (same_mass x mass (rotate unit)) big i).symm

def Checked (n h U B : ℕ) [NeZero h] (A : Finset ℕ) (x : ZMod h → ℕ) :=
  1 < h ∧ n.Coprime h ∧ Flat U x ∧ h*(2*U)^2+1 < B ∧
  (∃ i, IsUnit (centred n U x i)) ∧
  perm h (n%h) (pol (centred n U x)) = pol (centred n U x) ∧
  ∀ a ∈ A, ∃ u : a.Coprime h, ∀ j : ZMod h,
    residue n h U B (pack B x * pack B (x ∘ rotate u)) j

theorem Checked.valid [Nontrivial (ZMod n)] {A : Finset ℕ} {x : ZMod h → ℕ}
    (ok : Checked n h U B A x) : Valid n h A (pol (centred n U x)) := by
  obtain ⟨hi,c,mass,big,⟨i,nonzero⟩,fixed,bans⟩ := ok
  refine ⟨hi,c,short_pol _,⟨i.val,by rwa [of_slot]⟩,fixed,?_⟩
  intro a ha
  obtain ⟨u,tests⟩ := bans a ha
  exact (block x mass big u).mpr tests

theorem Checked.sound [Nontrivial (ZMod n)] {A : Finset ℕ} {x : ZMod h → ℕ}
    (ok : Checked n h U B A x) (cover : Blocks n h A) : Restricts n h :=
  ok.valid.sound cover

end BitRace.PowerClass.Shift.Packed
