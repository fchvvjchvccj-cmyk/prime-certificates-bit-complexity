import BitRace.Replay.FourthBridge

/-! Combined fourth-root criterion. The polynomial count concerns
local products, not bit instructions or finding the labels. -/
namespace BitRace.ShortSeeds.Fourth
open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
open BitRace.Relations

variable {n F K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

theorem rows (hb : 131072 ≤ n.size) (lt : F < n) (l : ℕ → ℕ) :
    Fintype.card (Relations.Task F.size (request F)) +
    Fintype.card (Relations.Task n.size (Table.wants n (EF.Criterion.Smooth.cutoff n.size) l))
      ≤ n.size^3 := by
  have a := (Relations.budget F).2
  have b := (Table.cost n (EF.Criterion.Smooth.cutoff n.size) l).2
  have width := Nat.size_le_size lt.le
  refine (Nat.add_le_add a b).trans ?_
  have high := Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2
  have small : 12 * EF.Criterion.Smooth.cutoff n.size ≤ n.size^2 := by
    unfold EF.Criterion.Smooth.cutoff
    omega
  have big := Nat.mul_le_mul_right (n.size^2) hb
  have bigger := Nat.mul_le_mul_right n.size hb
  nlinarith only [high,small,big,bigger,hb,Nat.mul_le_mul_right n.size small]

def Found (n : ℕ) : Prop :=
  ∃ F : ℕ, Pair n F ∨
    (∃ y : Diagram F, localTest n F y = true ∧
      ∃ m : ℕ, ∃ x : Option (Fin m) → ℕ, ∃ E : Fin m → Offset.Ratio.Row (Fin m),
        ∃ i v, globalTest n (EF.Criterion.Smooth.cutoff n.size) x E i v = true)

theorem found_iff (hb : 131072 ≤ n.size) : n.Prime ↔ Found n := by
  constructor
  · intro hp
    have large : 4 ≤ n := by
      by_contra! le
      have hi : n.size ≤ 2 := Nat.size_le.mpr (by omega)
      omega
    have size : n ≤ (n-1)^4 := by
      have sq : n ≤ (n-1)^2 := by
        have := Nat.pow_le_pow_left (show 3 ≤ n-1 by omega) 2
        have h := Nat.mul_le_mul_left (n-1) (show 2 ≤ n-1 by omega)
        rw [← pow_two] at h
        omega
      exact sq.trans (Nat.pow_le_pow_right (by omega) (by decide))
    exact ⟨n-1,Or.inl ((available hb (by omega) size (dvd_refl _)).mp hp)⟩
  · rintro ⟨_,⟨_,a,_,_,b⟩ | ⟨_,a,_,_,_,_,_,b⟩⟩
    · exact by_table hb a b
    · exact by_graph hb a b

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (Dispatch.high K n z → Found n → B.yes n z = true)

theorem bridge (large : 131072 ≤ M) (ok : Implements B) : ShortSeeds.Implements B := by
  intro n z hit picked
  have hb := large.trans hit.1
  rw [← ShortSeeds.found_iff (by omega : 2048 ≤ n.size),found_iff hb]
  exact ok n z hit picked

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  ShortSeeds.frozen B large big (bridge B (by omega) ok) time e3

end BitRace.ShortSeeds.Fourth
