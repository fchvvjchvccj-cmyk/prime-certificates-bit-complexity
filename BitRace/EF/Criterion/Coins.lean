import BitRace.EF.Criterion.Sampler
import BitRace.Speed

/-! 两个低位优先的等长字就是完整的公平选择树。允许制证机提早判定失败，
    但须把每一片叶子剩余的随机位读完，若采用重放还要复制。 -/

namespace BitRace.EF.Criterion.Sampler

open Finset

variable {s w p u : ℕ}

def span (s w : ℕ) := 2 * (s + w)

def pack (s w : ℕ) (x : Affine.Word (2 ^ s) (2 ^ w)) : Bits :=
  List.ofFn fun i : Fin (s + w) => x.val.testBit i

def tape (s w : ℕ) (o : Coins s w) : Bits := pack s w o.1 ++ pack s w o.2

def leaves (s w : ℕ) := (univ : Finset (Coins s w)).image (tape s w)

private theorem pack_inj (s w : ℕ) : Function.Injective (pack s w) := by
  intro x y h
  have he := List.ofFn_injective h
  apply ZMod.val_injective _
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s + w
  · exact congrFun he ⟨i, hi⟩
  · have hs : 2 ^ s * 2 ^ w ≤ 2 ^ i := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt _).trans_le hs),
      Nat.testBit_lt_two_pow ((ZMod.val_lt _).trans_le hs)]

theorem tape_inj (s w : ℕ) : Function.Injective (tape s w) := by
  intro a b h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [pack])
  exact Prod.ext (pack_inj s w h₁) (pack_inj s w h₂)

theorem tape_length (o : Coins s w) : (tape s w o).length = span s w := by
  simp [tape, span, pack, two_mul]

theorem coins_card (s w : ℕ) : Fintype.card (Coins s w) = 2 ^ span s w := by
  simp only [Coins, Affine.Seed, Affine.Word, Fintype.card_prod, ZMod.card, span]
  rw [← pow_add, ← pow_add, two_mul]

theorem leaf_length {z : Bits} (h : z ∈ leaves s w) : z.length = span s w := by
  obtain ⟨o, _, rfl⟩ := mem_image.mp h
  exact tape_length o

theorem full_tree (s w : ℕ) :
    (leaves s w).card = 2 ^ span s w ∧
    (∑ z ∈ leaves s w, weight z) = 1 ∧
    (∀ x ∈ leaves s w, ∀ y ∈ leaves s w, x <+: y → x = y) := by
  have h : (leaves s w).card = 2 ^ span s w := by
    rw [leaves, card_image_of_injective _ (tape_inj s w), card_univ, coins_card]
  refine ⟨h, ?_, fun _ hx _ hy hxy => hxy.eq_of_length ((leaf_length hx).trans
    (leaf_length hy).symm)⟩
  calc
    _ = ∑ _z ∈ leaves s w, 1 / (2 : ℚ) ^ span s w :=
      sum_congr rfl fun _ hz => by rw [weight, leaf_length hz]
    _ = 1 := by
      rw [sum_const, h, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

theorem good_mass (p u s w : ℕ) :
    (∑ z ∈ (exceptions p u s w)ᶜ.image (tape s w), weight z) =
      1 - ((exceptions p u s w).card : ℚ) / 2 ^ span s w := by
  rw [sum_image (tape_inj s w).injOn]
  have h := card_le_univ (exceptions p u s w)
  rw [coins_card] at h
  simp only [weight, tape_length, sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub h,
    coins_card, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- 这里只要求好字对确实映到成功叶。别的叶可以早停、变长，或也能成功。 -/
theorem success_mass {M : Machines}
    (hs : 2 ^ s * (exceptions p u s w).card < 2 ^ span s w * (6 * w + 12))
    (h : ∀ o, Works p u s w o → tape s w o ∈ M.ok p) :
    1 - (6 * w + 12 : ℚ) / 2 ^ s < ∑ z ∈ M.ok p, weight z := by
  have h₀ : ((exceptions p u s w).card : ℚ) / 2 ^ span s w < (6 * w + 12 : ℚ) / 2 ^ s := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (2 ^ span s w)]
    exact_mod_cast hs
  refine (sub_lt_sub_left h₀ 1).trans_le ?_
  rw [← good_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (weight_pos _).le)
  intro z hz
  obtain ⟨o, ho, rfl⟩ := mem_image.mp hz
  exact h o (not_mem_iff.mp (mem_compl.mp ho))

end BitRace.EF.Criterion.Sampler
