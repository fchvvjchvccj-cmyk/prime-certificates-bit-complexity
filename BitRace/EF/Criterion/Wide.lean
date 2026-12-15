import BitRace.EF.Criterion.LargeOrder
import BitRace.EF.Criterion.OddCredit

/-! 一条面向所有大素数的分支。底数恰为 1 到 2^w，阶可以随底数变化。
    计数不假设 p−1 有大素因子，也不把分解或求阶放在机器外执行。 -/

namespace BitRace.EF.Criterion.LargeOrder

open Finset BitRace.Replay

variable {p w b t : ℕ} {T : Tree}

abbrev Word (w : ℕ) := Fin (2 ^ w)

def tape (w : ℕ) (i : Word w) : Bits :=
  List.ofFn fun j : Fin w => i.val.testBit j

theorem length (i : Word w) : (tape w i).length = w := by simp [tape]

theorem tape_inj (w : ℕ) : Function.Injective (tape w) := by
  intro i j h
  have he := List.ofFn_injective h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · exact congrFun he ⟨k,hk⟩
  have hs : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hs), Nat.testBit_lt_two_pow (j.isLt.trans_le hs)]

noncomputable def misses (p w : ℕ) : Finset (Word w) := by
  classical
  exact univ.filter (fun i : Word w => ¬ Pass p (i.val + 1))

theorem miss_count (hp : p.Prime) (hw : 2 ^ w < p) (ht : p < (t+1)^3) :
    (misses p w).card ≤ (t + 1) * t / 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h₁ (i : Word w) : i.val + 1 < p := lt_of_le_of_lt i.isLt hw
  have cop (i : Word w) : (i.val + 1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (h₁ i))).symm
  let f (i : Word w) := ZMod.unitOfCoprime (i.val + 1) (cop i)
  have val (i : Word w) : (f i : ZMod p).val = i.val + 1 := by
    rw [show (f i : ZMod p) = (↑(i.val + 1) : ZMod p) from ZMod.coe_unitOfCoprime _ _, ZMod.val_natCast_of_lt (h₁ i)]
  have hcard := small_bound hp t
  refine le_trans (b := (small p t).card) ?_ hcard
  apply card_le_card_of_injOn f
  · intro i hi
    have hm : ¬ Pass p (i.val + 1) := (mem_filter.mp hi).2
    rw [← val i, pass_iff hp, not_lt] at hm
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! hl
    have he : (t+1) ^ 3 ≤ orderOf (f i) ^ 3 := Nat.pow_le_pow_left hl 3
    exact ht.not_ge (he.trans hm)
  · intro i _ j _ h
    have := (val i).symm.trans ((congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) h).trans (val j))
    exact Fin.ext (Nat.succ.inj this)

theorem mass_bound (hr : ∀ i : Word w, Pass p (i.val + 1) → T.accept (tape w i) = true) :
    1 - ((misses p w).card : ℚ) / 2 ^ w ≤ T.mass := by
  classical
  have hh : (misses p w).card ≤ 2 ^ w := by simpa using card_le_univ (misses p w)
  have h : (∑ z ∈ (misses p w)ᶜ.image (tape w), weight z) =
      1 - ((misses p w).card : ℚ) / 2 ^ w := by
    rw [sum_image (tape_inj w).injOn]
    simp only [weight, length, sum_const, card_compl, nsmul_eq_mul, Fintype.card_fin,
      Nat.cast_sub hh, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [← h, Tree.mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (weight_pos _).le)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have ha := hr i (by
    by_contra hm
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,hm⟩))
  exact mem_filter.mpr ⟨Tree.accepted_leaf ha,ha⟩

end BitRace.EF.Criterion.LargeOrder
