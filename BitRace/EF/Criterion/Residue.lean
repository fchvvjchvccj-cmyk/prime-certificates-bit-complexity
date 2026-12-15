import BitRace.EF.Criterion.Bands
import BitRace.EF.Criterion.Signs

/-! 已知小素因子所属的剩余类后，核验至多 k−2 个固定次数多项式的整数根。 -/

namespace BitRace.EF.Criterion.Window

open Polynomial

/-- 证书只携带两个系数盒和有界断点表。 -/
structure Piece (k z i : ℕ) where
  pos : BandBox k z i
  neg : BandBox k z i
  cuts : Finset ℕ

abbrev Packet (k z : ℕ) := (i : Fin (k - 2)) → Piece k z i.val

variable {k z i n F u : ℕ}

def clear (n F x : ℕ) : Prop := n ≤ F * x + 1 ∨ ¬ F * x + 1 ∣ n

/-- 除法只需核查一对有界商余数。 -/
theorem clear_iff {x : ℕ} :
    clear n F x ↔ n ≤ F * x + 1 ∨
      ∃ q ≤ n, ∃ r ≤ n, 0 < r ∧ r < F * x + 1 ∧ n = (F * x + 1) * q + r := by
  unfold clear
  refine or_congr_right ?_
  constructor
  · intro hd
    refine ⟨_, Nat.div_le_self n (F * x + 1), _, Nat.mod_le n (F * x + 1),
      Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h)),
      Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  · rintro ⟨q, _, r, _, hr, hlt, he⟩ hd
    rw [he] at hd
    have h := (Nat.dvd_add_right (dvd_mul_right _ q)).mp hd
    exact hlt.not_ge (Nat.le_of_dvd hr h)

def Piece.valid (n F u : ℕ) (piece : Piece k z i) : Prop :=
  let P := form piece.pos - form piece.neg
  piece.pos ≠ piece.neg ∧ Aligned n u (depth k i) P ∧
  Chart P (4 * k - 1) ((2 ^ z) ^ i) ((2 ^ z) ^ (i + 1) - 1) (clear n F) piece.cuts

def Checked (n F u : ℕ) (packet : Packet k z) : Prop :=
  ∀ i : Fin (k - 2), (packet i).valid n F u

/-- 这里只约束可能成为最小素因子的那些素数。 -/
def Forced (n F : ℕ) : Prop :=
  ∀ d : ℕ, d.Prime → d ∣ n → d ^ 2 ≤ n → F ∣ d - 1

theorem residue_sound (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hn : n < (2 ^ z) ^ (4 * k)) (hf : (2 ^ z) ^ (k + 2) ≤ F)
    (hu : n = F * u + 1) (hn₀ : 2 ≤ n) (force : Forced n F)
    {packet : Packet k z} (hc : Checked n F u packet) : n.Prime := by
  by_contra h
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hs : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  have hv : d ∣ n := Nat.minFac_dvd n
  obtain ⟨x, hx⟩ := force d hd hv hs
  have he : d = F * x + 1 := by have := hd.two_le; omega
  have hpos : 0 < x := Nat.pos_of_ne_zero (fun h₀ => hd.ne_one (by simp [he, h₀]))
  obtain ⟨i, hi, hl, hr⟩ := locate hk hz hn hf hpos he hs
  let part := packet ⟨i, hi⟩
  have hpart : part.valid n F u := hc ⟨i, hi⟩
  have hr₀ := band_root hk hz hf hu he hpart.2.1 hv hl hr
  have hdg := (natDegree_sub_le (form part.pos) (form part.neg)).trans
    (max_le (degree_form _) (degree_form _))
  have ht := chart_sound hdg hpart.2.2 hl (Nat.le_sub_one_of_lt hr) hr₀
  unfold clear at ht
  rcases ht with ht | ht
  · have := hd.two_le
    nlinarith
  · exact ht (he ▸ hv)

/-- 素数上的覆盖与短码存在性只用抽屉原理和根数界。 -/
theorem residue_complete (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z) (hn : n < (2 ^ z) ^ (4 * k))
    (hf : 0 < F) (hp : n.Prime) (u : ℕ) :
    ∃ packet : Packet k z, Checked n F u packet := by
  have hz₀ : 0 < z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hz
    omega
  have each (i : Fin (k - 2)) : ∃ part : Piece k z i.val, part.valid n F u := by
    obtain ⟨a, b, hab, hc⟩ := exists_band hk hz₀ hn hp.pos u i.val
    have hne : form a - form b ≠ 0 := sub_ne_zero.mpr (fun h => hab (form_injective h))
    have hd := (natDegree_sub_le (form a) (form b)).trans
      (max_le (degree_form _) (degree_form _))
    have hh : (2 ^ z) ^ i.val ≤ (2 ^ z : ℕ) ^ (i.val + 1) - 1 := by
      have := Nat.pow_lt_pow_right (by omega : 1 < 2 ^ z) (Nat.lt_succ_self i.val)
      exact Nat.le_sub_one_of_lt this
    have ht (x : ℕ) (hl : (2 ^ z) ^ i.val ≤ x) : clear n F x := by
      have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
      by_cases hs : n ≤ F * x + 1
      · exact Or.inl hs
      right
      intro h
      rcases hp.eq_one_or_self_of_dvd _ h with h₁ | h₁
      · have := Nat.mul_pos hf hx
        omega
      · omega
    obtain ⟨S, hs⟩ := chart_exists (test := clear n F) hne hd hh (fun x h _ _ => ht x h)
    exact ⟨⟨a, b, S⟩, hab, hc, hs⟩
  choose packet hpack using each
  exact ⟨packet, hpack⟩

/-- 位数取整的一个统一选择。 -/
def scale (k b : ℕ) := (b + (4 * k - 1)) / (4 * k)

theorem scale_bounds (hk : 2 ≤ k) (b : ℕ) :
    b ≤ 4 * k * scale k b ∧ 4 * k * scale k b < b + 4 * k := by
  have hp : 0 < 4 * k := by omega
  have hd := Nat.div_add_mod (b + (4 * k - 1)) (4 * k)
  have ht := Nat.mod_lt (b + (4 * k - 1)) hp
  unfold scale
  omega

theorem scale_fits (hk : 2 ≤ k) (n : ℕ) :
    n < (2 ^ scale k n.size) ^ (4 * k) := by
  rw [← pow_mul, mul_comm (scale k n.size)]
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (scale_bounds hk _).1)

end BitRace.EF.Criterion.Window
