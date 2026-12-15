import BitRace.Replay.OffsetGroup
import BitRace.Replay.OffsetPair

/-! The determinant is allowed to be composite. No order or prime
factor authentication is requested in this certificate. -/
namespace BitRace.Offset
open BitRace.Relations

variable {I : Type} [DecidableEq I] [Fintype I] {n y k : ℕ}
  {x : Option I → ℕ} {E : I → Ratio.Row I}

def Covers (x : Option I → ℕ) (y k : ℕ) :=
  x none = y ∧ ∀ i, i < 2*k → ∃ j, x j = y+i

namespace Ratio

theorem fixed (h : Valid n x E) (cert : (mat E).det.natAbs ∣ n-1) (i : Option I) :
    x i ^ (n-1) ≡ x none ^ (n-1) [MOD n] := by
  cases i with
  | none => exact Nat.ModEq.refl _
  | some i =>
    have d := (order_divides (reduce h (dvd_refl n)) i).trans cert
    have hx := orderOf_dvd_iff_pow_eq_one.mp d
    rw [relative,div_pow,div_eq_one] at hx
    have eq := congrArg Units.val hx
    simp only [Units.val_pow_eq_pow_val,unitAt,ZMod.coe_unitOfCoprime] at eq
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]

theorem prime_without_factors (hn : 1 < n) (size : n < k^3) (ns : n.sqrt^2 ≠ n)
    (h : Valid n x E) (cover : Covers x y k)
    (cert : (mat E).det.natAbs ∣ n-1) : n.Prime := by
  apply prime_of_flat hn size ns (y := y)
  · intro i hi
    obtain ⟨j,eq⟩ := cover.2 i hi
    rw [← eq]
    exact h.1 j
  · intro i hi
    obtain ⟨j,eq⟩ := cover.2 i hi
    have w := fixed h cert j
    rwa [eq,cover.1] at w

end Ratio

def Check (n y k : ℕ) (x : Option I → ℕ) (E : I → Ratio.Row I) : Bool :=
  decide (1 < n ∧ n < k^3 ∧ n.sqrt^2 ≠ n ∧
    n.Coprime (∏ i, x i) ∧
    (∀ j, x (E j).a*x (E j).b ≡ x (E j).c*x (E j).e [MOD n]) ∧
    x none = y ∧ (∀ i ∈ Finset.range (2*k), ∃ j, x j = y+i) ∧
    (Ratio.mat E).det.natAbs ∣ n-1)

theorem checked (h : Check n y k x E = true) : n.Prime := by
  obtain ⟨hn,sz,ns,unit,rows,a,c,d⟩ := of_decide_eq_true h
  exact Ratio.prime_without_factors hn sz ns (x := x) (E := E) (y := y)
    ⟨fun i => ((Nat.coprime_prod_right_iff.mp unit) i (Finset.mem_univ i)).symm,rows⟩
    ⟨a,fun i hi => c i (Finset.mem_range.mpr hi)⟩ d

omit [DecidableEq I] in
theorem label_lower (cover : Covers x y k) :
    2*k ≤ Fintype.card I + 1 := by
  have h : Finset.range (2*k) ⊆ Finset.univ.image (fun j => x j-y) := by
    intro t ht
    obtain ⟨j,eq⟩ := cover.2 t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [eq];omega⟩
  have le := (Finset.card_le_card h).trans Finset.card_image_le
  rwa [Finset.card_range,Finset.card_univ,Fintype.card_option] at le

end BitRace.Offset
