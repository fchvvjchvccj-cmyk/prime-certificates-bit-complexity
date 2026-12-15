import BitRace.SignBasis

/-! Small powers of odd primes already force many different
entries in the final orbit. This counts actual residue classes,
without any assumptions on how their exponents are found. -/
namespace BitRace.PowerClass.Lower
open Finset EF.Criterion
variable {n h e a : ℕ}

def Covers (n h e : ℕ) :=
  1 < h ∧ n.Coprime h ∧ ∀ x : ℕ, Odd x → x.Coprime h → Orbit n h (x^e)

noncomputable def rangeAt (n h : ℕ) := (range (period n h)).image fun i => n^i % h

theorem count (ok : Covers n h e) (nonzero : 0 < e) (enough : 32 ≤ a)
    (fit : a*e < h.size) :
    2^a < 6*a*(period n h + h.size) := by
  have pos := ok.1
  let S := primesAt a
  let U := S \ h.primeFactors
  have included : U.image (fun x => x^e) ⊆ rangeAt n h := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨pr,sz⟩ := mem_primesAt.mp (mem_sdiff.mp hx).1
    have odd := pr.odd_of_ne_two (by
      intro eq
      rw [eq] at sz
      have two : (2:ℕ).size = 2 := by decide
      omega)
    have cop : x.Coprime h := pr.coprime_iff_not_dvd.mpr (by
      intro dv
      exact (mem_sdiff.mp hx).2 (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))
    obtain ⟨i,hi,eq⟩ := ok.2.2 x odd cop
    have low : x^e < h := by
      apply lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.size_le.mp sz.le) nonzero.ne')
      rw [← pow_mul]
      exact Nat.lt_size.mp fit
    have value := (show x^e % h = n^i % h from eq)
    rw [Nat.mod_eq_of_lt low] at value
    exact mem_image.mpr ⟨i,mem_range.mpr hi,value.symm⟩
  have seen : U.card ≤ period n h := by
    have inj : Function.Injective (fun x : ℕ => x^e) :=
      fun _ _ eq => (Nat.pow_left_inj nonzero.ne').mp eq
    rw [← card_image_of_injective _ inj]
    exact (card_le_card included).trans (card_image_le.trans_eq (card_range _))
  have combo : S ⊆ U ∪ h.primeFactors := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun no => mem_sdiff.mpr ⟨hx,no⟩)
  have cap : S.card ≤ period n h + h.size :=
    (card_le_card combo).trans ((card_union_le _ _).trans
      (Nat.add_le_add seen (factor_count (Nat.lt_size_self h))))
  exact (primesAt_many enough).trans_le (Nat.mul_le_mul_left _ cap)

end BitRace.PowerClass.Lower
