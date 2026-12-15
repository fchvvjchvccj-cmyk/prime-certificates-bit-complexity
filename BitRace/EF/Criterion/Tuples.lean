import BitRace.EF.Criterion.SmallTax

/-! 同一低阶子群中的短正整数。若若干个整数相乘仍小于模数，
    乘积的可能数受群大小限制，整数分解的重数则由乘积的约数个数控制。 -/

namespace BitRace.EF.Criterion.Tuples

open Finset

abbrev Pack (A : Finset ℕ) (r : ℕ) := ↥A × (Fin r → ↥A)

variable {A : Finset ℕ} {r H p d C : ℕ}

def value (z : Pack A r) : ℕ := z.1.val * ∏ i, (z.2 i).val
def values (A : Finset ℕ) (r : ℕ) := univ.image (value (A := A) (r := r))

theorem range_value (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < H) (z : Pack A r) :
    0 < value z ∧ value z < H^(r+1) := by
  have ht : 0 < ∏ i, (z.2 i).val := prod_pos fun i _ => pos _ (z.2 i).property
  have hh : (∏ i, (z.2 i).val) ≤ H^r := by
    have hs := prod_le_prod (s := univ) (f := fun i => (z.2 i).val) (g := fun _ => H)
      (fun i _ => (bound _ (z.2 i).property).le)
    simpa using hs
  rw [value,pow_succ']
  exact ⟨Nat.mul_pos (pos _ z.1.property) ht,
    (Nat.mul_lt_mul_of_pos_right (bound _ z.1.property) ht).trans_le (Nat.mul_le_mul_left _ hh)⟩

theorem multiplicity (pos : ∀ x ∈ A, 0 < x) (m : ℕ) (hm : 0 < m) :
    (univ.filter (fun z : Pack A r => value z = m)).card ≤ m.divisors.card^r := by
  let F := univ.filter (fun z : Pack A r => value z = m)
  have he (z : ↥F) : value z.val = m := (mem_filter.mp z.property).2
  let code (z : ↥F) (i : Fin r) : ↥m.divisors :=
    ⟨(z.val.2 i).val, Nat.mem_divisors.mpr ⟨by
      rw [← he z,value]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _,hm.ne'⟩⟩
  have hi : Function.Injective code := by
    intro z w h
    have h₂ : z.val.2 = w.val.2 := by
      funext i
      exact Subtype.ext (congrArg (fun m' : ↥m.divisors => m'.val) (congrFun h i))
    have h₁ := (he z).trans (he w).symm
    rw [value,value,h₂] at h₁
    exact Subtype.ext (Prod.ext (Subtype.ext (Nat.mul_right_cancel
      (prod_pos (fun i _ => pos _ (w.val.2 i).property)) h₁)) h₂)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective code hi

theorem pack_bound (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < H)
    (ht : ∀ m, 0 < m → m < H^(r+1) → m.divisors.card ≤ C) :
    A.card^(r+1) ≤ C^r * (values A r).card := by
  have he : (univ : Finset (Pack A r)).card = A.card^(r+1) := by
    rw [pow_succ']
    simp [Pack]
  rw [← he]
  apply card_le_mul_card_image_of_maps_to (f := value)
    (fun _ h => mem_image_of_mem _ h)
  intro m h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  have hs := range_value pos bound z
  exact (multiplicity pos _ hs.1).trans (Nat.pow_le_pow_left (ht _ hs.1 hs.2) _)

section Roots

variable [NeZero p]

omit [NeZero p] in
theorem value_power (c : (ZMod p)ˣ)
    (hr : ∀ x ∈ A, ((x : ZMod p) * c.val)^d = 1) (z : Pack A r) :
    ((value z : ZMod p) * c.val^(r+1))^d = 1 := by
  have he : (value z : ZMod p) * c.val^(r+1) =
      ((z.1.val : ZMod p)*c.val) * ∏ i, (((z.2 i).val : ZMod p)*c.val) := by
    rw [value,Nat.cast_mul,Nat.cast_prod,pow_succ',prod_mul_distrib,prod_const,
      card_univ,Fintype.card_fin]
    ring
  rw [he,mul_pow,hr _ z.1.property, ← prod_pow]
  simp only [hr _ (z.2 _).property,prod_const_one,mul_one]

theorem distinct_values (hp : p.Prime) (hd : 0 < d) (c : (ZMod p)ˣ)
    (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < H)
    (hr : ∀ x ∈ A, ((x : ZMod p) * c.val)^d = 1)
    (fit : H^(r+1) ≤ p) : (values A r).card ≤ d := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let V := values A r
  have hv (m : ↥V) : 0 < m.val ∧ m.val < p := by
    obtain ⟨z,_,hz⟩ := mem_image.mp m.property
    rw [← hz]
    exact ⟨(range_value pos bound z).1, (range_value pos bound z).2.trans_le fit⟩
  let g (m : ↥V) := ZMod.unitOfCoprime m.val
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hv m).1 (hv m).2)).symm
  have hinj : Function.Injective g := by
    intro m m' h
    have he := congrArg (fun t : (ZMod p)ˣ => (t : ZMod p).val) h
    unfold g at he
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hv m).2,
      ZMod.val_natCast_of_lt (hv m').2] at he
    exact Subtype.ext he
  rw [← Fintype.card_coe,← card_univ]
  apply le_trans _ (IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ) hd)
  apply card_le_card_of_injOn (fun m => g m * c^(r+1))
  · intro m _
    apply mem_filter.mpr
    refine ⟨mem_univ _,Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one,g,ZMod.coe_unitOfCoprime]
    obtain ⟨z,_,hz⟩ := mem_image.mp m.property
    rw [← hz]
    exact value_power c hr z
  · intro m _ m' _ he
    exact hinj (mul_right_cancel he)

end Roots

end BitRace.EF.Criterion.Tuples
