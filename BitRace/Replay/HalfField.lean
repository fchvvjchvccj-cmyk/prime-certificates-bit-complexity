import BitRace.ShiftRace

/-! Compressed coordinates. One integer for each auxiliary
coset determines all nonconstant coefficients. The constant
coefficient is forced by evaluation at 1. -/
namespace BitRace.PowerClass.Shift.Short
open Finset Polynomial
variable {n h : ℕ} [NeZero h] {G : Type} [CommGroup G]
    {K : Type} [Field K] {z : K}

abbrev U (h : ℕ) := (ZMod h)ˣ
noncomputable def slot (x : U h) : ℕ := (x : ZMod h).val

noncomputable def vec (h : ℕ) [NeZero h] (w : U h → ZMod n) : (ZMod n)[X] :=
  ∑ x : U h, (C (w x) * X^(slot x) - C (w x))

theorem degree (hi : 1 < h) (w : U h → ZMod n) : (vec h w).natDegree < h := by
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_C_mul_X_pow_le _ _).trans ?_) (by simp)
  have b : slot x < h := ZMod.val_lt _
  omega

theorem get [Fact h.Prime] (w : U h → ZMod n) (u : U h) :
    (vec h w).coeff (slot u) = w u := by
  have nz : slot u ≠ 0 := (ZMod.val_ne_zero _).mpr u.ne_zero
  rw [vec,finsetSum_coeff,sum_eq_single u]
  · simp [coeff_C,nz]
  · intro x _ diff
    have ne : slot u ≠ slot x := by
      intro eq
      apply diff
      exact Units.ext (ZMod.val_injective _ eq.symm)
    simp [coeff_C,ne,nz]
  · simp

theorem slot_mul (x y : U h) : slot x * slot y ≡ slot (x*y) [MOD h] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [slot,Nat.cast_mul,ZMod.natCast_zmod_val,Units.val_mul]

theorem vanish (φ : ZMod n →+* K) (w : U h → ZMod n) :
    ((vec h w).map φ).eval 1=0 := by
  simp [vec,Polynomial.map_sum,eval_finsetSum]

theorem invariant (π : U h →* G) (c : G → ZMod n) (φ : ZMod n →+* K)
    (hz : z^h=1) {v : U h} (one : π v=1) :
    ((vec h (c ∘ π)).map φ).eval (z^(slot v)) = ((vec h (c ∘ π)).map φ).eval z := by
  simp only [vec,Polynomial.map_sum,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,eval_sub,Function.comp_apply]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro x
  change _ = φ (c (π (v*x)))*z^slot (v*x) - φ (c (π (v*x)))
  rw [map_mul π,one,one_mul,← pow_mul,same hz (slot_mul v x)]

theorem shift (π : U h →* G) (c : G → ZMod n) (φ : ZMod n →+* K)
    (hz : z^h=1) {u v : U h} (eq : π u=π v) :
    ((vec h (c ∘ π)).map φ).eval (z^slot u) = ((vec h (c ∘ π)).map φ).eval (z^slot v) := by
  have one : π (u/v)=1 := by rw [_root_.map_div,eq,div_self']
  have root : (z^slot v)^h=1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  have e := invariant π c φ root one
  rw [← pow_mul,same hz (slot_mul v (u/v)),mul_comm v (u/v),div_mul_cancel] at e
  exact e

end BitRace.PowerClass.Shift.Short


/-! Integer coefficients by a finite collision. Vanishing
constraints are imposed once per selected coset, over Z/nZ. -/
namespace BitRace.PowerClass.Shift.Short
open Finset Polynomial
variable {n h B : ℕ} [NeZero h] {G : Type} [CommGroup G]
    {K : Type} [Field K] {z : K}

theorem keep (π : U h →* G) (cp : n.Coprime h) (unit : π (ZMod.unitOfCoprime n cp) = 1)
    (c : G → ZMod n) (φ : ZMod n →+* K) (hz : z^h=1) :
    ((vec h (c ∘ π)).map φ).eval (z^n) = ((vec h (c ∘ π)).map φ).eval z := by
  have key : slot (ZMod.unitOfCoprime n cp) = n%h := by
    rw [slot,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  have ok := invariant π c φ hz unit
  rwa [key,fold hz n] at ok

theorem as_nat [Fact n.Prime] [CharP K n] (π : U h →* G) (cp : n.Coprime h)
    (unit : π (ZMod.unitOfCoprime n cp) = 1) (c : G → ZMod n) (φ : ZMod n →+* K)
    (hz : z^h=1) : ∃ r : Fin n, ((vec h (c ∘ π)).map φ).eval z = (r.val:K) := by
  have eq := keep π cp unit c φ hz
  rw [stable φ _ _] at eq
  obtain ⟨k,le,e⟩ := Scalar.fixed eq
  exact ⟨⟨k,le⟩,e⟩

theorem linear (π : U h →* G) (r s : G → ZMod n) :
    vec h ((r-s) ∘ π) = vec h (r ∘ π) - vec h (s ∘ π) := by
  rw [vec,vec,vec,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  ring

noncomputable def letters (n : ℕ) (u : G → Fin B) (x : G) : ZMod n := (u x).val
noncomputable def codes (n : ℕ) (w : G → ℤ) (x : G) : ZMod n := w x

theorem meet [Finite G] [Fact n.Prime] [CharP K n] (π : U h →* G)
    (onto : Function.Surjective π) (cp : n.Coprime h)
    (unit : π (ZMod.unitOfCoprime n cp)=1) (φ : ZMod n →+* K) (hz : z^h=1)
    (T : Finset G) (room : n^T.card < B^Nat.card G) (small : B ≤ n) :
    ∃ w : G → ℤ, (∀ i, (w i).natAbs < B) ∧ (∃ i, codes n w i ≠ 0) ∧
      ∀ u : U h, π u ∈ T → ((vec h (codes n w ∘ π)).map φ).eval (z^slot u) = 0 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  choose rep pick using onto
  have value (r : G → Fin B) (i : T) :
      ∃ a : Fin n, ((vec h (letters n r ∘ π)).map φ).eval (z^slot (rep i.val)) = (a.val:K) :=
    as_nat π cp unit (letters n r) φ (by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow])
  choose tag exactTag using value
  have cap : Fintype.card (T → Fin n) < Fintype.card (G → Fin B) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    rwa [Nat.card_eq_fintype_card] at room
  obtain ⟨r,s,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt tag cap
  let w (i : G) : ℤ := (r i).val - (s i).val
  have diff : codes n w = letters n r - letters n s := by
    funext i
    simp [codes,letters,w]
  refine ⟨w,?_,?_,?_⟩
  · intro i
    have a := (r i).isLt
    have b := (s i).isLt
    unfold w
    omega
  · rw [diff]
    by_contra! none
    apply ne
    funext i
    have same : ((r i).val:ZMod n)=((s i).val:ZMod n) := sub_eq_zero.mp (none i)
    exact Fin.ext ((ZMod.natCast_eq_natCast_iff _ _ _).mp same |>.eq_of_lt_of_lt
      ((r i).isLt.trans_le small) ((s i).isLt.trans_le small))
  · intro u hu
    let i : T := ⟨π u,hu⟩
    have e : π u=π (rep i.val) := (pick i.val).symm
    rw [shift π (codes n w) φ hz e,diff,linear,Polynomial.map_sub,eval_sub,
      exactTag r i,exactTag s i,eq,sub_self]

end BitRace.PowerClass.Shift.Short
