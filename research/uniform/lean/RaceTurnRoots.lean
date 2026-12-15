import RaceStepRemain

/-! 以非零乘子对全体底数同时换元。幂映射不需要可逆。 -/
namespace BitRace.PlusTrace.Turn
open Polynomial Finset Step

variable {p : ℕ} [Fact p.Prime]

theorem count {α : Type} (f : α → ZMod p) {d e : ℕ} (h : d<e) {u v : ZMod p} (hu : u≠0) (hv : v≠0)
    (D : Finset (ZMod p)) (S : Finset α) (hi : Set.InjOn f (↑S))
    (hit : ∀ z ∈ S, v*f z^e-u*f z^d ∈ D) : S.card ≤ D.card*e := by
  classical
  let F := fun a : ZMod p => C v*X^e - C u*X^d - C a
  have hd (a : ZMod p) : (F a).natDegree=e := by
    have hl : (C u*X^d).natDegree < (C v*X^e).natDegree := by
      rwa [natDegree_C_mul hu,natDegree_C_mul hv,natDegree_X_pow,natDegree_X_pow]
    have hh := natDegree_sub_eq_left_of_natDegree_lt hl
    rw [natDegree_C_mul hv,natDegree_X_pow] at hh
    unfold F
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,hh];omega),hh]
  have hn (a : ZMod p) : F a ≠ 0 := by
    intro he
    have := hd a
    rw [he,natDegree_zero] at this
    omega
  let R := fun a => (F a).roots.toFinset
  have hm : Set.MapsTo f (↑S) (↑(D.biUnion R)) := by
    intro z hz
    refine mem_biUnion.mpr ⟨_,hit z hz,Multiset.mem_toFinset.mpr ((mem_roots (hn _)).mpr ?_)⟩
    simp [IsRoot,F]
  apply (card_le_card_of_injOn _ hm hi).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ D, e := sum_le_sum fun a _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd a).le)
    _ = _ := by rw [sum_const,smul_eq_mul]


theorem countBoth {α : Type} (f : α → ZMod p) {d e B : ℕ}
    (h : d≠e) (hd : d≤B) (he : e≤B) {u v : ZMod p} (hu : u≠0) (hv : v≠0)
    (D : Finset (ZMod p)) (S : Finset α) (hi : Set.InjOn f (↑S))
    (hit : ∀ z ∈ S, v*f z^e-u*f z^d ∈ D) : S.card ≤ D.card*B := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact (count f hl hu hv D S hi hit).trans (Nat.mul_le_mul_left _ he)
  have hx : ∀ z ∈ S, u*f z^d-v*f z^e ∈ D.image Neg.neg := by
    intro z hz
    exact mem_image.mpr ⟨_,hit z hz,neg_sub _ _⟩
  exact (count f hl hv hu _ S hi hx).trans (Nat.mul_le_mul card_image_le hd)

theorem changeVar {K d r : ℕ} {x y : ZMod p} (hy : y≠0)
    (h : p-1 ∣ K*d+r) : (x*y^K)^d*y^r=x^d := by
  obtain ⟨m,hm⟩ := h
  rw [mul_pow,←pow_mul,mul_assoc,←pow_add,hm,pow_mul,ZMod.pow_card_sub_one_eq_one hy,one_pow,mul_one]

theorem rotated {d e K r s B : ℕ} (hr : p-1 ∣ K*d+r) (hs : p-1 ∣ K*e+s)
    (hne : r≠s) (ha : r≤B) (hb : s≤B) {u v : ZMod p} (hu : u≠0) (hv : v≠0)
    (D : Finset (ZMod p)) (S : Finset Bits) (hi : Set.InjOn (base p) (↑S))
    (hn : ∀ z ∈ S, base p z ≠ 0)
    (hit : ∀ z ∈ S, v*base p z^e-u*base p z^d ∈ D) : S.card ≤ D.card*B := by
  classical
  let U := univ.erase (0:ZMod p)
  have pos : 0<U.card := card_pos.mpr ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  let F := fun w : Bits × ZMod p => base p w.1 * w.2^K
  let T := S ×ˢ U
  have sub : T.image F ⊆ U := by
    intro x hx
    obtain ⟨⟨z,y⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,hy⟩ := mem_product.mp h
    exact mem_erase.mpr ⟨mul_ne_zero (hn z hz) (pow_ne_zero K (mem_erase.mp hy).1),mem_univ _⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [←card_product]
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card sub))
  apply card_le_mul_card_image
  intro x hx
  have nz := (mem_erase.mp (sub hx)).1
  apply countBoth Prod.snd hne ha hb (mul_ne_zero hu (pow_ne_zero d nz))
    (mul_ne_zero hv (pow_ne_zero e nz)) D
  · rintro ⟨z,y⟩ hz ⟨w,t⟩ hw eq
    change y=t at eq
    subst t
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hy := (mem_erase.mp (mem_product.mp hz).2).1
    have h : base p z*y^K=base p w*y^K := hz'.trans hw'.symm
    exact Prod.ext (hi (mem_product.mp hz).1 (mem_product.mp hw).1
      (mul_right_cancel₀ (pow_ne_zero K hy) h)) rfl
  · rintro ⟨z,y⟩ hz
    obtain ⟨h,eq⟩ := mem_filter.mp hz
    obtain ⟨hzs,hy⟩ := mem_product.mp h
    have hny := (mem_erase.mp hy).1
    change base p z*y^K=x at eq
    subst x
    simp only [mul_assoc,changeVar hny hr,changeVar hny hs]
    exact hit z hzs

end BitRace.PlusTrace.Turn
