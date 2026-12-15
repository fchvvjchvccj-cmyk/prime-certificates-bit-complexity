import Conjectures.PrimeCertificates.UniformPairResearch.SelectModulus
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Criterion

namespace UniformPair.Single

open Polynomial Finset

variable {F : Type} [Field F] {n u p r a k : ℕ}

/-- 由 n = u*p 消去一次 Frobenius。这里不要求余因子与 p 互素。 -/
theorem good_cofactor [Fact p.Prime] [CharP F p] (e : u*p = n) (hc : Congruence n r a) :
    Good F r a u := by
  intro z hz
  apply frobenius_inj F p
  change ((z-a)^u)^p = (z^u-a)^p
  rw [← pow_mul, good_prime (p := p) (r := r) (z^u) (by rw [pow_right_comm, hz, one_pow]),
    ← pow_mul, e]
  exact reduced (e ▸ dvd_mul_left p u) hc z hz

/-- 用有限网格记录所有需要的插值点。对角线包含 n 的幂。 -/
def points (u p r : ℕ) := (univ : Finset (Grid r)).image (fun x => exponent u p x % r)

theorem point_bounds (e : u*p = n) (hr : 0 < r)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) :
    n.size^2 < (points u p r).card ∧ (points u p r).card ≤ r := by
  have lo := long_size hr h cop
  let f (i : Fin (n.size^2+1)) := n^i.val % r
  have sub : univ.image f ⊆ points u p r := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(i.castLE lo,i.castLE lo),mem_univ _,?_⟩
    change u^i.val * p^i.val % r = n^i.val % r
    rw [← mul_pow, e]
  have lower := card_le_card sub
  rw [card_image_of_injective _ (distinct h cop),card_univ,Fintype.card_fin] at lower
  refine ⟨lower,?_⟩
  apply le_trans _ (card_range r).le
  apply card_le_card
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hr)

/-- 比插值点更多的格点给出一次碰撞。 -/
theorem collide (hk : k+1 ≤ r) (gt : (points u p r).card < (k+1)*(k+1)) :
    ∃ x y : Grid (k+1), x ≠ y ∧ exponent u p x ≡ exponent u p y [MOD r] := by
  by_contra! bad
  let f : Grid (k+1) → ↥(points u p r) := fun x =>
    ⟨exponent u p x % r, mem_image.mpr ⟨(x.1.castLE hk,x.2.castLE hk),mem_univ _,rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y he
    by_contra ne
    exact bad x y ne (congrArg Subtype.val he)
  apply gt.not_ge
  simpa only [Grid,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    using Fintype.card_le_of_injective f hi

theorem balanced_bound (hn : 2 ≤ n) (e : u*p = n) (hk : 0 < k) (x : Grid (k+1)) :
    exponent u p x < 2^(n.size*k) := by
  have hu : 0 < u := Nat.pos_of_mul_pos_right (e.symm ▸ (show 0 < n by omega))
  have hp : 0 < p := Nat.pos_of_mul_pos_left (e.symm ▸ (show 0 < n by omega))
  calc
    _ ≤ u^k*p^k := Nat.mul_le_mul
      (Nat.pow_le_pow_right hu (Nat.le_of_lt_succ x.1.isLt))
      (Nat.pow_le_pow_right hp (Nat.le_of_lt_succ x.2.isLt))
    _ = n^k := by rw [← mul_pow, e]
    _ < _ := by rw [pow_mul]; exact Nat.pow_lt_pow_left (Nat.size_le.mp le_rfl) hk.ne'

theorem degree_room {b t : ℕ} (h : b^2 < t) : b*t.sqrt < t := by
  have le : b ≤ t.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact h.le)
  rcases le.eq_or_lt with eq|lt
  · rw [← eq, ← sq]
    exact h
  · exact (Nat.mul_lt_mul_of_pos_right lt (by omega)).trans_le (Nat.sqrt_le t)

/-- 把子集对应的多项式在全部不同余数处插值，无需知道它们形成的群。 -/
theorem values_injective [Fact p.Prime] [CharP F p] {m : ℕ}
    (hr : 0 < r) (hrp : r < p) (hm : m < (points u p r).card)
    (hu : (points u p r).card ≤ r) (good : ∀ i < m, Good F r i u)
    {z : F} (hz : IsPrimitiveRoot z r) :
    Function.Injective (fun s : ↥(range m).powerset => value z s.val) := by
  intro s t eq
  have small (v : ↥(range m).powerset) (i : ℕ) (hi : i ∈ v.val) : i < m :=
    mem_range.mp (mem_powerset.mp v.property hi)
  have deg (v : ↥(range m).powerset) :
      (factors F v.val).natDegree < Fintype.card ↥(points u p r) := by
    rw [Fintype.card_coe]
    apply lt_of_le_of_lt ((factors_degree _).trans (card_le_card (mem_powerset.mp v.property)))
    rwa [card_range]
  let f : ↥(points u p r) → F := fun x => z^x.val
  have hi : Function.Injective f := by
    have lt (x : ↥(points u p r)) : x.val < r := by
      obtain ⟨w,_,he⟩ := mem_image.mp x.property
      rw [← he]
      exact Nat.mod_lt _ hr
    exact fun i j he => Subtype.ext (hz.pow_inj (lt i) (lt j) he)
  have ev (v : ↥(range m).powerset) (w : Grid r) :
      (factors F v.val).eval (z ^ exponent u p w) = value z v.val ^ exponent u p w :=
    factors_eval hz.pow_eq_one fun i h =>
      ((good i (small v i h)).pow _).mul (good_prime.pow _)
  have ep : factors F s.val = factors F t.val := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi _ (max_lt (deg s) (deg t))
    intro x
    obtain ⟨w,_,he⟩ := mem_image.mp x.property
    have ef : f x = z ^ exponent u p w := (primitive_eq hr hz).mpr
      (by rw [← he]; exact Nat.mod_mod _ _)
    change value z s.val = value z t.val at eq
    rw [ef, ev, ev, eq]
  have lt (v : ↥(range m).powerset) (i : ℕ) (hi : i ∈ v.val) : i < p :=
    (small v i hi).trans (by omega)
  apply Subtype.ext
  ext i
  by_cases h : i < p
  · rw [← factors_root (F := F) h (lt s), ← factors_root (F := F) h (lt t), ep]
  · exact iff_of_false (fun hi => h (lt s _ hi)) (fun hi => h (lt t _ hi))

end UniformPair.Single
