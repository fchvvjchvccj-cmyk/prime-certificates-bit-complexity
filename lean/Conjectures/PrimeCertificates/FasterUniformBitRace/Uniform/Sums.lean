import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Arithmetic

namespace UniformPair.Flow

open Finset

variable {I : Type} {B : I → ℕ} {G : I → Store} {f g : I → ℕ}

theorem Unary.sub (a : Unary B G f) (b : Unary B G g) : Unary B G (fun i => f i - g i) := by
  apply (Can.drop a b).eq
  intro i
  simp [marks]

theorem sum_size (f : ℕ → ℕ) (n m : ℕ) (h : ∀ j < n, (f j).size ≤ m) :
    (∑ j ∈ range n, f j).size ≤ n * (m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul]
    have k := ih (fun j hj => h j (by omega))
    have l := h n (by omega)
    exact (size_sum _ _).trans (by omega)

/-- 用同一段代码求各项，编译出的程序不会随求和项数改变。 -/
theorem sumRange (a : Unary B G f) (F : I → ℕ → ℕ)
    (term : ∀ {J : Type} (e : J → I) (H : J → Store) (k : J → ℕ),
      Extends B G e H → (∀ j, k j < f (e j)) → Unary (fun j => B (e j)) H k →
      Bin (fun j => B (e j)) H (fun j => F (e j) (k j))) :
    Bin B G (fun i => ∑ k ∈ range (f i), F i k) := by
  let e := fun p : Tick I f => p.1
  let k := fun p : Tick I f => p.2.val
  let H := fun p : Tick I f => marks (k p) :: G (e p)
  have he : Extends B G e H := fun h => (h.comp e).under _
  have hk : Unary (fun p => B (e p)) H k :=
    Can.var ((a.bound.comp e).mono (fun p => (marklen _).le.trans p.2.isLt.le))
  obtain ⟨d,hd⟩ := (term e H k he (fun p => p.2.isLt) hk).bound
  let M := fun i => (B i+2)^d
  have hm : Bound B M := ⟨d,fun _ => le_rfl⟩
  have sz (i : I) (j : ℕ) (h : j < f i) : (F i j).size ≤ M i := hd ⟨i,j,h⟩
  apply descend (fun i j => ∑ k ∈ range (f i - j), F i k) a
    ((Bin.const 0).congr (by simp)) (a.bound.mul (hm.add (Bound.const 1)))
  · intro i j _
    apply le_trans (sum_size _ _ (M i) (fun k hk => sz i k (by omega)))
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · intro J p L j ext lt count old
    have new := term p L (fun u => f (p u) - (j u + 1)) ext
      (by intro u; have := lt u; omega) ((ext.un a).sub (count.add (Unary.const 1)))
    apply (old.add new).congr
    intro u
    rw [← sum_range_succ, show f (p u) - (j u + 1) + 1 = f (p u) - j u by have := lt u; omega]

theorem sumFin (a : Unary B G f) (F : (i : I) → Fin (f i) → ℕ)
    (term : ∀ {J : Type} (e : J → I) (H : J → Store) (k : (j : J) → Fin (f (e j))),
      Extends B G e H → Unary (fun j => B (e j)) H (fun j => (k j).val) →
      Bin (fun j => B (e j)) H (fun j => F (e j) (k j))) :
    Bin B G (fun i => ∑ k, F i k) := by
  let val := fun i j => if h : j < f i then F i ⟨j,h⟩ else 0
  have h := sumRange a val (by
    intro J e H k ext lt u
    apply (term e H (fun j => ⟨k j, lt j⟩) ext u).congr
    intro j
    simp [val, lt j])
  apply h.congr
  intro i
  rw [← Fin.sum_univ_eq_sum_range]
  simp [val]

theorem every (a : Unary B G f) (F : I → ℕ → Prop)
    (term : ∀ {J : Type} (e : J → I) (H : J → Store) (k : J → ℕ),
      Extends B G e H → (∀ j, k j < f (e j)) → Unary (fun j => B (e j)) H k →
      ∃ b, Bit (fun j => B (e j)) H b ∧ ∀ j, b j = true ↔ F (e j) (k j)) :
    ∃ b, Bit B G b ∧ ∀ i, b i = true ↔ ∀ j < f i, F i j := by
  classical
  let val := fun i j => if F i j then 0 else 1
  have h := sumRange a val (by
    intro J e H k ext lt u
    obtain ⟨b,hb,h⟩ := term e H k ext lt u
    apply (hb.choose (Bin.const 0) (Bin.const 1)).congr
    intro j
    simp only [h, val])
  refine ⟨_, h.zero, ?_⟩
  intro i
  simp [val]

end UniformPair.Flow
