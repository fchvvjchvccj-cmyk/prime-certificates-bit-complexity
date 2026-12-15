import BitRace.FourthRace

/-! Optional residue coordinates allow the same cyclicity and local
tests without a second determinant or an adjugate. The coordinates
are checked by additive equations, not trusted discrete logarithms. -/
namespace BitRace.ShortSeeds.Coordinates
open BitRace.Relations Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I] {G : Type} [CommGroup G]
    {x : I → G} {A : Matrix I I ℤ} {D : ℕ} {c : I → ℕ} {j : I}

def linear (D : ℕ) (c : I → ℕ) : (I → ℤ) →+ ZMod D where
  toFun v := ∑ i, (v i : ZMod D)*c i
  map_zero' := by simp
  map_add' u v := by simp [add_mul,Finset.sum_add_distrib]

def Aligned (A : Matrix I I ℤ) (D : ℕ) (c : I → ℕ) :=
  ∀ i, linear D c (A i) = 0

theorem at_basis (c : I → ℕ) (D : ℕ) (j : I) :
    linear D c (basis j) = (c j : ZMod D) := by
  change ∑ i, ((basis j i : ℤ):ZMod D)*c i = _
  rw [sum_eq_single j]
  · simp [basis]
  · intro i _ ne
    simp [basis,ne.symm]
  · simp

theorem full [NeZero D] (one : c j = 1) : Function.Surjective (linear D c) := by
  intro z
  refine ⟨(z.val : ℤ) • basis j,?_⟩
  rw [map_zsmul,at_basis,one,Nat.cast_one,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_one]

theorem containment (law : Aligned A D c) :
    (Matrix.toLin' Aᵀ).range.toAddSubgroup ≤ (linear D c).ker := by
  intro v hv
  obtain ⟨w,rfl⟩ := hv
  change linear D c (Aᵀ *ᵥ w) = 0
  have eq : Aᵀ *ᵥ w = ∑ i, w i • A i := by
    funext k
    rw [Finset.sum_apply]
    change (∑ i, A i k * w i) = ∑ i, w i * A i k
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_zsmul,law i,smul_zero]

theorem kernel (nz : A.det ≠ 0) (one : c j = 1) (law : Aligned A A.det.natAbs c) :
    (linear A.det.natAbs c).ker ≤ (Matrix.toLin' Aᵀ).range.toAddSubgroup := by
  let D := A.det.natAbs
  have hn : D ≠ 0 := Int.natAbs_ne_zero.mpr nz
  let : NeZero D := ⟨hn⟩
  have idx : (linear D c).ker.index = D := by
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (full one),
      AddSubgroup.card_top,Nat.card_zmod]
  have r := AddSubgroup.relIndex_mul_index (containment law)
  rw [Gap.index _ (by rwa [det_transpose]),det_transpose,idx] at r
  apply AddSubgroup.relIndex_eq_one.mp
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (r.trans (one_mul D).symm)

theorem coordinates (rows : ∀ t, eval x (A t) = 1) (nz : A.det ≠ 0)
    (one : c j = 1) (law : Aligned A A.det.natAbs c) (k : I) : x j ^ c k = x k := by
  let v : I → ℤ := (c k : ℤ) • basis j + (-1:ℤ) • basis k
  have mem : v ∈ (linear A.det.natAbs c).ker := by
    change linear A.det.natAbs c v = 0
    unfold v
    rw [map_add,map_zsmul,map_zsmul,at_basis,at_basis,one]
    simp
  obtain ⟨w,hw⟩ := kernel nz one law mem
  have proof : eval x v = 1 := by
    apply Relations.linear rows w
    intro i
    rw [← hw,Matrix.toLin'_apply]
    change (∑ j, w j*A j i) = ∑ j, A j i*w j
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [v,Relations.add,Relations.scale,from_basis,zpow_natCast,_root_.zpow_neg_one,
    mul_inv_eq_one] using proof

end BitRace.ShortSeeds.Coordinates
