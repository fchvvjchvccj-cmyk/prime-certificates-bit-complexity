import BitRace.FourthRace

/-! One column of an adjugate controls both the global generator
and the surviving local prime powers. No label is raised to a large
power in the graph predicates below. -/
namespace BitRace.ShortSeeds.Column
open BitRace.Relations Matrix Finset
variable {I : Type} [DecidableEq I] [Fintype I] {G : Type} [CommGroup G]
    {x : I → G} {A : Matrix I I ℤ} {i j : I}

def swapRow (A : Matrix I I ℤ) (i j : I) := A.updateRow i (basis j)

theorem row_value (A : Matrix I I ℤ) (i j : I) :
    (swapRow A i j).det = A.adjugate j i := by
  have eq : basis j = Pi.single j (1:ℤ) := by
    funext k
    by_cases h : k = j
    · subst k;simp [basis]
    · simp [basis,h,Ne.symm h]
  rw [Matrix.adjugate_apply,swapRow,eq]

theorem same_column (A : Matrix I I ℤ) (i j k : I) :
    (swapRow A i j).adjugate k i = A.adjugate k i := by
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply]
  congr 1
  ext s t
  by_cases hs : s = i
  · subst s;simp
  · simp [swapRow,hs]

theorem identity (x : I → G) (B : Matrix I I ℤ) (k : I) :
    x k ^ B.det = ∏ j, eval x (B j) ^ B.adjugate k j := by
  have h : (∑ j, B.adjugate k j • B j) = (fun m => if k = m then B.det else 0) := by
    funext m
    rw [Finset.sum_apply]
    change (B.adjugate * B) k m = _
    rw [Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> simp
  rw [← Relations.single,← h,Relations.sum_rows]
  exact prod_congr rfl fun _ _ => Relations.scale _ _ _

theorem read_column (rows : ∀ t, eval x (A t) = 1) (i j k : I) :
    x k ^ (swapRow A i j).det =
      x j ^ (swapRow A i j).adjugate k i := by
  rw [identity,prod_eq_single i]
  · simp only [swapRow,Matrix.updateRow_self,from_basis]
  · intro t _ ne
    have h : swapRow A i j t = A t := by simp [swapRow,ne]
    rw [h,rows,_root_.one_zpow]
  · simp

theorem generates [Finite G] (rows : ∀ t, eval x (A t) = 1)
    (pivot : Pivot A i (basis j)) (k : I) : ∃ t : ℕ, x j^t = x k := by
  have h := lifts rows pivot k
  rw [from_basis] at h
  exact mem_powers_iff_mem_zpowers.mpr h

theorem survives (rows : ∀ t, eval x (A t) = 1)
    (pivot : Pivot A i (basis j)) {R : ℕ} {k : I}
    (live : x k ≠ 1) (div : R ∣ ((swapRow A i j).adjugate k i).natAbs) :
    ¬ orderOf (x j) ∣ R := by
  intro small
  have one := orderOf_dvd_iff_zpow_eq_one.mp (Int.natCast_dvd.mpr (small.trans div))
  rw [← read_column rows] at one
  have both := Nat.dvd_gcd (order_divides rows k)
    (Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr one))
  change orderOf (x k) ∣ Nat.gcd A.det.natAbs (A.updateRow i (basis j)).det.natAbs at both
  unfold Pivot at pivot
  rw [pivot.gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at both
  exact live both

theorem full_factor {F d D : ℕ} (pos : 0 < D) (dvd : d ∣ D) (part : F ∣ D)
    (esc : ∀ p ∈ F.primeFactors, ¬ d ∣ D/p) : F ∣ d := by
  obtain ⟨c,eq⟩ := dvd
  have nz : F ≠ 0 := by intro z;rw [z,zero_dvd_iff] at part;omega
  have cop : F.Coprime c := by
    by_contra no
    obtain ⟨p,pr,pf,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    apply esc p (Nat.mem_primeFactors.mpr ⟨pr,pf,nz⟩)
    rw [eq, Nat.mul_div_assoc d pc]
    exact dvd_mul_right _ _
  rw [eq] at part
  exact cop.dvd_of_dvd_mul_right part

end BitRace.ShortSeeds.Column
