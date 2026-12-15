import RaceSquareEnd

/-! 任意次数的整系数平方恒等式，与相邻互素辅助模数。 -/
namespace BitRace.Square
variable {M f A n : ℕ}

theorem adjacent (mp : 3≤M) (h : ∀ g, g ∣ A → g ≡ 1 [MOD M-1]) : Signs M A := by
  intro g hg dv
  obtain ⟨i,e⟩ := (Nat.modEq_iff_dvd' hg.le).mp (h g dv).symm
  have ip := Nat.pos_of_mul_pos_left (e ▸ (by omega : 0<g-1) : 0<(M-1)*i)
  refine ⟨i,ip,1-(i:ℤ),abs_le.mpr (by omega),?_⟩
  have j := Int.ofNat_inj.mpr e
  push_cast [Nat.cast_sub hg.le,Nat.cast_sub (by omega : 1≤M)] at j
  linarith

theorem identity {R : Type*} [CommRing R] (s t u L F : R) :
    (L*(u+s*t+2*t*u*F))^2-4*(t*u*L^2)*((1+t*F)*(s+u*F))=
      (L*(u-s*t))^2 := by ring

/-- 高位卷积的两个端点单独拿出。低于当前下标的项乘到零。 -/
theorem high (q : ℕ → ℤ) (D : ℤ) (k j : ℕ) (lo : j<k)
    (lead : q k=2*D) (zero : ∀ i, k < i → q i=0) :
    ∑ i ∈ Finset.range (k+j+1), q i*q (k+j-i) =
      4*D*q j+∑ i ∈ Finset.Ioo j k, q i*q (k+j-i) := by
  let w := fun i => q i*q (k+j-i)
  have eq : ∑ i ∈ Finset.range (k+j+1), w i = ∑ i ∈ Finset.Icc j k, w i := by
    symm
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_Icc,Finset.mem_range] at *;omega
    intro i _ hi
    simp only [Finset.mem_Icc] at hi
    by_cases h : k < i
    · simp [w,zero i h]
    simp [w,zero (k+j-i) (by omega)]
  have dec : Finset.Icc j k=insert j (insert k (Finset.Ioo j k)) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ioo]
    omega
  change ∑ i ∈ Finset.range (k+j+1), w i = 4*D*q j+∑ i ∈ Finset.Ioo j k, w i
  rw [eq,dec,Finset.sum_insert (by simp [lo.ne]),Finset.sum_insert (by simp)]
  simp only [w,lead,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  ring

theorem exactStep {p r D v : ℤ} (d : 0<D) (step : 4*D*p=4*D*v+r) :
    r%(4*D)=0 ∧ v=p-r/(4*D) := by
  have e : r=4*D*(p-v) := by linarith
  rw [e,Int.mul_emod_right,Int.mul_ediv_cancel_left _ (by positivity : 4*D≠0)]
  exact ⟨rfl,by ring⟩

end BitRace.Square
