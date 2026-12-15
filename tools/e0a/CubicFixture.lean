import CubicNine

namespace BitRace.CubicGate.Actual.Parts
variable {K : Type*} [Field K] {x y z : K}

theorem directLeaf (h : x^8=y^27) (g : y^8=z^27) (f : z^8=x^27) (ne : x≠y)
    {n j p : ℕ} (rn : n ≡ 374 [MOD 1009])
    (fr : (j=0 ∧ (x/y)^p=x/y) ∨ (j=1 ∧ (x/y)^p=y/z) ∨ (j=2 ∧ (x/y)^p=z/x)) :
    p ≡ n^j [MOD 1009] := by
  have hx : x≠0 := by
    intro e
    rw [e] at h
    by_cases ey : y=0
    · exact ne (e.trans ey.symm)
    exact pow_ne_zero 27 ey (by simpa using h.symm)
  have hy : y≠0 := by intro e; rw [e] at h; simp [hx] at h
  have hz : z≠0 := by intro e; rw [e] at g; simp [hy] at g
  have rel : 8 ≡ 27*n [MOD 1009] := Nat.ModEq.trans (by decide : 8 ≡ 27*374 [MOD 1009])
    (rn.symm.mul_left _)
  obtain ⟨gt,dv,e,_⟩ := localPower (a:=x/y) (b:=y/z) (c:=z/x) (by field_simp)
    (by rw [div_pow,div_pow,h,g]) (by rw [div_pow,div_pow,g,f])
    (by rw [div_pow,div_pow,f,h]) (by decide) (by decide) rel (fun eq => ne ((div_eq_one_iff_eq hy).mp eq)) j fr
  · have eq := ((by decide +kernel : Nat.Prime 1009).eq_one_or_self_of_dvd _ dv).resolve_left (by omega)
    rwa [eq] at e



theorem fixture (all : ∀ p : ℕ, p.Prime → p ∣ 2100014921 → ∃ j : ℕ, j < 3 ∧
    p ≡ 2100014921^j [MOD 1009] ∧ (p ≡ 2^j [MOD 9] ∨ 9 ∣ p+2^j)) :
    Nat.Prime 2100014921 := by
  by_contra np
  obtain ⟨p,pp,dv,lim⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ 2100014921 ∧ p^2 ≤ 2100014921 :=
    ⟨_,Nat.minFac_prime (by decide),Nat.minFac_dvd _,Nat.minFac_sq_le_self (by decide) np⟩
  have pl : p ≤ 45825 := by nlinarith
  have po : p ≡ 1 [MOD 2] := by
    have no : ¬ 2 ∣ p := fun d => (by decide : ¬ 2 ∣ 2100014921) (dvd_trans d dv)
    unfold Nat.ModEq
    omega
  obtain ⟨j,jl,h,e⟩ := all p pp dv
  let R := [1,16145,15509,11473,9715,1643]
  have lift (r : ℕ) (a : p ≡ r [MOD 1009]) (b : p ≡ r [MOD 9]) (c : 1 ≡ r [MOD 2]) :
      p ≡ r [MOD 18162] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1009 (9*2))).mp
      ⟨a,(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 2)).mp ⟨b,po.trans c⟩⟩
  have ex : ∃ r ∈ R, p ≡ r [MOD 18162] := by
    interval_cases j <;> rcases e with e|e
    · exact ⟨1,by simp [R],lift _ (h.trans (by decide)) (e.trans (by decide)) (by decide)⟩
    · exact ⟨16145,by simp [R],lift _ (h.trans (by decide)) (by unfold Nat.ModEq; omega) (by decide)⟩
    · exact ⟨15509,by simp [R],lift _ (h.trans (by decide)) (e.trans (by decide)) (by decide)⟩
    · exact ⟨11473,by simp [R],lift _ (h.trans (by decide)) (by unfold Nat.ModEq; omega) (by decide)⟩
    · exact ⟨9715,by simp [R],lift _ (h.trans (by decide)) (e.trans (by decide)) (by decide)⟩
    · exact ⟨1643,by simp [R],lift _ (h.trans (by decide)) (by unfold Nat.ModEq; omega) (by decide)⟩
  obtain ⟨r,hr,eq⟩ := ex
  have bound : r < 18162 := by simp [R] at hr; omega
  have test : ∀ a ∈ [1,16145,15509,11473,9715,1643], ∀ k ∈ [0,1,2],
      a+18162*k=1 ∨ ¬ a+18162*k ∣ (2100014921:ℕ) := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
    decide
  have hh := test r hr (p/18162) (by simp; omega)
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt bound] at eq
  rw [← eq,Nat.mod_add_div] at hh
  exact (hh.resolve_left pp.ne_one) dv

end BitRace.CubicGate.Actual.Parts
