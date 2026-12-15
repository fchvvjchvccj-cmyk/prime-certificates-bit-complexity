import CubicFixture

/-! 只需编译时排除合数候选，整个固定窗口无须执行试除。 -/
namespace BitRace.CubicGate.Actual.Parts

theorem gap {p j : ℕ} (pp : p.Prime) (pl : p < 57000) (po : p ≡ 1 [MOD 2])
    (jl : j < 3) (h : p ≡ 374^j [MOD 1009]) (e : p ≡ 2^j [MOD 9] ∨ 9 ∣ p+2^j) :
    p=37967 ∨ p=47797 := by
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
  have test : ∀ a ∈ [1,16145,15509,11473,9715,1643], ∀ k ∈ [0,1,2,3],
      a+18162*k=1 ∨ a+18162*k=37967 ∨ a+18162*k=47797 ∨ 57000 ≤ a+18162*k ∨
      ∃ d ∈ [5,7,11,13,17,23,31,37,41,61,71], 1 < d ∧ d < a+18162*k ∧ d ∣ a+18162*k := by
    decide +kernel
  have hh := test r hr (p/18162) (by simp; omega)
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt bound] at eq
  rw [← eq,Nat.mod_add_div] at hh
  rcases hh with t|t|t|t|⟨d,_,dl,du,dv⟩
  · exact False.elim (pp.ne_one t)
  · exact .inl t
  · exact .inr t
  · omega
  rcases pp.eq_one_or_self_of_dvd d dv with eq|eq <;> omega

set_option maxHeartbeats 900000 in
theorem windowPrime {n : ℕ} (np : 1 < n) (lim : n < 2^31) (odd : ¬ 2 ∣ n)
    (nine : n % 9 = 2)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → ∃ j : ℕ, j < 3 ∧
      p ≡ 374^j [MOD 1009] ∧ (p ≡ 2^j [MOD 9] ∨ 9 ∣ p+2^j)) :
    n.Prime := by
  have each (p : ℕ) (pp : p.Prime) (dv : p ∣ n) :
      57000 ≤ p ∨ p = 37967 ∨ p = 47797 := by
    obtain ⟨j,jl,h,e⟩ := all p pp dv
    by_cases pl : p < 57000
    · have no : ¬ 2 ∣ p := fun d => odd (dvd_trans d dv)
      exact .inr (gap pp pl (by unfold Nat.ModEq; omega) jl h e)
    exact .inl (by omega)
  obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have a := each p pp dv
  obtain ⟨u,eu⟩ := dv
  by_cases one : u=1
  · rwa [eu,one,mul_one]
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd one
  have b := each q pq (dvd_trans dq (by rw [eu]; exact dvd_mul_left _ _))
  obtain ⟨t,et⟩ := dq
  rw [et,← mul_assoc] at eu
  have pm : 37967 ≤ p := by omega
  have qm : 37967 ≤ q := by omega
  have low : 37967*37967 ≤ p*q := Nat.mul_le_mul pm qm
  have h : t=1 := by
    have ht : t≠0 := by intro z; rw [z,mul_zero] at eu; omega
    by_contra bad
    have l := Nat.mul_le_mul low (by omega : 2≤t)
    omega
  rw [h,mul_one] at eu
  have ap : p < 57000 := by
    by_contra! big
    have l := Nat.mul_le_mul big qm
    omega
  have aq : q < 57000 := by
    by_contra! big
    have l := Nat.mul_le_mul pm big
    omega
  rcases a.resolve_left (by omega) with rfl|rfl <;>
    rcases b.resolve_left (by omega) with rfl|rfl <;> omega

end BitRace.CubicGate.Actual.Parts
