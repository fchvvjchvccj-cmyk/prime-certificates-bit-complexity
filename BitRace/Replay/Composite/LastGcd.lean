import BitRace.Replay.Composite.Sparse

namespace BitRace.Replay.Composite.LastGcd

/-- 新的一般阶路线中，主幂可以通过，而 q=2 对应的 gcd 真正发现因子。
    这里只断言给定 F 的数学路径，未假定能廉价取得完整分解。 -/
theorem family (m b₀ : ℕ) [NeZero m] :
    ∃ n a F : ℕ, b₀ < n.size ∧ n % 2 = 1 ∧ ¬ n.Prime ∧
      ¬ (Screen.join (Screen.wheel m) Sparse.guard).blocks n ∧
      1 < a ∧ a ≤ 2^(3*n.size/4) ∧ n = F*1+1 ∧ n < F^3 ∧
      (∀ j, ¬ Hit F 1 j) ∧ 2 ∈ F.primeFactors ∧
      a^F ≡ 1 [MOD n] ∧ a^(F/2) ≡ a [MOD n] ∧
      1 < a-1 ∧ a-1 < n ∧ a-1 ∣ n ∧ a-1 ∣ a^(F/2)-1 := by
  let t := m*(2^b₀+2)
  have ht : 2^b₀+2 ≤ t := Nat.le_mul_of_pos_left _ (NeZero.pos m)
  have ht₂ : 2 ≤ t := by generalize 2^b₀ = w at ht; omega
  let a := 2*t
  let n := a^2-1
  let F := n-1
  have ha : 4 ≤ a := by unfold a; omega
  have hsq : a^2 = n+1 := by
    unfold n
    have : 0 < a^2 := by positivity
    omega
  have hn : 15 ≤ n := by nlinarith
  have hf : F+1 = n := by unfold F; omega
  have hform : n+1 = 4*t^2 := by rw [← hsq]; unfold a; ring
  have ho : n%2 = 1 := by omega
  have h₁ : 1 < a-1 := by omega
  have h₂ : a-1 < n := by
    have : a < n := by nlinarith
    omega
  have hfac : a-1 ∣ n := by
    refine ⟨a+1,?_⟩
    rw [Nat.sub_mul,one_mul]
    have : a*(a+1) = a^2+a := by ring
    omega
  have hnp : ¬ n.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hfac with h|h <;> omega
  have hcop : n.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpm
    have hpa : p ∣ a := hpm.trans ((dvd_mul_right m (2^b₀+2)).trans (dvd_mul_left t 2))
    have hpd := dvd_pow_self a (by decide : 2 ≠ 0)
    have hpp := hpa.trans hpd
    rw [hsq] at hpp
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpn).mpr hpp)
  have hw : ¬ (Screen.wheel m).blocks n := by
    rw [Screen.wheel_iff ho]
    unfold Screen.Block
    simp [hcop,show n ≠ 1 by omega]
  have hs : ¬ Sparse.guard.blocks n := by
    intro h
    obtain ⟨i,hi,he⟩ := (Sparse.recognize ho).mp (of_decide_eq_true h)
    unfold Late.N at he
    rw [show 3*i = (3*i-2)+2 by omega,pow_add] at he
    omega
  have hl : b₀ < n.size := Nat.lt_size.mpr (by unfold a at h₂; omega)
  have hbit : a ≤ 2^(3*n.size/4) := by
    have hb : 3 < n.size := Nat.lt_size.mpr (by omega)
    have hc : n < 2^n.size := Nat.size_le.mp le_rfl
    have h₂' : a^2 ≤ (2^(3*n.size/4))^2 := by
      rw [← pow_mul]
      exact (hsq.le.trans hc).trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_contra! gt
    exact h₂'.not_gt (Nat.pow_lt_pow_left gt (by decide))
  have hmod : a^2 ≡ 1 [MOD n] := by rw [hsq]; simp [Nat.ModEq]
  have hpow (j : ℕ) : a^(2*j) ≡ 1 [MOD n] := by
    rw [pow_mul]
    simpa using hmod.pow j
  have hhalf : a^(F/2) ≡ a [MOD n] := by
    rw [show F/2 = 2*(F/4)+1 by omega,pow_succ]
    simpa using (hpow (F/4)).mul_right a
  have hd : 2 ∣ F := Nat.dvd_of_mod_eq_zero (by omega)
  have hfinal : a^F ≡ 1 [MOD n] := by
    obtain ⟨j,hj⟩ := hd
    rw [hj]; exact hpow _
  have hg := (hhalf.of_dvd hfac).trans
    ((Nat.modEq_iff_dvd' (show 1 ≤ a by omega)).mpr (dvd_refl _)).symm
  have hc : n < F^3 := by
    have := Nat.pow_le_pow_right (show 0 < F by omega) (by decide : 2 ≤ 3)
    nlinarith
  exact ⟨n,a,F,hl,ho,hnp,fun h => ((Screen.join_iff _ _ _).mp h).elim hw hs,
    by omega,hbit,by omega,hc,by simp [Hit],
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩,hfinal,hhalf,h₁,h₂,hfac,
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hg.symm⟩

end BitRace.Replay.Composite.LastGcd
