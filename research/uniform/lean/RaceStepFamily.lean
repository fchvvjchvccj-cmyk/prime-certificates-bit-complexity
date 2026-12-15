import RaceFoldVisit

/-! 一族无界素数使现有三个单因子入口同时失败，随机字恢复到 b-1 位。 -/
namespace BitRace.PlusTrace.Step
open Solo

variable {p : ℕ}

theorem retain {m n k : ℕ} (h : k ∣ m) (hc : k.Coprime n) :
    k ∣ m / Nat.gcd m n := by
  apply (hc.of_dvd_right (Nat.gcd_dvd_right m n)).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem blocked (hp : 1031^2 ∣ p-1) : ¬(Solo.head p).q.Prime := by
  have prime : Nat.Prime 1031 := by norm_num
  have co (j : ℕ) (hj : j<1031) : (1031^2).Coprime j.factorial :=
    (prime.coprime_iff_not_dvd.mpr (by rw [prime.dvd_factorial];omega)).pow_left 2
  have h₁ := retain hp (co 32 (by decide))
  have h₂ := retain h₁ (co 1024 (by decide))
  have hh : 1031^2 ∣ (Solo.head p).q := by
    simp only [Solo.head,Cover.suggest]
    split <;> first | exact h₁ | exact h₂
  intro h
  have hh' := h.eq_one_or_self_of_dvd _ hh
  have := h.eq_one_or_self_of_dvd 1031 ((dvd_pow_self _ (by decide : 2≠0)).trans hh)
  omega

set_option maxHeartbeats 800000 in
theorem absent (h4 : p%4=3) (h3 : p%3=2) (hp : ¬(Solo.head p).q.Prime)
    (hb : 36≤p.size) : Solo.select p=none := by
  have hd : admit p (Solo.dyadic p)=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have h := (admit_iff.mp hh).1.divides
    change 2^((p.size+2)/3-1+1) ∣ p-1 at h
    have he : 4 ∣ p-1 :=
      (pow_dvd_pow 2 (show 2≤(p.size+2)/3-1+1 by omega)).trans h
    omega
  have ht : admit p (triadic p)=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have h := (admit_iff.mp hh).1.divides
    change 3^((2*p.size+8)/9-1+1) ∣ p-1 at h
    have he : 3 ∣ p-1 := (dvd_pow_self 3 (Nat.succ_ne_zero ((2*p.size+8)/9-1))).trans h
    omega
  have hl : admit p (Solo.head p)=false :=
    Bool.eq_false_iff.mpr (fun h => hp (admit_iff.mp h).1.prime)
  simp [Solo.select,hd,ht,hl]

theorem fallback (h4 : p%4=3) (h3 : p%3=2) (hp : 1031^2 ∣ p-1)
    (hb : 36≤p.size) : Solo.select p=none := absent h4 h3 (blocked hp) hb

theorem full (hb : 36≤p.size) (h : Solo.select p=none) : Fold.pick p=p.size-1 := by
  simp [Fold.pick,Solo.length,h,max_eq_right (by omega : 1≤p.size-1)]

theorem family (L : ℕ) : ∃ p : ℕ, L<p.size ∧ p.Prime ∧ 1024≤p.size ∧
    Solo.select p=none ∧ Fold.pick p=p.size-1 := by
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (2^(L+1024))
    (by decide : 12*1031^2≠0) (by decide : Nat.Coprime (1+10*1031^2) (12*1031^2))
  have hb := Nat.lt_size.mpr hp.le
  have h4 : p%4=3 := hm.of_dvd (by decide : 4 ∣ 12*1031^2)
  have h3 : p%3=2 := hm.of_dvd (by decide : 3 ∣ 12*1031^2)
  have hd : p ≡ 1 [MOD 1031^2] :=
    (hm.of_dvd (by decide : 1031^2 ∣ 12*1031^2)).trans (by decide)
  have hs := fallback h4 h3 ((Nat.modEq_iff_dvd' pr.one_lt.le).mp hd.symm) (by omega)
  exact ⟨p,by omega,pr,by omega,hs,full (by omega) hs⟩

end BitRace.PlusTrace.Step
