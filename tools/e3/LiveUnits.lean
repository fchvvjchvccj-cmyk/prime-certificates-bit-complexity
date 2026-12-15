import tools.e3.LiveReuse

/-! 即使先拦下所有非单位字，可达的费马失败仍不受位长限制。
    本族有固定小因子，额外的轮筛会拦下它。 -/
namespace BitRace.Replay.Composite.LiveReuse

open BitRace.Marked.MontGuard

private theorem lifts {a n : ℕ} (hn : n%10 = 3) (h : a ≡ 2 [MOD 11]) :
    a^(n-1)%11 = 4 := by
  have h10 : (2:ℕ)^10 ≡ 1 [MOD 11] := by decide
  have he : a^(n-1) ≡ 4 [MOD 11] := by
    apply (h.pow _).trans
    rw [show n-1 = 10*(n/10)+2 by omega,pow_add,pow_mul]
    simpa using (h10.pow (n/10)).mul_right 4
  exact he

theorem units (m b : ℕ) (hm : 131072 ≤ m) :
    ∃ n z, b < n.size ∧ ¬ n.Prime ∧ Bad m n z ∧
      (Marked.base z).Coprime n ∧ (value n z).Coprime n ∧
      ∀ auth tail, ShortOrder.Prefix.Reuse.test auth n (value n z) (requests tail n) =
        ⟨false,[(n-1)/2],[],none⟩ := by
  let k := m+b+3
  let n := 13*11^k
  have hb : m+b < n.size := by
    apply Nat.lt_size.mpr
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+b ≤ k by unfold k; omega)
    exact (ht.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 11) _)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have ho : Odd n := (by decide : Odd (13:ℕ)).mul ((by decide : Odd (11:ℕ)).pow)
  have he : 17303 ∣ n := Nat.mul_dvd_mul_left 13 (pow_dvd_pow 11 (by unfold k; omega : 3 ≤ k))
  have hw : 1*17303 ≤ 2^(WordScan.width n.size) :=
    le_trans (by decide : 1*17303 ≤ 2^15)
      (Nat.pow_le_pow_right (by decide) (by unfold WordScan.width; omega))
  obtain ⟨y,hy,ht,_,hr⟩ := MarkedCRT.choose (by decide) (by decide) (by decide) hw (radix n)
  obtain ⟨z,hz,hzy⟩ := encode hy ht
  have hx : Marked.base z = 8*y+3 := by rw [Marked.base,hzy]
  rw [← hx] at hr
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos cr
  have live : Dispatch.reached 16384 m n z :=
    ⟨by omega,ho,hz,decide_eq_false (MarkedCRT.escapes he (by decide) cr hr ha)⟩
  have hv : value n z ≡ 2 [MOD 17303] :=
    Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.of_dvd_right he cr).symm.gcd_eq_one
      ((ha.of_dvd he).symm.trans hr)
  have h11 := hv.of_dvd (by decide : 11 ∣ 17303)
  have hn : n%10 = 3 := by
    have h := (show (11:ℕ) ≡ 1 [MOD 10] by decide).pow k
    rw [one_pow] at h
    exact h.mul_left 13
  have bad := by_factor hm live ((by decide : 11 ∣ 17303).trans he) (by decide)
    (by rw [lifts hn h11]; decide)
  have cop : (value n z).Coprime n := by
    have h13 := hv.of_dvd (by decide : 13 ∣ 17303)
    rw [Nat.ModEq] at h11 h13
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (by omega)).symm,
      ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr (by omega)).symm.pow_right _⟩
  have raw : (Marked.base z).Coprime n := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec n (Marked.base z)]
    rw [Nat.ModEq] at ha
    rw [ha,← Nat.gcd_rec,Nat.gcd_comm]
    exact (cop.mul_left cr).gcd_eq_one
  exact ⟨n,z,by omega,composite bad,bad,raw,cop,half bad hm⟩

end BitRace.Replay.Composite.LiveReuse
