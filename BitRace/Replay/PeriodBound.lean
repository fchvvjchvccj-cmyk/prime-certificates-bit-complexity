import BitRace.Replay.HalfJob

/-! 二的幂减一与几何和型输入的取因子界。二幂周期只用于证明，无需机器搜索周期。 -/

namespace BitRace.Frame.Factor.Half.Period
variable {n b h t q u k r L D : ℕ}

theorem power (hq : q.Prime) (odd : Odd q) (ht : 0<t)
    (hl : 0<L) (loop : q ∣ 2^L-1) (dvd : q^k ∣ 2^t-1) :
    q^k ≤ q^((2^L-1).factorization q)*t := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have big : 1 < 2^L := one_lt_pow₀ (by decide) hl.ne'
  have nz : ¬q ∣ 2^L := by
    exact hq.coprime_iff_not_dvd.mp ((Nat.coprime_two_left.mpr odd).pow_left L).symm
  have lte := Nat.multiplicity_pow_sub_pow odd big loop nz ht.ne'
  rw [one_pow] at lte
  have all : q^k ∣ (2^L)^t-1 := by
    rw [←pow_mul]
    exact dvd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left t L))
  have hi := (Nat.factorization_le_iff_dvd (by have := hq.pos;positivity)
    (show (2^L)^t-1 ≠ 0 by have := one_lt_pow₀ big ht.ne';omega)).mpr all
  have up := hi q
  rw [Nat.factorization_pow_self hq,Nat.factorization_def _ hq,lte,
    ← Nat.factorization_def _ hq] at up
  apply (Nat.pow_le_pow_right hq.pos up).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd ht (pow_multiplicity_dvd q t))

theorem reduce (pn : 1<n) (lo : 0<h) (form : (2^h-1)*n+1=2^t) :
    ∃ u, 0<u ∧ u<n.size ∧ (2^h-1)*(n-1)=2^h*(2^u-1) := by
  have pos : 1 < 2^h := one_lt_pow₀ (by decide) lo.ne'
  have more := Nat.mul_lt_mul_of_pos_left pn (show 0<2^h-1 by omega)
  have strict : h<t := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le strict.le
  rw [e,pow_add] at form
  have hi : 2^u ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^h by omega)
    have hle := Nat.mul_le_mul_right n pos.le
    rw [one_mul] at hle
    rw [Nat.sub_mul,one_mul] at form
    omega
  refine ⟨u,by omega,Nat.lt_size.mpr hi,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
  omega

theorem at_shape (hq : q.Prime) (odd : Odd q) (hl : 0<L) (loop : q ∣ 2^L-1)
    (pn : 1<n) (lo : 0<h) (form : (2^h-1)*n+1=2^t) :
    q^count n q < q^((2^L-1).factorization q)*n.size := by
  obtain ⟨u,pos,sm,eq⟩ := reduce pn lo form
  have dvd : q^count n q ∣ n-1 := (spec hq pn).1.symm ▸ dvd_mul_right _ (unitPart n q)
  have cop := ((Nat.coprime_two_right.mpr odd).pow_right h).pow_left (count n q)
  have dv : q^count n q ∣ 2^u-1 := by
    apply cop.dvd_of_dvd_mul_left
    rw [←eq]
    exact dvd_mul_of_dvd_right dvd _
  exact (power hq odd pos hl loop dv).trans_lt
    (Nat.mul_lt_mul_of_pos_left sm (pow_pos hq.pos _))

end BitRace.Frame.Factor.Half.Period
