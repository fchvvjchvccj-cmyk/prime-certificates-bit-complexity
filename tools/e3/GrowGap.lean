import tools.e3.DuoBases

/-! 把等差数列试除转为 Jacobsthal 型区间。外部界始终作为显式参数。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}

def Gap (k length : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → u ≤ 4^k → u.primeFactors.card ≤ k →
    ∀ y : ℕ, ∃ j : ℕ, j < length ∧ (y+j).Coprime u

theorem elementary (p : ℕ) : Gap p (4^p) := by
  intro u hu le _ y
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right y hu)
  have eq : y+(z+1) = y*u+1 := by omega
  refine ⟨(z+1)%u,(Nat.mod_lt _ hu).trans_le le,?_⟩
  have h := (Nat.mod_modEq (z+1) u).add_left y
  rw [eq] at h
  exact h.gcd_eq.trans (((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left u y)).add_right 1).gcd_eq.trans
    (Nat.coprime_one_left u))

/-- 只为斜率可逆的素数安排禁位。余下的素数必须逐项证明安全。 -/
theorem avoid (h : Gap p L) (a d : ℕ)
    (safe : ∀ q < p, Nat.Prime q → q ∣ d → ¬ q ∣ a) :
    ∃ j < L, ∀ q < p, Nat.Prime q → ¬ q ∣ a+d*j := by
  let S := (Finset.range p).filter fun q => Nat.Prime q ∧ ¬ q ∣ d
  let u := ∏ q ∈ S, q
  have prime : ∀ q ∈ S, Nat.Prime q := fun _ hq => (Finset.mem_filter.mp hq).2.1
  have hu : 0 < u := Finset.prod_pos fun q hq => (prime q hq).pos
  have size : u.primeFactors.card ≤ p := by
    rw [show u.primeFactors = S from Nat.primeFactors_prod prime]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have le : u ≤ 4^p := by
    apply le_trans _ (primorial_le_four_pow p)
    apply Nat.le_of_dvd (primorial_pos _)
    apply Finset.prod_dvd_prod_of_subset
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)),prime q hq⟩
  have cp : d.Coprime u := Nat.Coprime.prod_right fun q hq =>
    ((prime q hq).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hq).2.2).symm
  obtain ⟨y,hy⟩ := solve cp hu a
  obtain ⟨j,lt,hj⟩ := h u hu le size y
  refine ⟨j,lt,?_⟩
  intro q l hq dv
  by_cases bad : q ∣ d
  · exact safe q l hq bad ((Nat.dvd_add_left (bad.trans (dvd_mul_right d j))).mp dv)
  have qu : q ∣ u := Finset.dvd_prod_of_mem id
    (show q ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,hq,bad⟩)
  have eq : (y+j)*d ≡ a+d*j [MOD u] := by rw [add_mul,mul_comm j];exact hy.add_right _
  exact hq.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left qu (hj.mul_left cp).symm) ((eq.dvd_iff qu).mpr dv)

end BitRace.Replay.Composite.DuoStop.Growing
