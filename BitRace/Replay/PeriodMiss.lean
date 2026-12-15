import BitRace.Replay.PeriodBound
import BitRace.Replay.SameGap

/-! 对所有几何和型输入，排除在前驱上提取足够大的单一小奇素数幂。小素数可以随位数增加。 -/

namespace BitRace.Frame.Factor.Half.Period
variable {n b h t q u k r L D : ℕ}

theorem small_square (hq : q.Prime) (pn : 1<n)
    (short : q^count n q < 2^u) (bits : 3*u+2 ≤ 2*n.size) :
    root n q ≤ rest n q := by
  have sz : 0<n.size := Nat.lt_size.mpr (by simpa using pn.le)
  have lim := Nat.lt_size.mp (show n.size-1<n.size by omega)
  obtain ⟨eq,_,pg⟩ := square hq pn
  by_contra! miss
  have lt : n ≤ (root n q)^3 := by
    have g := Nat.mul_lt_mul_of_pos_left miss (pow_pos pg 2)
    rw [← eq,← pow_succ] at g
    change n-1<(root n q)^3 at g
    omega
  have hi : (root n q)^2 < 2^u := by
    rw [root,← pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos (by omega)) short
  have bad : n^2< n^2 := calc
    _ ≤ ((root n q)^3)^2 := Nat.pow_le_pow_left lt _
    _ = ((root n q)^2)^3 := by ring
    _ < (2^u)^3 := Nat.pow_lt_pow_left hi (by decide)
    _ ≤ (2^(n.size-1))^2 := by
      rw [←pow_mul,←pow_mul]
      apply Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      omega
    _ ≤ n^2 := Nat.pow_le_pow_left lim _
  exact bad.false

theorem misses (hq : q.Prime) (odd : Odd q)
    (pn : 1<n) (lo : 0<h) (form : (2^h-1)*n+1=2^t)
    (small : 3*(q-1+n.size.size)+2 ≤ 2*n.size) :
    root n q ≤ rest n q := by
  have pos : 0 < q-1 := by have := hq.two_le;omega
  have loop : q ∣ 2^(q-1)-1 := by
    have e := Nat.ModEq.pow_card_sub_one_eq_one hq (Nat.coprime_two_left.mpr odd)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<(2:ℕ)))).mp e.symm
  have lt := at_shape hq odd pos loop pn lo form
  have big := one_lt_pow₀ (by decide : 1 < (2:ℕ)) pos.ne'
  have dvd : q^((2^(q-1)-1).factorization q) ∣ 2^(q-1)-1 := by
    rw [Nat.factorization_def _ hq]
    exact pow_multiplicity_dvd _ _
  have hle := Nat.le_of_dvd (by omega : 0<2^(q-1)-1) dvd
  apply small_square hq pn _ small
  rw [pow_add]
  exact lt.trans_le (Nat.mul_le_mul (hle.trans (Nat.sub_le _ _)) (Nat.lt_size_self _).le)

theorem no_three (hb : 131072 ≤ n.size) (lo : 0<h) (form : (2^h-1)*n+1=2^t) :
    3^count n 3 < 3*n.size ∧ root n 3 ≤ rest n 3 := by
  have big : 1<n := by
    by_contra! h
    have := (Nat.size_le_size h).trans Nat.size_one.le
    omega
  have lt := at_shape Nat.prime_three (by decide) (by decide : 0<2) (by decide) big lo form
  rw [show (2^2-1:ℕ) = 3 by decide, Nat.prime_three.factorization_self,pow_one] at lt
  have h := SameWord.space hb
  exact ⟨lt,misses Nat.prime_three (by decide) big lo form (by omega)⟩

end BitRace.Frame.Factor.Half.Period
