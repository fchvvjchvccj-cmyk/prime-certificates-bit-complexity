import BitRace.Replay.Composite.Reach

/-! 固定阶参数与实际剥除的短字路径。 -/
namespace BitRace.Replay.Composite.ShortWord

open BitRace.EF.Criterion

def width (b : ℕ) := 1 + 3*b/8

variable {n a m : ℕ}

/-- 三次临界值以内的正底数可由短字选择。 -/
theorem fits (ha : 0 < a) (hc : a^3 ≤ n+1) : ∃ i < 2^width n.size, a = 1+i := by
  have hn : n < 2^n.size := Nat.size_le.mp le_rfl
  have hb : n.size ≤ width n.size * 3 := by unfold width; omega
  have hl : a^3 ≤ (2^width n.size)^3 := by
    rw [← pow_mul]
    exact (hc.trans hn).trans (Nat.pow_le_pow_right (by decide) hb)
  have : a ≤ 2^width n.size := le_of_not_gt fun h => hl.not_gt (Nat.pow_lt_pow_left h (by decide))
  exact ⟨a-1,by omega,by omega⟩

theorem square_excluded (hb : 13 ≤ n.size) (he : n+1 = a^2) :
    2^width n.size < a := by
  have hn := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  by_contra! h
  have hs := Nat.pow_le_pow_left h 2
  rw [← he,← pow_mul] at hs
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show width n.size*2 ≤ n.size-1 by unfold width; omega)
  omega

theorem screened [NeZero m] (ho : n%2 = 1) (hn : 1 < n) (hc : n.Coprime m)
    (hs : ¬ Sparse.guard.blocks n) : Dyadic.blocked (Dyadic.guard m) n = false := by
  have hw : ¬ (Dyadic.guard m).blocks n := by
    rw [Dyadic.guard,Screen.join_iff,Screen.wheel_iff ho]
    exact not_or.mpr ⟨by simp [Screen.Block,hc,hn.ne'],hs⟩
  simp [Dyadic.blocked,hn.ne',hw]

structure Cube (m n a : ℕ) : Prop where
  large : 8 ≤ a
  eq : a^3 = n+1
  even : a%2 = 0
  residue : a%9 = 2
  cop : n.Coprime m

theorem cubes (m b : ℕ) [NeZero m] : ∃ n a, b < n.size ∧ Cube m n a := by
  obtain ⟨e,d,hd,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) 3 (by decide)
  have h₀ : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h₁ := (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm
  have h₉ : d.Coprime 9 := h₁.pow_right 2
  let w := 9*(2^b+1)+1
  let a := 2*d^6*w
  let n := a^3-1
  have hw : w ≤ a := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : 0 < 2^b := by positivity
  have ha : 8 ≤ a := by unfold w at hw; omega
  have he : a^3 = n+1 := by
    unfold n
    have : 0 < a^3 := by positivity
    omega
  have hg : a ≤ a^3 := Nat.le_self_pow (by decide) _
  have hmod : d^6 ≡ 1 [MOD 9] := by
    have := Nat.ModEq.pow_totient h₉
    rwa [show Nat.totient 9 = 6 by decide] at this
  have hr : a%9 = 2 := by
    have h : w ≡ 1 [MOD 9] := by unfold w Nat.ModEq; omega
    exact (hmod.mul_left 2).mul h
  have ho : a%2 = 0 := by unfold a; rw [mul_assoc]; omega
  have hc : n.Coprime m := by
    rw [hm,Nat.coprime_mul_iff_right]
    constructor
    · apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      have ht : (n+1)%9 = 8 := by rw [← he,Nat.pow_mod,hr]
      omega
    · have hdv : d ∣ n+1 := by
        rw [← he]
        exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self d (by decide : 6 ≠ 0)) 2) w).trans (dvd_pow_self a (by decide))
      apply Nat.Coprime.of_dvd_right hdv
      simp
  exact ⟨n,a,Nat.lt_size.mpr (by unfold w at hw; omega),ha,he,ho,hr,hc⟩

theorem Cube.order (h : Cube m n a) : orderOf (a : ZMod n) = 3 := by
  have he := h.eq
  have ha := h.large
  have hn : a < n := by nlinarith [Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 2 ≤ 3)]
  have hp : (a : ZMod n)^3 = 1 := by rw [power_one_iff,he]; simp [Nat.ModEq]
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hp) with h₁|h₁
  · have ht := pow_orderOf_eq_one (a : ZMod n)
    rw [h₁,power_one_iff,pow_one,Nat.ModEq,Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by omega : 1 < n)] at ht
    omega
  · exact h₁

theorem Cube.facts [NeZero m] (h : Cube m n a) :
    n % 2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (Dyadic.guard m) n = false ∧
    Dyadic.factor n = 2 ∧ Dyadic.hit n = false ∧
    (∃ i < 2^width n.size, a = 1+i) ∧ n < (n-1)^3 ∧
    (∀ j, ¬ Hit (n-1) 1 j) ∧ 3 ∈ (n-1).primeFactors ∧
    a^(n-1) % n = 1 ∧ a^((n-1)/3) % n = a^2 ∧ 1 < a^2 ∧ a^2 < n ∧
    1 < a-1 ∧ a-1 < n ∧ a-1 ∣ n ∧ a-1 ∣ a^((n-1)/3)-1 := by
  have ha := h.large
  have he := h.eq
  have h₂ : a^2 < n := by nlinarith [Nat.mul_le_mul_right (a^2) ha]
  have han : a < n := by nlinarith
  have hn : 27 < n := by nlinarith
  have ho₈ : (n+1)%8 = 0 := by
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero h.even
    rw [← he,hj,mul_pow]
    exact Nat.mul_mod_right 8 _
  have ho : n%2 = 1 := by omega
  have h₉ : (n+1)%9 = 8 := by rw [← he,Nat.pow_mod,h.residue]
  have hd : a-1 ∣ n := by
    refine ⟨a^2+a+1,?_⟩
    rw [Nat.sub_mul,one_mul]
    have : a*(a^2+a+1) = a^3+(a^2+a) := by ring
    omega
  have hp : ¬ n.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hs : ¬ Sparse.guard.blocks n := by
    intro hs
    obtain ⟨i,hi,hi'⟩ := (Sparse.recognize ho).mp (of_decide_eq_true hs)
    unfold Late.N at hi'
    rw [show 3*i = (3*i-2)+2 by omega,pow_add] at hi'
    omega
  have hf : Dyadic.factor n = 2 := Dyadic.unique (r := 0) (u := (n-3)/4) ho
    (by omega) (by norm_num; omega)
  have hm : Dyadic.hit n = false := by
    rw [Dyadic.hit,Radix.Pre.output,hf,ite_eq_left (by omega),Bool.eq_false_iff]
    intro hi
    have ht := Radix.hit_iff.mp (Digits.test_iff.mp hi)
    have hl : Radix.sumKey 2 ((n-1)/2) ≤ 2 := by unfold Radix.sumKey; omega
    have hg : 2 ≤ Radix.prodKey 2 ((n-1)/2) := by unfold Radix.prodKey; omega
    nlinarith [ht.1]
  have hpow (j : ℕ) : a^(3*j) ≡ 1 [MOD n] := by
    rw [pow_mul]
    have ht : a^3 ≡ 1 [MOD n] := by rw [he]; simp [Nat.ModEq]
    simpa using ht.pow j
  have hu : a^((n-1)/3) ≡ a^2 [MOD n] := by
    rw [show (n-1)/3=3*((n-1)/9)+2 by omega,pow_add]
    simpa using (hpow ((n-1)/9)).mul_right (a^2)
  have hh : a^(n-1)%n = 1 := by
    have hv := hpow ((n-1)/3)
    rwa [show 3*((n-1)/3) = n-1 by omega,Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  have hg : a-1 ∣ a^((n-1)/3)-1 :=
    by simpa using Nat.pow_sub_one_dvd_pow_sub_one a (one_dvd ((n-1)/3))
  have hc : n < (n-1)^3 := by
    have ht := Nat.pow_le_pow_right (show 0 < n-1 by omega) (by decide : 2 ≤ 3)
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [Nat.ModEq,Nat.mod_eq_of_lt h₂] at hu
  exact ⟨ho,hp,screened ho (by omega) h.cop hs,hf,hm,fits (by omega) he.le,hc,
    by simp [Hit],Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by omega,by omega⟩,
    hh,hu,by nlinarith,h₂,by omega,by omega,hd,hg⟩

end BitRace.Replay.Composite.ShortWord
