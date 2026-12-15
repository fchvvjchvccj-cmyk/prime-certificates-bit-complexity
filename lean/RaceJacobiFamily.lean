import RaceJacobiStrip

/-! 任意有限试除表之后仍可到达的首轮雅可比输入。
    明确限于没有另加指数合成性检查的分支。 -/

namespace BitRace.PlusTrace.Strip

open Prefix Route EF.Criterion

variable {m d r : ℕ}

def rep (k : ℕ) := 2^k-1

theorem inc (k : ℕ) : rep k + 1 = 2^k :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem digits (k : ℕ) : ones (rep k).bits = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : rep (k+1) = Nat.bit true (rep k) := by
      rw [Nat.bit_val]
      have := inc k
      have he := inc (k+1)
      rw [pow_succ] at he
      simp only [Bool.toNat_true]
      omega
    rw [hh,Nat.bits_append_bit _ _ (by simp),ones,ih]

theorem bits (k : ℕ) : (rep k).size = k := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by have := inc k;omega)
  by_contra! h
  have ht := (Nat.lt_size_self (rep k)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : (rep k).size ≤ k-1))
  have hh : 2^(k-1) < (2:ℕ)^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have := inc k
  omega

theorem rough (hr : r.Prime) (hd : d.Prime) (hv : d ∣ rep (r^2)) : r < d := by
  have : Fact d.Prime := ⟨hd⟩
  have ht : (2:ZMod d)^(r^2) = 1 := by
    have he := (Nat.modEq_iff_dvd' (Nat.one_le_pow (r^2) 2 (by decide))).mpr hv
    simpa using power_one_iff.mpr he.symm
  have hn : (2:ZMod d) ≠ 0 := by
    intro he
    rw [he,zero_pow (by have := hr.pos;positivity)] at ht
    exact zero_ne_one ht
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one ht)
  have hi₀ : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hi
    have hw := pow_orderOf_eq_one (2:ZMod d)
    rw [hi,pow_one] at hw
    exact one_ne_zero (α := ZMod d) (by linear_combination hw)
  have hh := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [hi] at hh
  have h := Nat.le_of_dvd (by have := hd.two_le;omega : 0 < d-1)
    ((dvd_pow_self r hi₀.ne').trans hh)
  have := hd.two_le
  omega

theorem supply (L : ℕ) :
    ∃ m ≥ L, ¬ (rep (2*m+1)).Prime ∧
      ∀ d : ℕ, d.Prime → d ∣ rep (2*m+1) → L < d := by
  obtain ⟨r,h,hr⟩ := Nat.exists_infinite_primes (2*L+3)
  obtain ⟨m,he⟩ := (hr.odd_of_ne_two (by omega)).pow (n := 2)
  refine ⟨m,by nlinarith,?_,?_⟩
  · rw [← he]
    have hd : rep r ∣ rep (r^2) := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_pow_self _ (by decide))
    have hl := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ r)
    have ht := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show r < r^2 by nlinarith)
    intro hp
    have := (Nat.dvd_prime hp).mp hd
    unfold rep at *
    omega
  · rw [← he]
    exact fun d hd hv => (by omega : L ≤ r).trans_lt (rough hr hd hv)

/-- 此族的首次二分询问进入奇数交换分支，下一分子恰有 m+1 个低位零。 -/
theorem reached (hm : 2 ≤ m) :
    let n := rep (2*m+1)
    let a := top n m
    n.size = 2*m+1 ∧ usePlus n.bits = true ∧ n%8=7 ∧
    (n+1)/2^(ones n.bits) = 1 ∧ hit n (2^(ones n.bits)) 1 = false ∧
    ((n-1).size-1)/2 = m ∧ a = rep (m+1) ∧ Odd a ∧ 1<a ∧ a<n ∧
    n-a=2^(m+1)*rep m ∧ Odd (rep m) ∧ (n-a).size=2*m+1 := by
  let n := rep (2*m+1)
  have he : n+1 = 2^(2*m+1) := inc _
  have hk : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have h₁ : n+1 = 2^(m+1)*2^m := by rw [he,← pow_add,show m+1+m=2*m+1 by omega]
  have hi : n+1 = 2^(2*m)*2 := by rw [he,pow_succ]
  have hl : 2^(2*m) = 2^m*2^m := by rw [two_mul,pow_add]
  have h₂ : 4 ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ 2*m)
  have hw : 2*m < (n-1).size := Nat.lt_size.mpr (by omega)
  have hu := Nat.size_le_size (Nat.sub_le n 1)
  have hb : n.size = 2*m+1 := bits _
  have ha : top n m = rep (m+1) := by
    apply Nat.div_eq_of_lt_le
    · rw [rep,Nat.sub_mul,one_mul]; omega
    · rw [inc]; omega
  have hd : n-top n m = 2^(m+1)*rep m := by
    rw [ha,show rep m = 2^m-1 from rfl,Nat.mul_sub,mul_one]
    have := inc (m+1)
    omega
  have hl₀ : top n m ≤ 2^(2*m) := by
    rw [ha]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have eh : ones n.bits = 2*m+1 := digits _
  have hf : 2^(ones n.bits) = n+1 := by rw [eh,he]
  have ht : prodGuess (2^(ones n.bits)) 1 = 0 := by
    rw [hf,prodGuess,Nat.div_eq_of_lt (by omega),mul_zero]
  have hs : hit n (2^(ones n.bits)) 1 = false := by simp [hit,ht]
  have hodd (k : ℕ) (hk : 1 ≤ k) : Odd (rep k) := by
    have hh : 2 ∣ rep k + 1 := by rw [inc];exact dvd_pow_self _ (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have h8 : 8 ∣ n+1 := by rw [he];exact pow_dvd_pow (2:ℕ) (by omega : 3 ≤ 2*m+1)
  have ht' : top n m + 1 = 2^m*2 := by rw [ha,inc,pow_succ]
  have hsz : (n-top n m).size = 2*m+1 := by
    have hlow : 2*m < (n-top n m).size := Nat.lt_size.mpr (by
      have : top n m < 2^(2*m) := by rw [hl];nlinarith
      omega)
    have := Nat.size_le_size (Nat.sub_le n (top n m))
    omega
  have hj : ((n-1).size-1)/2 = m := by omega
  have hm₁ : 1 < top n m := by omega
  have hm₂ : top n m < n := by omega
  exact ⟨hb,by rw [usePlus,decide_eq_true_eq,Nat.size_eq_bits_len,eh,hb];omega,by omega,
    by rw [hf,Nat.div_self (by omega)],hs,hj,ha,ha.symm ▸ hodd _ (by omega),hm₁,
    hm₂,hd,hodd _ (by omega),hsz⟩

end BitRace.PlusTrace.Strip
