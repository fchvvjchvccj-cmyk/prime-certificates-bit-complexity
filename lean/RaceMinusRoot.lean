import RaceMinusBand

/-! 先用二进制雅可比寻找非剩余，再只做一次半指数模幂。
    搜索上限用于保证终止，未声称其满足冻结时限。 -/
namespace BitRace.PlusTrace.Band.Minus

open Prefix
variable {n s u H a d : ℕ}

def base (n : ℕ) :=
  n - Nat.findGreatest (fun i => symbol n (n-i) = -1) n

theorem good (hp : n.Prime) (ho : Odd n) : jacobiSym (base n) n = -1 := by
  have : Fact n.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod n)
    (by rw [ZMod.ringChar_zmod_n];have := Nat.odd_iff.mp ho;omega)
  have h : symbol n x.val = -1 := by
    rw [correct (Nat.odd_iff.mp ho) x.val_lt.le,← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.eq_neg_one_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact hx
  rw [← correct (Nat.odd_iff.mp ho) (show base n ≤ n from Nat.sub_le _ _)]
  apply Nat.findGreatest_spec (P := fun i => symbol n (n-i) = -1) (Nat.sub_le n x.val)
  simpa [Nat.sub_sub_self x.val_lt.le] using h

def Pass (n s u a : ℕ) := (a : ZMod n)^(2^s*u) = -1

theorem forcesMinus (hd : d.Prime) (h₂ : 2 < d) (hv : d ∣ n) (hg : Pass n s u a) :
    2^(s+1) ∣ d-1 := by
  have : Fact d.Prime := ⟨hd⟩
  have ht := congrArg (ZMod.castHom hv (ZMod d)) hg
  simp only [map_pow,map_natCast,map_neg,map_one] at ht
  have ha : (a : ZMod d) ≠ 0 := by
    intro hh
    rw [hh] at ht
    by_cases hz : 2^s*u = 0
    · rw [hz,pow_zero] at ht
      have h : (2:ZMod d) ≠ 0 := by
        exact_mod_cast (show ((2:ℕ):ZMod d) ≠ 0 by
          rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) h₂)
      exact h (by linear_combination ht)
    rw [zero_pow hz] at ht
    exact neg_ne_zero.mpr one_ne_zero ht.symm
  have h : (2:ZMod d) ≠ 0 := by
    simpa using (show ((2:ℕ):ZMod d) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) h₂)
  exact dyadic h ht (ZMod.pow_card_sub_one_eq_one ha)

theorem sound (hn : n = 2^(s+1)*u+1) (ho : Odd n) (hu : Odd u)
    (hh : 0 < H) (hc : u < (2^(s+1)*H)^2) (hg : Pass n s u a)
    (hs : sieve n (2^(s+1)) u H = false) : n.Prime := by
  let F := 2^(s+1)
  have hf : 0 < F := by unfold F;positivity
  have hn₁ : 1 < n := by
    have h : 0 < u := by obtain ⟨i,hi⟩ := hu;omega
    rw [hn];have : 0 < 2^(s+1)*u := by positivity
    omega
  by_contra bad
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ n := Nat.minFac_dvd _
  have hl : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) bad
  have hd₂ : 2 < d := lt_of_le_of_ne hd.two_le (by intro h;exact ho.not_two_dvd_nat (h.symm ▸ hv))
  have hdv := forcesMinus hd hd₂ hv hg
  obtain ⟨r,hr⟩ := hv
  have hr₁ : 1 < r := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    nlinarith
  have hm : 1 ≡ n [MOD F] := (Nat.modEq_iff_dvd' hn₁.le).mpr (by rw [hn,Nat.add_sub_cancel];exact dvd_mul_right _ _)
  have hx := ((Nat.modEq_iff_dvd' hd.one_lt.le).mpr hdv).mul_right r
  rw [one_mul,← hr] at hx
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' hr₁.le).mp (hm.trans hx.symm)
  obtain ⟨x,hx⟩ := hdv
  have he : Even F := by unfold F;rw [pow_succ];exact even_two.mul_left _
  have hx₀ : 0 < x := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hx;omega
  have hy₀ : 0 < y := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hy;omega
  have eq : n = (F*x+1)*(F*y+1) := by
    change d-1=F*x at hx
    rw [← hx,← hy,Nat.sub_add_cancel hd.one_lt.le,Nat.sub_add_cancel hr₁.le,← hr]
  exact Bool.false_ne_true (hs.symm.trans (caught hf hh he hu hc hn hx₀ hy₀ eq))

end BitRace.PlusTrace.Band.Minus
