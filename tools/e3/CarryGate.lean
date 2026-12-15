import tools.e3.CarryTrap

/-! 直接读两个指数。命中时只需知道真因子存在，不需要生成因子位串。 -/
namespace BitRace.Replay.Composite.CarryTrap

variable {m k x y g : ℕ}

def form (m k : ℕ) := 2^m*(2^k+1)+1
def test (x y : ℕ) := decide (2 ∣ y / x.gcd y)
def gate (m k : ℕ) :=
  decide (0 < m ∧ 0 < k) && (test (m+1) k || test (k-1) m)

theorem split (hx : 0 < x) (h : test x y = true) :
    0 < x.gcd y ∧ Odd (x / x.gcd y) ∧ Even (y / x.gcd y) := by
  have pos := Nat.gcd_pos_of_pos_left y hx
  have even : 2 ∣ y / x.gcd y := of_decide_eq_true h
  exact ⟨pos,Nat.coprime_two_right.mp
    ((Nat.coprime_div_gcd_div_gcd pos).of_dvd_right even),even_iff_two_dvd.mpr even⟩

private theorem axes (hx : 0 < x) (h : test x y = true) :
    (2 : ZMod (fac (x.gcd y)))^x = -1 ∧ (2 : ZMod (fac (x.gcd y)))^y = 1 := by
  obtain ⟨_,ho,he⟩ := split hx h
  have neg : (2 : ZMod (fac (x.gcd y)))^(x.gcd y) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have e := ZMod.natCast_self (fac (x.gcd y))
    unfold fac at e
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at e
    exact e
  constructor
  · calc
      _ = ((2 : ZMod (fac (x.gcd y)))^(x.gcd y))^(x / x.gcd y) := by
        rw [← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)]
      _ = -1 := by rw [neg,ho.neg_one_pow]
  · calc
      _ = ((2 : ZMod (fac (x.gcd y)))^(x.gcd y))^(y / x.gcd y) := by
        rw [← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)]
      _ = 1 := by rw [neg,he.neg_one_pow]

private theorem proper (hm : 0 < m) (hk : 0 < k) (h : g ≤ m ∨ g ≤ k) :
    2 ≤ fac g ∧ fac g < form m k := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show g < m+k by omega)
  have := Nat.two_pow_pos g
  rw [fac,form,mul_add,mul_one,← pow_add]
  exact ⟨by omega,Nat.succ_lt_succ (lt.trans_le (Nat.le_add_right _ _))⟩

theorem first (hm : 0 < m) (hk : 0 < k) (h : test (m+1) k = true) :
    let f := fac ((m+1).gcd k)
    f ∣ form m k ∧ 2 ≤ f ∧ f < form m k := by
  refine ⟨?_,proper hm hk (.inr (Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)))⟩
  obtain ⟨a,b⟩ := axes (Nat.succ_pos m) h
  rw [← ZMod.natCast_eq_zero_iff,form,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,b,one_add_one_eq_two,← pow_succ,a,neg_add_cancel]

theorem second (hm : 0 < m) (hk : 0 < k) (h : test (k-1) m = true) :
    let f := fac ((k-1).gcd m)
    f ∣ form m k ∧ 2 ≤ f ∧ f < form m k := by
  have hi : 0 < k-1 := by
    by_contra! he
    simp [test,show k-1 = 0 by omega,Nat.div_self hm] at h
  refine ⟨?_,proper hm hk (.inl (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)))⟩
  obtain ⟨a,b⟩ := axes hi h
  have e : (2 : ZMod (fac ((k-1).gcd m)))^k = -1*2 := by
    rw [← a,← pow_succ,Nat.sub_add_cancel hk]
  rw [← ZMod.natCast_eq_zero_iff,form,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,b,e]
  ring

theorem safe (h : gate m k = true) : ¬ (form m k).Prime := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨hm,hk⟩,h⟩ := h
  rcases h with left|right
  · obtain ⟨hd,hl,hu⟩ := first hm hk left
    exact Nat.not_prime_of_dvd_of_lt hd hl hu
  · obtain ⟨hd,hl,hu⟩ := second hm hk right
    exact Nat.not_prime_of_dvd_of_lt hd hl hu

theorem caught {L : ℕ} (hl : 1 ≤ L) : gate (low L) (gap L) = true := by
  have h : (low L+1).gcd (gap L) = L := by
    rw [show low L+1 = L*9 by unfold low;omega,show gap L = L*20 by unfold gap;omega,
      Nat.gcd_mul_left,show Nat.gcd 9 20 = 1 by decide,mul_one]
  have e : gap L / L = 20 := by rw [gap,Nat.mul_div_cancel _ hl]
  have hh : 0 < low L ∧ 0 < gap L := by unfold low gap;omega
  simp [gate,hh,test,h,e]

end BitRace.Replay.Composite.CarryTrap
