import BitRace.Replay.ReuseBill

/-! 同时剥除或保留 2、3。对任意标记缩放底数，先检查弱根，再检查两个二次式。
    合数上不从六次幂为一推出根的分类。只在素数上需要穷尽性。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion EF.Criterion.LargeOrder

variable {n a h f : ℕ} {x : ZMod n}

/-- 零表示立即拒绝。返回值是接下来扫描所用的保留积。 -/
def slot {n : ℕ} (x : ZMod n) : ℕ :=
  if x = 1 then 1 else if x = -1 then 2 else
  if x^2+x+1 = 0 then 3 else if x^2+1 = x then 6 else 0

theorem cases_of_match (m : slot x ≠ 0) :
    (slot x = 1 ∧ x = 1) ∨ (slot x = 2 ∧ x = -1) ∨
    (slot x = 3 ∧ x^2+x+1 = 0) ∨ (slot x = 6 ∧ x^2+1 = x) := by
  unfold slot at m ⊢
  split
  next eq => exact .inl ⟨rfl,eq⟩
  split
  next eq => exact .inr (.inl ⟨rfl,eq⟩)
  split
  next eq => exact .inr (.inr (.inl ⟨rfl,eq⟩))
  split
  next eq => exact .inr (.inr (.inr ⟨rfl,eq⟩))
  next => simp_all

theorem match_prime (hp : n.Prime) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) : slot ((a : ZMod n)^h) ≠ 0 := by
  have : Fact n.Prime := ⟨hp⟩
  have nz : (a : ZMod n) ≠ 0 := fun he =>
    Nat.not_dvd_of_pos_of_lt lo lt ((ZMod.natCast_eq_zero_iff _ _).mp he)
  let y := (a : ZMod n)^h
  have main : y^6 = 1 := by
    rw [show y = _ from rfl,← pow_mul,mul_comm h,← eq]
    exact ZMod.pow_card_sub_one_eq_one nz
  have roots : (y-1)*(y+1)*(y^2+y+1)*(y^2+1-y)=0 := by linear_combination main
  change slot y ≠ 0
  unfold slot
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  next bad =>
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at *
    tauto

theorem unit2 (eq : n-1 = 6*h) (hn : 1 < n) : IsUnit (-1-1 : ZMod n) := by
  have hc := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  rw [show (-1-1 : ZMod n) = -((2:ℕ) : ZMod n) by norm_num]
  exact hc.neg

theorem unit3 (eq : n-1 = 6*h) (hn : 1 < n) : IsUnit (3 : ZMod n) := by
  have hc := (ZMod.isUnit_iff_coprime 3 n).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
  simpa using hc

theorem plus (eq : n-1 = 6*h) (hn : 1 < n) (u : x^2+x+1 = 0) :
    x^3 = 1 ∧ IsUnit (x-1) := by
  refine ⟨?_,isUnit_of_dvd_unit ⟨-x-2,?_⟩ (unit3 eq hn)⟩
  · linear_combination (x-1)*u
  · linear_combination u

theorem minus (eq : n-1 = 6*h) (hn : 1 < n) (u : x^2+1 = x) :
    x^3 = -1 ∧ IsUnit (x^2-1) := by
  refine ⟨?_,isUnit_of_dvd_unit ⟨-x-1,?_⟩ (unit3 eq hn)⟩
  · linear_combination (x+1)*u
  · linear_combination (x+2)*u

theorem long_both (hb : 6 ≤ n.size) (hn : 1 < n) (eq : n-1 = 6*h) :
    ¬ Long n 1 ∧ ¬ Long n 2 ∧ Long n (6*h) ∧ Long n (3*h) := by
  have big := Binary.pred_size hn
  rw [eq] at big
  have eqs : (6*h).size = (3*h).size+1 := by
    have bin : Nat.bit false (3*h) = 6*h := by change 2*(3*h) = 6*h; ring
    have ne : Nat.bit false (3*h) ≠ 0 := by rw [bin];omega
    simpa only [bin, Nat.succ_eq_add_one] using Nat.size_bit ne
  unfold Long
  rw [Nat.size_one,show Nat.size 2 = 2 by decide]
  omega

end BitRace.ShortOrder.Prefix.Reuse.Sixth
