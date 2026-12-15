import RaceMinusRoot

/-! 全奇数双向判别。两支均只拆出二幂，费用可能随窗口指数增长。 -/
namespace BitRace.PlusTrace.Band

open Prefix Route
variable {n s u H e : ℕ}

def plus (n s u H : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if n%24 = 15 then false else
    if sieve n (2^(s+2)) u H then false else
    decide (tail (pair (seed (pick n).1 : ZMod n) u).1 s = 0)
  else false

theorem plus_iff (hn : n+1=2^(s+2)*u) (ho : Odd u) (hh : 0 < H)
    (hc : u < (2^(s+2)*H)^2) (h4 : n%4=3) : plus n s u H = true ↔ n.Prime := by
  have hu : 0 < u := by obtain ⟨i,hi⟩ := ho;omega
  have h : 0 < n := by omega
  have hn' := Nat.odd_iff.mpr (show n%2=1 by omega)
  by_cases h15 : n%24 = 15
  · simp [plus,h,h15,composite15 h15]
  simp only [plus,dite_eq_left h,ite_eq_right h15,fast _ hu]
  split
  next hs => simp [show ¬n.Prime from fun hp => Bool.false_ne_true ((clear hp).symm.trans hs)]
  next hs =>
    rw [decide_eq_true_eq]
    exact ⟨fun hg => (criterionWide hn hn' ho hh hc hg).mpr (by simpa using hs),
      fun hp => gate hp hn hn' (pick_good hp h4)⟩

def minus (n s u H : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if Minus.sieve n (2^(s+2)) u H then false else
    decide ((Minus.base n : ZMod n)^(2^(s+1)*u) = -1)
  else false

theorem minus_iff (hn : n=2^(s+2)*u+1) (ho : Odd u) (hh : 0 < H)
    (hc : u < (2^(s+2)*H)^2) (h4 : n%4=1) : minus n s u H = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have hn' := Nat.odd_iff.mpr (show n%2=1 by omega)
  simp only [minus,dite_eq_left h]
  split
  next hs => simp [show ¬n.Prime from fun hp => Bool.false_ne_true ((Minus.clear hp).symm.trans hs)]
  next hs =>
    rw [decide_eq_true_eq]
    refine ⟨fun hg => Minus.sound hn hn' ho hh hc hg (by simpa using hs),fun hp => ?_⟩
    have hq : n/2 = 2^(s+1)*u := by rw [hn,pow_succ',mul_assoc];omega
    have ht := euler hp (Minus.base n)
    rw [Minus.good hp hn',Int.cast_neg,Int.cast_one,hq] at ht
    exact ht.symm

def span (e u : ℕ) := 2^((u.size-2*e+1)/2)

theorem enough (e u : ℕ) : u < (2^e*span e u)^2 := by
  rw [span,← pow_add,← pow_mul]
  exact Nat.size_le.mp (by omega)

def both (n : ℕ) : Bool :=
  if n ≤ 2 then decide (n=2) else
  if n%2=0 then false else
  let k := (n+1)/4
  let s := ones (k-1).bits
  let u := k / 2^s
  let H := span (s+2) u
  if n%4=3 then plus n s u H else minus n s u H

theorem both_iff (n : ℕ) : both n = true ↔ n.Prime := by
  unfold both
  split
  next hb => interval_cases n <;> decide
  next hb =>
    split
    next he =>
      have hn : ¬ n.Prime := fun hp => by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega));omega
      simp [hn]
    next he =>
      let k := (n+1)/4
      let s := ones (k-1).bits
      obtain ⟨u,ho,hk⟩ := factor (k-1)
      rw [Nat.sub_add_cancel (by unfold k;omega : 1 ≤ k)] at hk
      change k = 2^s*u at hk
      have hd : k/2^s=u := by rw [hk,Nat.mul_div_cancel_left _ (by positivity)]
      have ht : 2^(s+2)*u=4*k := by rw [hk,pow_add];ring
      change (if n%4=3 then plus n s (k/2^s) (span (s+2) (k/2^s)) else
        minus n s (k/2^s) (span (s+2) (k/2^s))) = true ↔ _
      rw [hd]
      have hp : 0 < span (s+2) u := by unfold span;positivity
      split
      · exact plus_iff (by unfold k at ht;omega) ho hp (enough _ _) (by assumption)
      · exact minus_iff (by unfold k at ht;omega) ho hp (enough _ _) (by omega)

theorem same (n : ℕ) : both n = decideAll n :=
  Bool.eq_iff_iff.mpr ((both_iff n).trans (all_iff n).symm)

end BitRace.PlusTrace.Band
