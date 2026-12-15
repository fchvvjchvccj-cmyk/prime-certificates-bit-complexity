import BitRace.EF.Criterion.Strip

/-! 可执行的单字判据。先提供任意认证过的因子表，再用实际的有限试除表实例化。
    该实例用于验证数学覆盖性，未给试除循环授予任何常数时间特权。 -/

namespace BitRace.EF.Criterion.LargeOrder

open BitRace.Replay.Composite

variable {n a F u : ℕ} {l : List ℕ}

def hit (F u : ℕ) : Bool :=
  let s := (u-1)%F+1
  let p := (u-1)/F
  let d := Nat.sqrt (s^2 - 4*p)
  decide (0 < p ∧ d^2 + 4*p = s^2 ∧ d%2 = s%2)

theorem hit_iff : hit F u = true ↔ Hit F u 0 := by
  let s := (u-1)%F+1
  let p := (u-1)/F
  rw [hit, decide_eq_true_eq]
  simp only [Hit, Roots, Nat.mul_zero, add_zero, Nat.sub_zero]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,hp,_,h⟩
  · rintro ⟨hp,_,d,he,hpar⟩
    have hh : s ^ 2 - 4*p = d^2 := Nat.sub_eq_of_eq_add he.symm
    change 0 < p ∧ (s ^ 2 - 4*p).sqrt ^ 2 + 4*p = s^2 ∧ (s^2-4*p).sqrt % 2 = s%2
    rw [hh, Nat.sqrt_eq']
    exact ⟨hp,he,hpar⟩

def Certified (n : ℕ) (l : List ℕ) : Prop := l.prod = n-1 ∧ ∀ q ∈ l, Nat.Prime q

def attempt (n a : ℕ) (l : List ℕ) : Bool :=
  if 0 < a ∧ a < n ∧ (Binary.compute n a (n-1)).1 = 1 then
    let v := strip n a l 1 1
    decide (n < v.1 ^ 3 ∧ n.Coprime v.2 ∧ hit v.1 ((n-1)/v.1) = false)
  else false

theorem stripped (hl : Certified n l) (ha : 0 < a) (ha' : a < n)
    (he : a ^ (n-1) % n = 1) :
    let v := strip n a l 1 1
    v.1 ∣ n-1 ∧ Tracks n a v.1 v.1 v.2 := by
  have hn : 1 < n := by omega
  have hi : Tracks n a (1*l.prod) 1 1 := by
    rw [one_mul,hl.1]
    refine ⟨?_, fun _ => Nat.coprime_one_right _, ?_⟩
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hn, he]
    · intro _ d hd hd'
      exact (hd.ne_one (Nat.dvd_one.mp hd')).elim
  simpa only [one_mul, hl.1] using strip_spec hn ha hl.2 hi

theorem tracked (ha : 0 < a) (ha' : a < n) {c : ℕ}
    (h : Tracks n a F F c) (hc : n.Coprime c) : Check n F a := by
  apply check_iff.mpr
  refine ⟨ha,ha',h.unit,?_⟩
  intro d hd
  have hh := Nat.mem_primeFactors.mp hd
  exact h.forces hc d hh.1 hh.2.1

theorem attempt_iff (hl : Certified n l) : attempt n a l = true ↔ Pass n a := by
  rw [attempt, Binary.value]
  constructor
  · split
    next h =>
      obtain ⟨ha,ha',he⟩ := h
      obtain ⟨hd,ht⟩ := stripped hl ha ha' he
      rw [decide_eq_true_eq]
      rintro ⟨h₁,h₂,h₃⟩
      refine ⟨_,_,?_,h₁,tracked ha ha' ht h₂,fun h => Bool.false_ne_true
        (h₃.symm.trans (hit_iff.mpr h))⟩
      rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel (by omega)]
    next => simp
  intro h
  have hp := sound h
  obtain ⟨F,u,_,hc,he,_⟩ := h
  have hf : 0 < F := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc
  have ha := he.1
  have ha' := he.2.1
  have hc' := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha ha')
  have h₀ := Nat.ModEq.pow_totient hc'.symm
  rw [Nat.totient_prime hp, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h₀
  rw [ite_eq_left ⟨ha,ha',h₀⟩, decide_eq_true_eq]
  obtain ⟨hd,ht⟩ := stripped hl ha ha' h₀
  have hf' := Nat.pos_of_dvd_of_pos hd (by omega)
  have hF := (order_at_prime hp (tracked ha ha' ht (ht.paid hp)) hf').symm.trans
    (order_at_prime hp he hf)
  refine ⟨by rwa [hF],ht.paid hp,Bool.eq_false_iff.mpr ?_⟩
  intro h
  have hdec : n = (strip n a l 1 1).1 * ((n-1)/(strip n a l 1 1).1) + 1 := by
    rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel (by omega)]
  exact (hit_sound hf' hdec (hit_iff.mp h)).2 hp

def test (n a : ℕ) := attempt n a (n-1).primeFactorsList

theorem test_iff : test n a = true ↔ Pass n a := by
  by_cases hn : 1 < n
  · have h : n-1 ≠ 0 := by omega
    exact attempt_iff ⟨Nat.prod_primeFactorsList h, fun _ hq => ((Nat.mem_primeFactorsList h).mp hq).1⟩
  · have h : ¬ Pass n a := fun hh => hn (sound hh).one_lt
    have hc : ¬ (0 < a ∧ a < n ∧ (Binary.compute n a (n-1)).1 = 1) := by omega
    simp [test, attempt, hc, h]

end BitRace.EF.Criterion.LargeOrder
