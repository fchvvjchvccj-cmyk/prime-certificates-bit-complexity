import tools.e3.CoverClock

/-! 从可直接检查的同余条件接入真实入口，不把不同输入上的最慢费用相加。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Long
open BitRace.EF.Criterion ShapeTest.Power
variable {n : ℕ}

theorem ordinary (big : 1 < n.size) (lo : n ≡ 1 [MOD 4]) (seven : n ≡ 1 [MOD 7]) :
    ¬ JetGate.rejects n := by
  have diff : n ≠ ones n.size := by
    intro bad
    have d : 4 ∣ 2^n.size := pow_dvd_pow 2 big
    have e := Nat.mod_eq_zero_of_dvd d
    have z : n+1=2^n.size := by
      conv_lhs => lhs;rw [bad]
      exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    rw [← z,Nat.add_mod,show n%4=1 from lo] at e
    contradiction
  rw [JetGate.rejects,ite_eq_right diff]
  rintro ⟨g,e,_⟩
  rw [Ternary.raw.eq_2,Ternary.raw.eq_2,Ternary.raw.eq_1,mul_one] at e
  have d : 2^(g+1)%7=1 ∨ 2^(g+1)%7=2 ∨ 2^(g+1)%7=4 := by
    have aux (j : ℕ) : 2^j%7=1 ∨ 2^j%7=2 ∨ 2^j%7=4 := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with a|a|a <;> rw [a] <;> decide
    exact aux _
  have r : n%7=1 := seven
  rw [e,Nat.add_mod,Nat.mul_mod,Nat.add_mod (2^(g+1))] at r
  rcases d with a|a|a <;> rw [a] at r <;> contradiction

theorem skip (gt : 1 < n) (lo : n ≡ 1 [MOD 2^362]) : Early.auto n = false := by
  suffices h : ∀ k : ℕ, 2 ≤ k → k ≤ 361 → ¬ Early.shape k n from
    Bool.eq_false_iff.mpr (fun a =>
      h _ (Early.range_span _).1 (Early.range_span _).2.1 (Early.gate_iff.mp a))
  rintro k hk hi ⟨j,eq⟩
  have r := ((lo.of_dvd (pow_dvd_pow 2 (show k+1 ≤ 362 by omega))).mul_left (2^k-1)).add_right 1
  have two : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [eq,mul_one,Nat.sub_add_cancel (by omega)] at r
  have lt : k < j := by
    by_contra! hj
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have b := Nat.mul_le_mul_left (2^k-1) gt
    omega
  have z := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 lt)
  have small : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold Nat.ModEq at r
  rw [z,Nat.mod_eq_of_lt small] at r
  omega

theorem route (big : 1000000000 ≤ n.size) (lo : n ≡ 1 [MOD 2^362])
    (seven : n ≡ 1 [MOD 7]) (cop : n.Coprime 111546435)
    (unit : ∀ c : Bool, (Marked.base [c]).Coprime n)
    (test : ∀ c : Bool, ¬ (scaled n c)^12 ≡ 1 [MOD n])
    (long : ∀ c : Bool, ∀ j : ℕ, ¬ (scaled n c)^(2^j) ≡ 1 [MOD n]) :
    Survives n := by
  have gt : 1 < n := Nat.lt_size.mp (show 1 < n.size by omega)
  have odd := Nat.odd_iff.mpr (show n%2=1 from lo.of_dvd (dvd_pow_self 2 (by decide : 362 ≠ 0)))
  refine ⟨big,odd,ordinary (by omega) (lo.of_dvd (pow_dvd_pow 2 (by decide : 2 ≤ 362))) seven,cop,skip gt lo,?_,?_⟩
  · intro c
    apply Bool.eq_false_iff.mpr
    intro a
    have h := of_decide_eq_true a
    apply test c
    apply Nat.ModEq.cancel_right_of_coprime (unit c).symm
    rw [one_mul]
    exact h
  · intro c j
    have neg : ¬ (scaled n c)^(2^j)+1 ≡ 0 [MOD n] := by
      intro h
      apply long c (j+1)
      rw [pow_succ,pow_mul,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h
      rw [eq_neg_of_add_eq_zero_left h]
      ring
    simp [LucasWatch.done,LucasWatch.flags,neg,long c j]

end BitRace.Replay.Composite.JetGate.TenFrame.Long
