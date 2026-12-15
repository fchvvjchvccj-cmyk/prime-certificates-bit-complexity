import RaceStepMachine

/-! 按指数的二进制位，从大到小提取一个候选因子的全部重数。 -/
namespace BitRace.PlusTrace.Step

def peel (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,0)
  | h+1,n =>
    let m := 2^h
    let a := q^m
    if a ∣ n then
      let v := peel q h (n/a)
      (v.1,v.2+m)
    else peel q h n

variable {n q : ℕ}

theorem extracted (q h n : ℕ) :
    let v := peel q h n
    v.1*q^v.2=n ∧ v.2<2^h ∧ (¬q^(2^h) ∣ n → ¬q ∣ v.1) := by
  induction h generalizing n with
  | zero => simp [peel]
  | succ h ih =>
    simp only [peel]
    split
    next ha =>
      obtain ⟨he,hk,hh⟩ := ih (n/q^(2^h))
      refine ⟨?_,by rw [pow_succ];omega,?_⟩
      · rw [pow_add,←mul_assoc,he,Nat.div_mul_cancel ha]
      · intro hn
        apply hh
        intro hd
        apply hn
        rw [pow_succ,mul_two,pow_add]
        have hx := Nat.mul_dvd_mul_right hd (q^(2^h))
        rwa [Nat.div_mul_cancel ha] at hx
    next ha =>
      obtain ⟨he,hk,hh⟩ := ih n
      exact ⟨he,by rw [pow_succ];omega,fun _ => hh ha⟩

theorem entire (hq : 1<q) (hn : 0<n) :
    let v := peel q n.size.size n
    v.1*q^v.2=n ∧ ¬q ∣ v.1 := by
  have h : n<q^(2^n.size.size) := by
    apply (Nat.lt_size_self n).trans_le
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.lt_size_self n.size).le).trans
      (Nat.pow_le_pow_left hq _)
  have hnot : ¬ q^(2^n.size.size) ∣ n := fun hd => Nat.not_le_of_gt h (Nat.le_of_dvd hn hd)
  exact ⟨(extracted q _ n).1,(extracted q _ n).2.2 hnot⟩

end BitRace.PlusTrace.Step
