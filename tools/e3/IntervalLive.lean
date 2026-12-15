import tools.e3.IntervalPower

/-! 去掉外部区间假设后的最小因子界，同一个模数保留八类可达字。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
open DeepHalf
variable {p m M x b : ℕ}

theorem deep (s : Seed p m) (large : 131072 ≤ p.size) :
    ∃ n, p.size < n.size ∧ 2^(n.size/53) < p ∧ Trap n p m ∧ First n p := by
  let a := p.size
  let t := 11*a
  have ha : 131072 ≤ a := large
  have room : p^4*2^(13*a+a/4) ≤ 3^t := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_size_self p).le 4)).trans
    change (2^a)^4*2^(13*a+a/4) ≤ _
    rw [← pow_mul,← pow_add]
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul,← pow_mul]
    calc
      _ ≤ 2^(69*a) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3^(44*a) := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) a
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  obtain ⟨n,lo,hi,h,first⟩ := grow s (gap large) (t:=t) (by unfold t;omega)
    ((Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (by unfold t;unfold a;omega))) room
  have top : n^2 < 2^(105*a) := by
    apply (Nat.pow_le_pow_left hi 2).trans_lt
    rw [← pow_mul,show 3*t*2=66*a by unfold t;omega,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have low := Nat.pow_le_pow_left (Nat.lt_size.mp (by omega : n.size-1 < n.size)) 2
  rw [← pow_mul] at low
  have lim : (n.size-1)*2 < 105*a := by
    by_contra! ge
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) ge).trans low)
  unfold t at lo
  unfold a at *
  exact ⟨n,by omega,lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : n.size/53 < p.size-1)) (Nat.lt_size.mp (by omega)),h,first⟩

theorem family (hm : 131072 ≤ M) (hx : 0 < x) (b : ℕ) :
    ∃ n p m, b ≤ n.size ∧ Stress M x n p m ∧
      ∀ d, 1 < d → d ≤ 2^(n.size/53) → ¬ d ∣ n := by
  obtain ⟨p,m,s,dv,gt⟩ := seed hx (2^(M+b))
  have := Nat.lt_size.mpr gt.le
  obtain ⟨n,lo,up,h,first⟩ := deep s (by omega)
  exact ⟨n,p,m,by omega,stress hm (by omega) h dv first,fun _ a le => first.skip a (le.trans_lt up)⟩

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval
