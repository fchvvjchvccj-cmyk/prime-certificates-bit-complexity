import tools.e3.GrowTrap

/-! 两种区间长度下的显式位长界。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}

/-- 对齐 OpenAI 第 021 组二次界的命题接口。此处不给该命题赋值。 -/
def Quadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    ∃ len : ℕ, (∀ u : ℕ, 0 < u → u.primeFactors.card ≤ k →
      ∀ y : ℤ, ∃ j : ℕ, j < len ∧ (y+j).natAbs.Coprime u) ∧
      (len : ℝ) ≤ C * (k : ℝ)^2

theorem use_bound (h : Quadratic) :
    ∃ c : ℕ, ∀ p : ℕ, 0 < p → ∃ L, Gap p L ∧ L ≤ c*p^2 := by
  obtain ⟨C,_,hc⟩ := h
  obtain ⟨c,le⟩ := exists_nat_gt C
  refine ⟨c,fun p hp => ?_⟩
  obtain ⟨len,ok,lim⟩ := hc p hp
  refine ⟨len,?_,?_⟩
  · intro u hu _ size y
    simpa only [← Int.natCast_add,Int.natAbs_natCast] using ok u hu size y
  · have eq := lim.trans (mul_le_mul_of_nonneg_right le.le (sq_nonneg (p:ℝ)))
    exact_mod_cast eq

theorem digits (bound : n ≤ 3^(6*t)) (pos : 0 < t) : 4*(n.size-1) < 39*t := by
  by_cases h : n.size=0
  · omega
  have top : n^4 < 2^(39*t) := by
    apply (Nat.pow_le_pow_left bound 4).trans_lt
    rw [← pow_mul,show 6*t*4=24*t by omega,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  have low := Nat.pow_le_pow_left (Nat.lt_size.mp (by omega : n.size-1 < n.size)) 4
  rw [← pow_mul] at low
  by_contra! ge
  exact top.not_ge ((Nat.pow_le_pow_right (by decide) (by omega)).trans low)

theorem linear (s : Seed p m) :
    ∃ n, p < n.size ∧ n.size < 10*p ∧ Trap n p m ∧ First n p := by
  have big := s.big
  have sz := Density.small big
  have room : p^4*4^p ≤ 3^(2*p) := by
    have a : p^4 ≤ 2^p := by
      apply (Nat.pow_le_pow_left (Nat.lt_size_self p).le 4).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.mul_le_mul_right (4^p) a).trans
    rw [← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨n,l,b,h,d⟩ := grow s (elementary p) (t:=2*p) (by omega)
    ((Nat.lt_two_pow_self (n:=p)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) room
  rw [show 3*(2*p)=6*p by omega] at b
  have := digits b s.prime.pos
  exact ⟨n,by omega,by omega,h,d⟩

theorem exponential {c : ℕ} (s : Seed p m) (gap : Gap p L) (cost : L ≤ c*p^2)
    (large : 131072+4*c.size ≤ p.size) :
    ∃ n, p.size < n.size ∧ 2^(n.size/20) < p ∧ Trap n p m ∧ First n p := by
  let l := p.size
  have pl := Nat.lt_size_self p
  have room : p^4*L ≤ 3^(4*l) := by
    have h : p^4*L ≤ 2^(6*l+c.size) := by
      apply (Nat.mul_le_mul_left _ cost).trans
      rw [show p^4*(c*p^2) = p^6*c by ring,pow_add,mul_comm 6, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left pl.le 6) (Nat.lt_size_self c).le
    have a := Nat.pow_le_pow_left h 4
    rw [← pow_mul] at a
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    apply a.trans
    rw [← pow_mul,show 4*l*4=16*l by omega,pow_mul 3 16 l]
    have b : 2^((6*l+c.size)*4) ≤ 2^(25*l) := Nat.pow_le_pow_right (by decide) (by unfold l;omega)
    rw [pow_mul 2 25 l] at b
    exact b.trans (Nat.pow_le_pow_left (by decide : 2^25 ≤ 3^16) l)
  obtain ⟨n,lo,b,h,d⟩ := grow s gap (t:=4*l) (by unfold l;omega)
    (pl.trans_le (Nat.pow_le_pow_right (by decide) (by unfold l;omega))) room
  rw [show 3*(4*l)=6*(2*l) by omega] at b
  have := digits b (by unfold l;omega)
  unfold l at *
  exact ⟨n,by omega,lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : n.size/20 < p.size-1)) (Nat.lt_size.mp (by omega)),h,d⟩

end BitRace.Replay.Composite.DuoStop.Growing
