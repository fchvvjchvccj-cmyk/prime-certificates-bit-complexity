import tools.e3.BlockBank

/-! 欧拉函数差值方案的整数阈值与原区间筛构造。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}

def orderIndex (b : ℕ) := Nat.sqrt (b/(b.size+5))-1
def horizon (b : ℕ) := 2^((b-1)/orderIndex b)

theorem scale (hl : 17 ≤ r) :
    5625*(r+6) ≤ 2^r ∧ (6*(r+1))^2 < 2^r := by
  induction r,hl using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    constructor
    · omega
    · nlinarith [ih.2]

theorem limits (hb : 131072 ≤ b) :
    74 ≤ orderIndex b ∧ b^6 < horizon b ∧ horizon b ≤ 2^(b/74) := by
  have sz := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have bound := Nat.lt_size.mp (show b.size-1 < b.size by omega)
  obtain ⟨h1,h2⟩ := scale (by omega : 17 ≤ b.size-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b.size)] at h2
  have idx : 74 ≤ orderIndex b := by
    have : 75 ≤ Nat.sqrt (b/(b.size+5)) := Nat.le_sqrt.mpr
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    unfold orderIndex;omega
  have le : orderIndex b * orderIndex b ≤ b := by
    unfold orderIndex
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
      ((Nat.sqrt_le _).trans (Nat.div_le_self ..))
  have lower : 6*b.size ≤ (b-1)/orderIndex b := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have sq : (6*b.size)^2 < b := by omega
    have : 6*b.size*orderIndex b < b := by
      nlinarith [sq_nonneg (6*(b.size:ℤ)-orderIndex b)]
    omega
  refine ⟨idx,?_,Nat.pow_le_pow_right (by decide)
    ((Nat.div_le_div_left idx (by decide)).trans (Nat.div_le_div_right (Nat.sub_le _ _)))⟩
  apply (Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide : 6 ≠ 0)).trans_le
  rw [← pow_mul,mul_comm b.size]
  exact Nat.pow_le_pow_right (by decide) lower

theorem excludes (H : Subgroup (ZMod n)ˣ) (hn : 1 < n)
    (bad : 2^(n-1)%n ≠ 1) (u : H) (two : (u.val.val : ZMod n) = 2) :
    ¬ Nat.card H ∣ n-1 := by
  rintro ⟨k,eq⟩
  have one : u^(n-1) = 1 := by rw [eq,pow_mul,pow_card_eq_one',one_pow]
  have e := congrArg (fun v : H => v.val.val) one
  change (((u.val)^(n-1) : (ZMod n)ˣ).val) = 1 at e
  rw [Units.val_pow_eq_pow_val,two] at e
  have cong : 2^(n-1) ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using e
  change 2^(n-1)%n = 1%n at cong
  exact bad (cong.trans (Nat.mod_eq_of_lt hn))

theorem pressure (hm : 131072 ≤ M) (hx : 0 < x) (b : ℕ) :
    ∃ n p m, b ≤ n.size ∧ Stress M x n p m ∧
      n.size^6 < horizon n.size ∧ horizon n.size ≤ 2^(n.size/74) ∧
      (∀ a, 0 < a → a ≤ horizon n.size → a.Coprime n) ∧
      (∀ H : Subgroup (ZMod n)ˣ, (∃ u : H, u.val.val = 2) → ¬ Nat.card H ∣ n-1) := by
  obtain ⟨n,p,m,sz,s,no⟩ := Interval.family hm hx b
  have large := s.trap.big
  obtain ⟨_,lo,up⟩ := limits large
  refine ⟨n,p,m,sz,s,lo,up,fun a ha le => ?_,fun H ⟨u,two⟩ => ?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq dv
    exact no q hq.one_lt ((Nat.le_of_dvd ha dv).trans
      (le.trans (up.trans (Nat.pow_le_pow_right (by decide) (by omega)))))
  · exact excludes H (Nat.lt_size.mp (by omega : 1 < n.size) |>.trans' (by decide : 2 ≤ 2^1))
      (s.fails 2 (by decide) (by decide)).2.1 u two

end BitRace.Replay.Composite.Stride
