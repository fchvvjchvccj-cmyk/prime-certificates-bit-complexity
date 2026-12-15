import RaceJacobiFamily

/-! 比较同一次实际可达的雅可比约简。只收费连续除二之间的中间分子。
    全部位置必须互不重叠，未曾写回的字段不能拿来证明下界。 -/

namespace BitRace.PlusTrace.Strip

open Finset Prefix Replay EF.Criterion.Sweep

variable {m t : ℕ}

def value (m i : ℕ) := 2^(m-i)*rep m

theorem lengths (hm : 0 < m) (i : ℕ) :
    (value m i).size = m-i+m := by
  have hh : 0 < rep m := Nat.size_pos.mp (by rw [bits];omega)
  unfold value
  generalize m-i = j
  induction j with
  | zero => rw [pow_zero,one_mul,bits,zero_add]
  | succ j ih =>
    rw [pow_succ',mul_assoc,EF.Criterion.Binary.half_size (by positivity : 0 < 2*(2^j*rep m)),
      Nat.mul_div_cancel_left _ (by decide)]
    omega

/-- 分子每右移一位就先写回再读出，按真实指令位置逐位付费。 -/
def Materialized (m t : ℕ) : Prop :=
  ∃ slots : ℕ → Finset (Fin t),
    (↑(range m) : Set ℕ).PairwiseDisjoint slots ∧
    ∀ i ∈ range m, 2*(value m i).size ≤ (slots i).card

theorem necessary (hm : 0 < m) (paid : Materialized m t) : 3*m^2 + m ≤ t := by
  obtain ⟨slots,hs,hp⟩ := paid
  let f (i : ℕ) := (value m i).size
  have he (i : ℕ) (hi : i ∈ range m) : f i + f (m-1-i) = 3*m+1 := by
    have := mem_range.mp hi
    unfold f
    rw [lengths hm,lengths hm]
    omega
  have hsum := sum_const_nat (s := range m) he
  rw [sum_add_distrib,sum_range_reflect,← two_mul,card_range] at hsum
  have hb := sum_le_sum hp
  rw [← mul_sum,← card_biUnion hs] at hb
  have hc := card_le_univ ((range m).biUnion slots)
  rw [Fintype.card_fin] at hc
  calc
    _ = m*(3*m+1) := by ring
    _ = 2*∑ i ∈ range m, f i := hsum.symm
    _ ≤ t := hb.trans hc

theorem tooSlow (hm : 64 ≤ m) (paid : Materialized m t) :
    CM.V (rep (2*m+1)).size < t ∧ CM.U (rep (2*m+1)).size < t := by
  rw [bits]
  have h : CM.U (2*m+1) < t := by
    nlinarith [CM.U_upper (2*m+1),necessary (by omega) paid]
  exact ⟨(CM.V_le_U _).trans_lt h,h⟩

/-- 同一族的第一次奇数交换后用实际控制器直接略过连续零。
    对齐、得到差和后继的费用仍由调用者承担。 -/
theorem fused {S : Type} {M : S → Cmd S} {q : Bool → S} {x a b : Bits}
    {d : Bool} {tree : Tree} (hm : 2 ≤ m)
    (h : Runs M (q (walk (minus (top (rep (2*m+1)) m)) d (m+1))) x
      ((rep m).bits ++ a) b tree) :
    Runs (table M q) (.inl (.read (minus (top (rep (2*m+1)) m)) d)) x
      (((rep (2*m+1) - top (rep (2*m+1)) m).bits) ++ a) b (timed (m+3) tree) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he,ho,_⟩ := reached hm
  rw [he]
  exact run ho h

/-- 新的模 24 分流使以上整族不再进入二分选参。 -/
theorem bypass (hm : 0 < m) :
    rep (2*m+1) % 24 = 7 ∧ pick (rep (2*m+1)) = (3,0) := by
  have hh : (2:ℕ)^(2*m+1) % 24 = 8 := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [show 2*(m+1)+1 = 2*m+1+2 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have he := inc (2*m+1)
  have hr : rep (2*m+1) % 24 = 7 := by omega
  exact ⟨hr,by simp [pick,hr]⟩

end BitRace.PlusTrace.Strip
