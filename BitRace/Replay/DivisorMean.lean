import BitRace.Replay.HighOrder

/-! 对所有短正整数一次性计算高约数数目的例外集。
    分母按二进制位长分组，平均界由显式编码得到。 -/

namespace BitRace.ShortOrder.Triples

open Finset

variable {A : Finset ℕ} {W w b : ℕ}

def bins (W : ℕ) :=
  (range W).sigma fun j => (range (2^j)) ×ˢ (range (2^(W-j)))

theorem bins_card (W : ℕ) : (bins W).card = W*2^W := by
  unfold bins
  rw [card_sigma]
  calc
    _ = ∑ _j ∈ range W, 2^W := by
      apply sum_congr rfl
      intro j hj
      rw [card_product,card_range,card_range,← pow_add,Nat.add_sub_of_le (mem_range.mp hj).le]
    _ = W*2^W := by rw [sum_const,card_range,smul_eq_mul]

theorem mean (small : ∀ x ∈ A, 0 < x ∧ x < 2^W) :
    ∑ x ∈ A, x.divisors.card ≤ W*2^W := by
  let S := A.sigma fun x => x.divisors
  let encode (x : Σ _i : ℕ, ℕ) : Σ _i : ℕ, ℕ × ℕ :=
    let j := x.2.size-1
    ⟨j,x.2-2^j,x.1/x.2⟩
  have facts {x : Σ _i : ℕ, ℕ} (hx : x ∈ S) :
      x.2.size-1 < W ∧ 2^(x.2.size-1) ≤ x.2 ∧ x.2 < 2^(x.2.size-1+1) ∧
      x.1/x.2 < 2^(W-(x.2.size-1)) ∧ x.1/x.2*x.2 = x.1 := by
    obtain ⟨mem,hm⟩ := mem_sigma.mp hx
    have hd := (Nat.mem_divisors.mp hm).1
    obtain ⟨pos,lt⟩ := small _ mem
    have hlo := Nat.size_pos.mpr (Nat.pos_of_dvd_of_pos hd pos)
    have low : 2^(x.2.size-1) ≤ x.2 := Nat.lt_size.mp (by omega)
    have up : x.2.size ≤ W := Nat.size_le.mpr ((Nat.le_of_dvd pos hd).trans_lt lt)
    have eq := Nat.div_mul_cancel hd
    refine ⟨by omega,low,Nat.size_le.mp (by omega),?_,eq⟩
    by_contra! too
    have h := Nat.mul_le_mul too low
    rw [← pow_add,Nat.sub_add_cancel (by omega),eq] at h
    omega
  rw [← bins_card,← card_sigma]
  apply card_le_card_of_injOn encode
  · intro x hx
    obtain ⟨hj,lo,hi,sm,_⟩ := facts hx
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr hj,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr sm⟩⟩
    rw [pow_succ] at hi
    change x.2-2^(x.2.size-1) < 2^(x.2.size-1)
    omega
  · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy eq
    obtain ⟨_,lo,_,_,xd⟩ := facts hx
    obtain ⟨_,lo',_,_,ye⟩ := facts hy
    have same := congrArg (fun z : Σ _i : ℕ, ℕ × ℕ => z.2.1+2^z.1) eq
    have quotient := congrArg (fun z : Σ _i : ℕ, ℕ × ℕ => z.2.2) eq
    dsimp [encode] at same quotient lo lo' xd ye
    rw [Nat.sub_add_cancel lo,Nat.sub_add_cancel lo'] at same
    subst e
    rw [← xd,← ye,quotient]


def threshold (b : ℕ) := 2^(5+2*b.size)

theorem rare_heavy (room : 2*(w+4) ≤ b)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (heavy : ∀ x ∈ A, threshold b < x.divisors.card) :
    4*b*A.card ≤ 2^w := by
  have total : threshold b*A.card ≤ (w+4)*2^(w+4) := by
    apply le_trans _ (mean small)
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun x hx => (heavy x hx).le)
  have hd : 32*b^2 ≤ threshold b := by
    unfold threshold
    rw [pow_add,mul_comm 2 b.size,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self b).le _)
  have pos : 0 < 8*b := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 32*b^2*A.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right A.card hd).trans total
    _ = 8*(2*(w+4))*2^w := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)

end BitRace.ShortOrder.Triples
