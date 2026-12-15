import RaceCoverCount

/-! 只在计数界不足时再取一个最小素因子。不预先生成完整因子表。 -/
namespace BitRace.PlusTrace.Cover
variable {n r b i : ℕ} {l : List ℕ}

def Enough (n r : ℕ) (l : List ℕ) := 16*n.size*volume n r l ≤ n-1

theorem exp (hi : 12 ≤ i) : 16*(3*i+3) < 2^(i-2) := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i+1-2=i-2+1 by omega,pow_succ]
    omega

theorem space (hb : 36 ≤ b) : 16*b*2^(2*((b+2)/3)) < 2^(b-1) := by
  by_cases he : b=36
  · subst b;decide
  let i := (b-1)/3
  have hi : 12 ≤ i := by unfold i;omega
  have hs := exp hi
  have hu : 16*b < 2^(i-2) := by
    have : b ≤ 3*i+3 := by unfold i;omega
    omega
  apply (Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < 2^(2*((b+2)/3)))).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold i;omega)

theorem fits (hn : 36 ≤ n.size) : 16*n.size*radius n^2 ≤ n-1 := by
  have hs : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  rw [radius,← pow_mul,mul_comm _ 2]
  have := space hn
  omega

theorem enoughOne (hn : 36 ≤ n.size) (l : List ℕ) : Enough n 1 l := by
  unfold Enough volume
  rw [one_mul]
  apply le_trans _ (fits hn)
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left _ _))

def pick (n r : ℕ) (l : List ℕ) : ℕ × List ℕ :=
  if _h : r≤1 ∨ 16*n.size*volume n r l ≤ n-1 then (r,l)
  else pick n (r/r.minFac) (r.minFac::l)
termination_by r
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem picked (hn : 36 ≤ n.size) (h : Part n r l) :
    Part n (pick n r l).1 (pick n r l).2 ∧ Enough n (pick n r l).1 (pick n r l).2 := by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r ih =>
    rw [pick]
    split
    next hs =>
      refine ⟨h,?_⟩
      rcases hs with hs|hs
      · have hm : 2^35 ≤ n := Nat.lt_size.mp (by omega)
        have hr : 0<r := Nat.pos_of_mul_pos_right (by rw [←h.split];omega : 0<r*l.prod)
        have : r=1 := by omega
        subst r;exact enoughOne hn l
      · exact hs
    next hs =>
      have hp := Nat.minFac_prime (by omega : r≠1)
      refine ih _ (Nat.div_lt_self (by omega) hp.one_lt) ?_
      constructor
      · rw [List.prod_cons,← mul_assoc,Nat.div_mul_cancel (Nat.minFac_dvd _),← h.split]
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hp
        · exact h.prime t ht

def parts (n : ℕ) := pick n (n-1) []

theorem parts_spec (hn : 36 ≤ n.size) :
    Part n (parts n).1 (parts n).2 ∧ Enough n (parts n).1 (parts n).2 :=
  picked hn ⟨by simp,by simp⟩

theorem length_bound (hn : 1<n) (h : Part n r l) : l.length < n.size := by
  have hl : 2^l.length ≤ l.prod := by
    have hp := h.prime
    clear h
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ,mul_comm _ 2]
      exact Nat.mul_le_mul (hp q (by simp)).two_le (ih fun t ht => hp t (by simp [ht]))
  have hr : 0<r := Nat.pos_of_mul_pos_right (by rw [←h.split];omega : 0<r*l.prod)
  exact Nat.lt_size.mpr (hl.trans ((Nat.le_mul_of_pos_left l.prod hr).trans (by rw [←h.split];omega)))

end BitRace.PlusTrace.Cover
