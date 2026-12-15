import RaceSoloRatio

/-! 按指数和失败预算选择随机字宽。比值界和直接计数两条路径都使用正整数区间。 -/
namespace BitRace.PlusTrace.Solo
variable {n p : ℕ} {c : Job}

def scale (n : ℕ) := 8*n.size
def goal (n : ℕ) (c : Job) := scale n*c.E
def target (n : ℕ) (c : Job) := (2*(scale n)^2)^2*c.E
def wide (n : ℕ) (c : Job) := (goal n c-1).size
def slim (n : ℕ) (c : Job) := ((target n c-1).size+1)/2
def width (n : ℕ) (c : Job) :=
  if 2*slim n c < n.size-1 then min (wide n c) (slim n c) else wide n c

theorem direct (n : ℕ) (c : Job) : goal n c ≤ 2^wide n c := by
  have := Nat.lt_size_self (goal n c-1)
  unfold wide;omega

theorem square (n : ℕ) (c : Job) : target n c ≤ (2^slim n c)^2 := by
  have hv := Nat.lt_size_self (target n c-1)
  rw [← pow_mul]
  apply le_trans (show target n c ≤ 2^(target n c-1).size by omega)
  exact Nat.pow_le_pow_right (by decide) (by unfold slim;omega)

theorem wide_le (h : Valid n c) (hs : 16*n.size ≤ c.Q) : wide n c ≤ n.size-1 := by
  have hb : 0<n.size := Nat.size_pos.mpr (by have := h.large;omega)
  have hn := Nat.lt_size_self n
  have he : 2^(n.size-1)*2 = 2^n.size := by rw [← pow_succ,Nat.sub_add_cancel hb]
  have hv : 2*goal n c ≤ n-1 := by
    rw [h.split,goal,scale,← mul_assoc,← mul_assoc,mul_comm c.E]
    exact Nat.mul_le_mul_right _ hs
  rw [wide,Nat.size_le]
  have : 0<2^(n.size-1) := by positivity
  omega

theorem width_le (h : Valid n c) (hs : 16*n.size ≤ c.Q) : width n c ≤ n.size-1 := by
  have hw := wide_le h hs
  unfold width
  split <;> omega

theorem width_pos (h : Valid n c) (hb : 36 ≤ n.size) : 0<width n c := by
  have hu : 1<scale n := by unfold scale;omega
  have hp := h.period
  have hg : 1<goal n c := hu.trans_le (Nat.le_mul_of_pos_right _ hp)
  have ht : 1<target n c := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hp)
    have : 0<scale n := by omega
    exact Nat.one_lt_pow (by decide) (by nlinarith)
  have hg' := Nat.size_pos.mpr (by omega : 0<goal n c-1)
  have ht' := Nat.size_pos.mpr (by omega : 0<target n c-1)
  unfold width wide slim
  split <;> omega

theorem single [Fact p.Prime] (h : Valid p c) (hs : 16*p.size ≤ c.Q) (hb : 36 ≤ p.size) :
    scale p*(bad p c (2^width p c)).card ≤ 2^width p c := by
  have hp := (Fact.out : p.Prime)
  have hl : 2^(p.size-1)<p := by
    have hle : 2^(p.size-1)≤p := Nat.lt_size.mp (by omega)
    by_contra! hh
    have he := le_antisymm hle hh
    have hx : 2 ∣ p := he ▸ dvd_pow_self 2 (by omega : p.size-1≠0)
    have := (hp.dvd_iff_eq (by decide : 2≠1)).mp hx
    have := Nat.lt_size.mp (by omega : 35<p.size)
    omega
  have hw : 2^width p c < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (width_le h hs)) hl
  by_cases he : width p c=wide p c
  · have hm : bad p c (2^width p c) ⊆ bad p c (p-1) := by
      intro i hi
      obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl (by omega) hi,ht⟩
    have hx := Finset.card_le_card hm
    rw [exactBad h] at hx
    apply (Nat.mul_le_mul_left _ hx).trans
    rw [he];exact direct _ _
  · have ht : 2*slim p c < p.size-1 := by
      by_contra ht
      simp [width,ht] at he
    have hh : width p c=slim p c := by rw [width,ite_eq_left ht] at he ⊢;omega
    rw [hh]
    apply dense h _ (by unfold scale;omega) (square _ _)
    rw [←pow_mul,mul_comm]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ht.le) hl

end BitRace.PlusTrace.Solo
