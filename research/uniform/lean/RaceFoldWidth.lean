import RaceFoldRate

/-! 按每层还能容纳的最大字长给约数阈值定价，向上取整后只读足够多的随机位。 -/
namespace BitRace.PlusTrace.Fold
open Solo

def need (b D g h : ℕ) :=
  taxBits b+(taxBits b+g+(word b h).size)*h+D/2^h+1

def room (b D g h : ℕ) := (need b D g h+g)*2^h < b

instance (b D g h : ℕ) : Decidable (room b D g h) := by unfold room;infer_instance

def depth (b D g : ℕ) := Nat.findGreatest (room b D g) b.size
def width (b D g : ℕ) := need b D g (depth b D g)

variable {b D g h n : ℕ} {c : Job}

theorem fit (hr : room b D g h) : Fits b D (need b D g h) g h := by
  have hp : 0<(2:ℕ)^h := by positivity
  have hl : need b D g h+g ≤ word b h := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold room at hr;omega
  have hc : cut b (need b D g h) g ≤ taxBits b+g+(word b h).size :=
    Nat.add_le_add_left (Nat.size_le_size hl) _
  refine ⟨Nat.succ_pos _,hr,?_⟩
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right h hc) (taxBits b))) D |>.trans ?_)
  have hd : D < (D/2^h+1)*2^h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  unfold need
  rw [Nat.add_assoc _ (D/2^h) 1,add_mul _ (D/2^h+1)]
  exact Nat.add_le_add_left hd.le _

theorem choose (hh : h ≤ b.size) (hr : room b D g h) :
    Fits b D (width b D g) g (depth b D g) :=
  fit (Nat.findGreatest_spec hh hr)

def limit (b : ℕ) := (2*b+2)/3+4

theorem exponent (h : Valid n c) (hq : n<c.Q^3) :
    c.E.size ≤ (2*n.size+2)/3 := by
  apply Nat.size_le.mpr
  have hn := h.large
  have hh : c.E^3 < n^2 := by
    have hs := Nat.pow_lt_pow_left (show c.E*c.Q<n by rw [←h.split];omega)
      (by decide : 3 ≠ 0)
    rw [mul_pow] at hs
    apply Nat.lt_of_mul_lt_mul_right (a:=n)
    calc
      c.E^3*n ≤ c.E^3*c.Q^3 := Nat.mul_le_mul_left _ hq.le
      _ < n^2*n := by rwa [← pow_succ]
  have hw := Nat.lt_size_self n
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  apply hh.trans
  have ht := Nat.pow_lt_pow_left hw (by decide : 2≠0)
  rw [← pow_mul] at ht
  rw [← pow_mul]
  exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))


theorem ready (hb : 192≤b) (hd : D ≤ limit b) (hg : g ≤ 7) :
    Fits b D (width b D g) g (depth b D g) := by
  apply choose (Nat.zero_le _)
  have ht : taxBits b ≤ b.size+4 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self b
    omega
  have := log_control hb
  unfold limit at hd
  simp only [room,need,mul_zero,add_zero,pow_zero,Nat.div_one,mul_one]
  omega

end BitRace.PlusTrace.Fold
