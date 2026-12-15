import BitRace.FiberRace

/-! Choose k and a together so the largest k-fold product sits
just below the input. There is less than k bits of rounding loss. -/
namespace BitRace.ShortSeeds.Gap

def slots (b : ℕ) := (b/(b.size+5)).sqrt - 1
def bits (b : ℕ) := (b-1)/slots b
def cutoff (b : ℕ) := 2^bits b

variable {b n : ℕ}

theorem room (hb : 2048 ≤ b) :
    6 ≤ slots b ∧ 32 ≤ bits b ∧ bits b < b-1 ∧
    bits b*slots b < b ∧ b ≤ bits b*slots b + slots b ∧
    (b.size+5)*(slots b+1) ≤ bits b := by
  let k := slots b
  let d := b.size+5
  have dp : 0 < d := by unfold d;omega
  have lg := AffineBox.log_small _ hb
  have big : 7 ≤ (b/d).sqrt := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le dp).mpr
    unfold d
    omega
  have ke : k+1 = (b/d).sqrt := by unfold k slots d at *;omega
  have ks : 6 ≤ k := by omega
  have kp : 0 < k := by omega
  have first : (k+1)*(k+1)*d ≤ b := by
    apply (Nat.le_div_iff_mul_le dp).mp
    rw [ke]
    exact Nat.sqrt_le _
  have lo : d*(k+1) ≤ bits b := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    have leak : 0 < (k+1)*d := by positivity
    have eq : (k+1)*(k+1)*d = d*(k+1)*k+(k+1)*d := by ring
    omega
  have hi : bits b*k ≤ b-1 := Nat.div_mul_le_self _ _
  have cap : b-1 < (bits b+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at cap
  have base : 5 ≤ d := by unfold d;omega
  have lim := (Nat.mul_le_mul base (by omega : 7 ≤ k+1)).trans lo
  have wide := Nat.mul_le_mul_left (bits b) ks
  change 6 ≤ k ∧ 32 ≤ bits b ∧ bits b < b-1 ∧ bits b*k < b ∧
    b ≤ bits b*k + k ∧ d*(k+1) ≤ bits b
  omega

theorem size (hb : 2048 ≤ n.size) (odd : Odd n) : (2^bits n.size)^slots n.size < n := by
  obtain ⟨_,_,_,w,_,_⟩ := room hb
  rw [← pow_mul]
  apply (Nat.lt_size.mp w).lt_of_ne
  intro eq
  have pos : 0 < bits n.size*slots n.size := Nat.mul_pos (by have := (room hb).2.1;omega) (by have := (room hb).1;omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have := Nat.odd_iff.mp odd
  rw [← eq,ht,pow_succ] at this
  omega

theorem bound (hb : 2048 ≤ b) : 12*bits b*slots b ≤ 2^(b.size+4) ∧ b.size+4 ≤ bits b := by
  obtain ⟨_,_,_,fit,_,base⟩ := room hb
  rw [mul_add,mul_one] at base
  rw [pow_add,mul_assoc]
  have := Nat.lt_size_self b
  omega

theorem cost {D : ℕ} (hb : 2048 ≤ n.size)
    (lower : (2^bits n.size)^slots n.size ≤ (12*bits n.size*slots n.size)^slots n.size * D) :
    n*n.size < cutoff n.size*D := by
  let a := bits n.size
  let k := slots n.size
  let r := n.size.size
  obtain ⟨_,_,_,_,close,base⟩ := room hb
  have exp : n.size+r+(r+4)*k ≤ a+a*k := by
    change n.size ≤ a*k+k at close
    change (r+5)*(k+1) ≤ a at base
    rw [mul_add,mul_one,add_mul] at base
    rw [add_mul]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := (2^(r+4))^k)
  calc
    _ < (2^(r+4))^k * (2^n.size*2^r) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)) (by positivity)
    _ = 2^((r+4)*k+(n.size+r)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ 2^(a+a*k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^a*(2^a)^k := by rw [pow_add,pow_mul]
    _ ≤ 2^a*((2^(r+4))^k*D) := Nat.mul_le_mul_left _ (lower.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bound hb).1 _)))
    _ = _ := by unfold cutoff a;ring

end BitRace.ShortSeeds.Gap
