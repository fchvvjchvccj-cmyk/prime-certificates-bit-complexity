import BitRace.Replay.OffsetDrift

/-! Center a family on a dyadic square plus the low marked digits.
Two congruences then come from one split of n, without a general
modular inverse or an order computation. -/
namespace BitRace.Offset

def third (b : ℕ) := (b+2)/3
def width (b : ℕ) := 2^third b
def center (n x : ℕ) := (width n.size)^2 + x%width n.size

variable {n w x : ℕ}

theorem layout (hb : 2048 ≤ n.size) :
    64 ≤ width n.size ∧ 4*width n.size^2 ≤ n ∧ n < width n.size^3 := by
  have hh : 6 ≤ third n.size := by unfold third;omega
  unfold width
  refine ⟨(show 64 ≤ 2^6 by decide).trans (Nat.pow_le_pow_right (by decide) hh),?_,?_⟩
  · rw [← pow_mul,show (4:ℕ) = 2^2 by decide,← pow_add]
    apply le_trans _ (Nat.lt_size.mp (by omega : n.size-1 < n.size))
    exact Nat.pow_le_pow_right (by decide) (by unfold third;omega)
  · rw [← pow_mul]
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold third;omega))

theorem center_bounds (hb : 2048 ≤ n.size) (x : ℕ) :
    0 < center n x ∧ center n x + 64*width n.size < n := by
  obtain ⟨lo,mid,_⟩ := layout hb
  have sm := Nat.mod_lt x (by omega : 0 < width n.size)
  unfold center
  have : 0 < width n.size := by omega
  constructor
  · positivity
  · nlinarith

def Pair (n y H : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ ∃ r s : ℤ,
    -(H:ℤ)^2 ≤ r ∧ r ≤ (H:ℤ)^2 ∧ -(H:ℤ)^2 ≤ s ∧ s ≤ (H:ℤ)^2 ∧
    (y:ℤ)+r = 0 ∧ (y:ℤ)*d+s = n ∧ s-(d:ℤ)*r = n

theorem directions (hb : 2048 ≤ n.size) (x : ℕ) :
    Pair n (center n x) (2*width n.size) := by
  let w := width n.size
  let l := x%w
  let v := n%(w^2)
  let d := n/w^2
  have hw : 64 ≤ w := (layout hb).1
  have wp : 0 < w := by omega
  have hp : 0 < w^2 := by positivity
  have hl : l < w := Nat.mod_lt _ wp
  have hv : v < w^2 := Nat.mod_lt _ hp
  have size : n < w*w^2 := by
    have h : n < w^3 := (layout hb).2.2
    rwa [pow_succ'] at h
  have lt : d < w := (Nat.div_lt_iff_lt_mul hp).mpr size
  have dp : 0 < d := Nat.div_pos (by have : 4*w^2 ≤ n := (layout hb).2.1;omega) hp
  have eq : v + d*w^2 = n := Nat.mod_add_div' _ _
  have product : d*l ≤ w^2 := (Nat.mul_le_mul lt.le hl.le).trans_eq (sq _).symm
  have total : w^2+l ≤ (2*w)^2 := by nlinarith
  have rep : center n x = w^2+l := rfl
  have pro : (d:ℤ)*l ≤ (w:ℤ)^2 := by exact_mod_cast product
  have high : (v:ℤ) < (w:ℤ)^2 := by exact_mod_cast hv
  have big : ((center n x):ℤ) ≤ ((2*w:ℕ):ℤ)^2 := by rw [rep];exact_mod_cast total
  have fact : (v:ℤ)+(d:ℤ)*(w:ℤ)^2 = n := by exact_mod_cast eq
  change Pair n (center n x) (2*w)
  refine ⟨d,dp,by omega,-(center n x : ℤ),(v:ℤ)-(d:ℤ)*l,?_,?_,?_,?_,?_,?_,?_⟩
  · exact neg_le_neg big
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · push_cast
    nlinarith [sq_nonneg (w:ℤ)]
  · push_cast
    nlinarith [sq_nonneg (w:ℤ),show 0 ≤ (d:ℤ)*l by positivity]
  · ring
  · rw [rep];push_cast;linear_combination fact
  · rw [rep];push_cast;linear_combination fact

end BitRace.Offset
