import BitRace.Replay.OffsetFour
import BitRace.Replay.OffsetCenter

/-! Two independent families of exact product identities at
one marked center. Row existence alone is not a primality test. -/
namespace BitRace.Offset

variable {n y H : ℕ}

def shift (b : ℕ) := 2*third b-(WordScan.width b+3)
def full (n : ℕ) (z : Bits) := Marked.base z * 2^shift n.size

theorem shifted (hb : 2048 ≤ n.size) {z : Bits} (len : z.length = WordScan.width n.size) :
    width n.size^2 ≤ full n z ∧ full n z < 2*width n.size^2 := by
  obtain ⟨lo,hi⟩ := Marked.interval z
  rw [len] at lo hi
  have a := Nat.mul_le_mul_right (2^shift n.size) lo
  have b := Nat.mul_lt_mul_of_pos_right hi (by positivity : 0 < (2:ℕ)^shift n.size)
  rw [← pow_add,show WordScan.width n.size+3+shift n.size = third n.size*2 by
    unfold shift third WordScan.width;omega,pow_mul] at a
  rw [← pow_add,show WordScan.width n.size+4+shift n.size = third n.size*2+1 by
    unfold shift third WordScan.width;omega,pow_succ',pow_mul] at b
  exact ⟨a,b⟩

theorem full_bounds (hb : 2048 ≤ n.size) {z : Bits} (len : z.length = WordScan.width n.size) :
    0 < full n z ∧ full n z + 64*width n.size < n := by
  obtain ⟨low,mid,_⟩ := layout hb
  obtain ⟨a,b⟩ := shifted hb len
  have : 0 < width n.size := by omega
  constructor
  · exact lt_of_lt_of_le (by positivity) a
  · nlinarith

theorem full_pair (hb : 2048 ≤ n.size) {z : Bits} (len : z.length = WordScan.width n.size) :
    Pair n (full n z) (2*width n.size) := by
  let w := width n.size
  let y := full n z
  obtain ⟨a,b⟩ := shifted hb len
  obtain ⟨_,mid,up⟩ := layout hb
  have pos : 0 < y := (full_bounds hb len).1
  have le : y ≤ n := by unfold y;omega
  have size : n < w*y := by
    rw [pow_succ'] at up
    exact up.trans_le (Nat.mul_le_mul_left _ a)
  have low : 0 < n/y := Nat.div_pos le pos
  have high : n/y < w := (Nat.div_lt_iff_lt_mul pos).mpr size
  have small : y ≤ (2*w)^2 := by unfold w y;nlinarith
  have rem := Nat.mod_lt n pos
  have ly : (y:ℤ) ≤ ((2*w:ℕ):ℤ)^2 := by exact_mod_cast small
  have lr : ((n%y:ℕ):ℤ) ≤ ((2*w:ℕ):ℤ)^2 := by exact_mod_cast (rem.le.trans small)
  have eq : (y:ℤ)*((n/y:ℕ):ℤ)+((n%y:ℕ):ℤ) = n := by
    exact_mod_cast (Nat.div_add_mod n y)
  change Pair n y (2*w)
  refine ⟨n/y,low,by omega,-(y:ℤ),((n%y:ℕ):ℤ),neg_le_neg ly,?_,?_,lr,by ring,eq,?_⟩
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · linear_combination eq

def Four.error (y : ℕ) (w : Four) :=
  ((y:ℤ)+w.a)*(y+w.b)-((y:ℤ)+w.c)*(y+w.e)

def independent (a b : Four) := a.slope*b.constant-b.slope*a.constant

def Double (n y H : ℕ) (a b : Four) : Prop :=
  a.Small H ∧ b.Small H ∧ a.Distinct ∧ b.Distinct ∧
  a.error y = 0 ∧ b.error y = n ∧ independent a b = n

theorem realize (h : Pair n y H) :
    ∃ a b, Double n y H a b := by
  obtain ⟨d,pos,le,r,s,rl,rh,sl,sh,zero,one,delta⟩ := h
  obtain ⟨a,sa,da,ma,ca⟩ := four (d := 1) (by decide) (by omega : 1 ≤ (H:ℤ)) rl rh
  obtain ⟨b,sb,db,mb,cb⟩ := four (d := (d:ℤ)) (by omega) (by omega : (d:ℤ) ≤ H) sl sh
  refine ⟨a,b,sa,sb,da,db,?_,?_,?_⟩
  · rw [Four.error,identity,ma,ca,mul_one,zero]
  · rw [Four.error,identity,mb,cb,one]
  · rw [independent,ma,mb,ca,cb,one_mul,delta]

theorem both (hb : 2048 ≤ n.size) {z : Bits} (len : z.length = WordScan.width n.size) :
    (∃ a b, Double n (full n z) (2*width n.size) a b) ∧
    (∃ a b, Double n (center n (Marked.base z)) (2*width n.size) a b) :=
  ⟨realize (full_pair hb len), realize (directions hb _)⟩

theorem congruent {a b : Four} (h : Double n y H a b) :
    a.Holds (y : ZMod n) ∧ b.Holds (y : ZMod n) := by
  have left := congrArg (fun t : ℤ => (t : ZMod n)) h.2.2.2.2.1
  have right := congrArg (fun t : ℤ => (t : ZMod n)) h.2.2.2.2.2.1
  simp only [Four.error,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_zero,
    ZMod.natCast_self,sub_eq_zero] at left right
  exact ⟨left,right⟩

theorem no_common_lift {a b : Four} (pos : 0 < n) (h : Double n y H a b) (g : ℚ) :
    ¬ (g*a.slope+(a.constant : ℚ) = 0 ∧ g*b.slope+(b.constant : ℚ) = 0) := by
  rintro ⟨u,v⟩
  have de := h.2.2.2.2.2.2
  have eq : (a.slope:ℚ)*b.constant-(b.slope:ℚ)*a.constant = n := by
    unfold independent at de
    exact_mod_cast de
  have bad : (n:ℚ) = 0 := by linear_combination (a.slope : ℚ)*v - (b.slope : ℚ)*u - eq
  exact (by positivity : 0 < (n:ℚ)).ne' bad

end BitRace.Offset
