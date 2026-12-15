import BitRace.Replay.GridRate

/-! 长投影可占五分之四位宽，使用六倍三角抽样。乘积个数只在证明中选择。 -/

namespace BitRace.ShortOrder.Skew
open Triples Focus.Sample

variable {b s : ℕ}

def cap (b : ℕ) := (4*b+4)/5+4
def span (s : ℕ) := amount 6 s+4

theorem slack (hs : 18 ≤ s) :
    5*(s+11+(trim s+2)*(s-10))+52 ≤ span s := by
  have h : 8*(trim s+2) ≤ 7*s+154 := by unfold trim twoLog;omega
  have m := Nat.mul_le_mul_right (s-10) h
  have e : (7*s+154)*(s-10)+(7*s+154)*10=(7*s+154)*s := by
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  have sq : 32*s ≤ s*s+256 := by
    have g := sq_nonneg ((s:ℤ)-16)
    zify
    nlinarith
  unfold span amount
  nlinarith only [m,e,sq,hs]

theorem shape6 (hb : 131072 ≤ b) :
    ∃ h k, 2^h ≤ k ∧ k ≤ 2^(h+1) ∧ depthSum h k ≤ (b.size-10)*k ∧
      18 ≤ k ∧ span b.size ≤ 49*k ∧ b < span b.size*k ∧ span b.size*k ≤ b+span b.size := by
  have hs := (logarithm hb).1
  let W := span b.size
  let k := b/W+1
  let h := (k-1).size-1
  have lo : 2048 ≤ W := by unfold W span amount;nlinarith
  have up : W ≤ 7*b.size^2 := by unfold W span amount;nlinarith
  have big : b < W*k := Nat.lt_mul_div_succ _ (by omega)
  have sm : W*k ≤ b+W := by rw [show k=b/W+1 from rfl,mul_add,mul_one];gcongr;exact Nat.mul_div_le _ _
  have u : W ≤ 49*k := by
    have f := fourth (show 17 ≤ b.size-1 by omega)
    rw [Nat.sub_add_cancel (by omega)] at f
    have sq : W*W ≤ 49*b := by
      calc
        _ ≤ (7*b.size^2)*(7*b.size^2) := Nat.mul_le_mul up up
        _ = 49*b.size^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (f.trans (Nat.lt_size.mp (by omega)))
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<W)
    nlinarith only [sq,big]
  have top : b/W < 2^(b.size-10) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<W)).mpr
    apply (Nat.lt_size_self b).trans_le
    have eq : 2^b.size = 2^(b.size-10)*(1024:ℕ) := by
      rw [show (1024:ℕ)=(2:ℕ)^10 from rfl,← pow_add,Nat.sub_add_cancel (by omega)]
    rw [eq];exact Nat.mul_le_mul_left _ (by omega)
  have pos := Nat.size_pos.mpr (show 0 < k-1 by omega)
  have le := Nat.size_le.mpr (show k-1 < 2^(b.size-10) by omega)
  have low : 2^h ≤ k-1 := Nat.lt_size.mp (by unfold h;omega)
  have hi : k ≤ 2^(h+1) := by
    rw [show h+1=(k-1).size by unfold h;omega]
    have := Nat.lt_size_self (k-1)
    omega
  have u₁ := Nat.mul_le_mul_right k (show h+1 ≤ b.size-10 by unfold h;omega)
  have de := depthSum_spec (show 2^h ≤ k by omega)
  refine ⟨h,k,by omega,hi,?_,by omega,u,big,sm⟩
  nlinarith only [de,u₁,hi]

theorem grid6 (hb : 131072 ≤ b) :
    ∃ h k, Coupon b (width 6 b) 5 (cap b) h k 2 (trim b.size+2) (twoLog b.size+1) := by
  have hs := (logarithm hb).1
  obtain ⟨h,k,lo,hi,sum,ge,side_le,up,sm⟩ := shape6 hb
  have sa : (b-1).size ≤ b.size := Nat.size_le.mpr
    ((Nat.sub_le _ _).trans_lt (Nat.lt_size_self b))
  have tax : tariff b 5 ≤ b.size+7 := by unfold tariff;omega
  refine ⟨h,k,lo,hi,?_,?_,?_⟩
  · rw [pow_succ]
    have e := scale_log hs
    unfold side amount at e
    unfold width amount
    nlinarith only [e]
  · unfold trim;omega
  have save := Nat.mul_le_mul_right k (slack hs)
  have t := Nat.mul_le_mul_left (trim b.size+2) sum
  have m := Nat.mul_le_mul_right k tax
  have eq : span b.size*k=width 6 b*k+4*k := by unfold span width;ring
  have ex : spill b (width 6 b) k+b = span b.size*k+1 := by
    change span b.size*k+1-b+b=_
    exact Nat.sub_add_cancel (by omega)
  have bound : 5*cap b ≤ 4*b+24 := by unfold cap;omega
  nlinarith only [eq,ex,bound,m,t,save,ge,side_le,sm]

end BitRace.ShortOrder.Skew
