import BitRace.Replay.LogSave

/-! 以闭式复算首个参数的账单，不展开十万余次递归读入。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

open Dispatch
def paidGrid (K C b s w : ℕ) :=
  let N := (b+K+1)/K
  let g := (10*b-4)+(2*s+7)+((2*s+13+6*C)*s*(s+1)+21*s+30)/3
  g+(5*N+(w+4)/K+7)*((20*K+8)*N+4)+(11*b+w+18+3*(5*K+2)*N)

theorem on_power (C K j : ℕ) :
    common C K (2^j) = paidGrid K C (2^j) (j+1) (amount C (j+1)) := by
  have sz : (2^j:ℕ).size=j+1 := by
    have lo := Nat.lt_size.mpr (le_refl ((2:ℕ)^j))
    have hi : (2^j:ℕ).size ≤ j+1 := Nat.size_le.mpr
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega
  rw [common,fee_closed,count_single,sz,width,sz]
  simp only [paidGrid,Engine.pack,Frame.feedCost,Frame.turnCost,
    EF.Criterion.Mont.wide,Marked.MontGuard.limbs,Marked.MontGuard.total_eq,
    EF.Criterion.Sweep.cost]
  ring

theorem at_boundary : common 3 16384 (2^17)=158331456 := by
  rw [on_power]
  norm_num [paidGrid,amount]

theorem word_on_power (C j : ℕ) : width C (2^j) = amount C (j+1) := by
  have sz : (2^j:ℕ).size=j+1 := by
    have lo := Nat.lt_size.mpr (le_refl ((2:ℕ)^j))
    have hi : (2^j:ℕ).size ≤ j+1 := Nat.size_le.mpr
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega
  rw [width,sz]

theorem generated_of {C K b m w g v l : ℕ}
    (a : common C K b=m) (h : width C b=w) (z : fixed K b=v)
    (i : m+w=g) (j : g+l=v) :
    width C b=w ∧ generated C K b=g ∧ generated C K b+l=fixed K b := by
  rw [generated,a,h,z,i,j]
  simp

theorem boundary_gen :
    width 3 (2^17)=1027 ∧ generated 3 16384 (2^17)=158332483 ∧
    generated 3 16384 (2^17)+7985763=fixed 16384 (2^17) := by
  have w : width 3 (2^17)=1027 := (word_on_power 3 17).trans (by norm_num [amount])
  have h : fixed 16384 (2^17) = 166318246 := by
    rw [compressed]
    norm_num [Marked.MontGuard.limbs,WordScan.width,
      EF.Criterion.Sweep.cost,EF.Criterion.Mont.wide]
  exact generated_of (g := 158332483) (l := 7985763) at_boundary w h (by decide) (by decide)

end BitRace.Focus.Sample
