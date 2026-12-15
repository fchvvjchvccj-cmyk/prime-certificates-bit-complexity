import BitRace.Replay.SpillWord
import BitRace.Replay.LogPlan

/-! 抽样器取三倍三角宽。仅在证明中选取乘积个数和矩阈值，不在机器上搜索。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

open Focus.Sample
def twoLog (s : ℕ) := (s+30)/4
def trim (s : ℕ) := (s+12+3*twoLog s)/2
def side (s : ℕ) := amount 3 s+4

theorem fourth (hs : 17 ≤ h) : (h+1)^4 ≤ 2^h := by
  induction h, hs using Nat.le_induction with
  | base => decide
  | succ h g ih =>
    rw [pow_succ 2]
    have m := Nat.mul_le_mul_right h g
    have u := Nat.mul_le_mul_right (h^2) g
    have v := Nat.mul_le_mul_right (h^3) g
    nlinarith

theorem scale_log (hs : 18 ≤ h) : 2*side h ≤ 2^twoLog h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases big : 22 ≤ h
    · have g := ih (h-4) (by omega) (by omega)
      let s := h-4
      have low : 18 ≤ s := by unfold s;omega
      have m := Nat.mul_le_mul_right s low
      have eq : h=s+4 := by unfold s;omega
      have d : twoLog h = twoLog s + 1 := by unfold twoLog s;omega
      rw [d,pow_succ]
      have step : side h ≤ 2*side s := by
        rw [eq]
        unfold side amount
        nlinarith
      have v : 2*side s ≤ 2^twoLog s := g
      omega
    interval_cases h <;> decide

theorem scale_slack (hs : 18 ≤ h) :
    3*(h+11+trim h*(h-10))+17 ≤ side h := by
  have m : 8*trim h ≤ 7*h+138 := by unfold trim twoLog;omega
  have l := Nat.mul_le_mul_right (h-10) m
  have eq : h-10+10=h := by omega
  have val : (7*h+138)*(h-10)+((7*h+138)*10)=(7*h+138)*h := by rw [← mul_add,eq]
  have sq : 68*h ≤ h*h+1156 := by
    have g : 0 ≤ ((h:ℤ)-34)^2 := sq_nonneg _
    zify
    nlinarith
  unfold side amount
  nlinarith only [l,val,sq]

end BitRace.ShortOrder.Triples
