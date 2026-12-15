import BitRace.Replay.LogPlan
import BitRace.Replay.FocusOriginal

/-! 原长度和短字表在共同前端的逐指令比较。这里只比较到达后继之前的账单，不比较不同底数的后继时间。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion EF.Criterion.Mont EF.Criterion.Sweep Dispatch Marked.MontGuard
variable {b C K : ℕ}

def common (C K b : ℕ) := fee C b + Engine.pack K b (width C b)
def generated (C K b : ℕ) := common C K b + width C b

theorem fewer (hc : C ≤ 32) (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    width C b ≤ WordScan.width b ∧
    common C K b+31*b ≤ baseFee b+Engine.pack K b (WordScan.width b) := by
  obtain ⟨small,lo⟩ := small hc (show 131072 ≤ b by omega)
  have m : width C b+4 + 2*K ≤ WordScan.width b+4 := by unfold WordScan.width;omega
  have g : (width C b+4)/K+2 ≤ (WordScan.width b+4)/K :=
    (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr (by
      rw [add_mul]
      have := Nat.div_mul_le_self (width C b+4) K
      omega)
  let N := limbs b K
  have step : 20*b ≤ Sweep.cost (wide K) N := by
    have fit : b+2 ≤ K*N := (layout hk hb).2.1
    unfold Sweep.cost wide
    nlinarith
  have cut := Nat.mul_le_mul_right (Sweep.cost (wide K) N)
    (show (width C b+4)/K+1+2 ≤ (WordScan.width b+4)/K+1 by omega)
  rw [add_mul _ 2] at cut
  have sw : width C b ≤ WordScan.width b := by omega
  refine ⟨sw,?_⟩
  unfold common baseFee Engine.pack Frame.feedCost
  dsimp only
  unfold N at *
  omega

theorem saved (hc : C ≤ 32) (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    generated C K b + 31*b ≤ fixed K b ∧ 103*(generated C K b+31*b) ≤ b^2 := by
  obtain ⟨w,t⟩ := fewer hc hk hb
  have eq := paid K b
  have up := tight hk hb
  unfold generated
  omega

theorem passes_eval (b : ℕ) : passes b = 10*b-4*b.bits.count true := by
  exact Nat.eq_sub_of_add_eq (passes_exact b)

theorem count_single (j : ℕ) : (2^j:ℕ).bits.count true = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',show 2*2^j=Nat.bit false (2^j) from rfl,
      Nat.bits_append_bit _ _ (fun h => (pow_ne_zero j (by decide) h).elim)]
    simpa using ih

theorem fee_closed (C b : ℕ) :
    fee C b = (10*b-4*b.bits.count true)+(2*b.size+7)+
      ((2*b.size+13+6*C)*b.size*(b.size+1)+21*b.size+30)/3 := by
  rw [fee,passes_eval,← bill_exact,Nat.mul_div_cancel_left _ (by decide)]

end BitRace.Focus.Sample
