import BitRace.Replay.StretchPairExit

/-! Accounting for the short-circuit decision on an arbitrary residual
primality test. On a hit neither correctness nor fuel is needed of the
unused residual program. All assumptions are explicit. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux
open Replay

variable {K J n x u m : ℕ} {S T : Type}
  {A : Adapter Slot K u m} {B : Batch K m u (Unit ⊕ S) T} {j : Slot}
  {w a b : Bits} {P : S → Cmd S}

def verdict (v : Result) (answer : Bool) := if v = .reject then false else answer

def spent (u m K J n x : ℕ) (j : Slot) (t : ℕ) :=
  ticks u m K J n x + (if inspect K J n x j = .reject then 0 else t)

theorem timed_stage (exec : Executes A B j) (go : Bool → S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {t : ℕ} {answer : Bool}
    (r : inspect K J n x j ≠ .reject →
      Runs P (go (hasOrbit (inspect K J n x j))) w (stack (Trim.frame A.raw J n x) a) b
        (timed t (.halt answer))) :
    Runs (stage A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (spent u m K J n x j t) (.halt (verdict (inspect K J n x j) answer))) := by
  have h := exit_trace exec go hk big odd width hx src r
  rw [spent,timed_add,verdict]
  rw [after] at h
  split <;> rename_i hit
  · rw [ite_eq_left hit] at h
    exact h
  · rw [ite_eq_right hit] at h
    exact h

theorem sound_iff (big : 152 < 2^K) {answer : Bool}
    (remaining : inspect K J n x j ≠ .reject → (answer = true ↔ n.Prime)) :
    verdict (inspect K J n x j) answer = true ↔ n.Prime := by
  rw [verdict]
  split
  · rename_i hit
    exact iff_of_false (by decide) (reject_safe big hit)
  · exact remaining (by assumption)

theorem stage_cap {t : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (width : J = (n.size+K+1)/K)
    (fuel : inspect K J n x j ≠ .reject → t ≤ 5*nineteen K J + (3*n.size^2)/200) :
    spent (5*K+1) (19*(3*K+1)+K+2) K J n x j t ≤ 16*n.size^2/25 := by
  apply six_with_fuel hk hb width
  split
  · exact Nat.zero_le _
  · exact fuel (by assumption)

end BitRace.PowerClass.Stretch.Nineteen.Mux
