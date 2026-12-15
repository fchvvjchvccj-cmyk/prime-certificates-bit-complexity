import LucasResident
import LucasRoom
import LucasFocus

/-! 整帧驻留的地址比较、五轨入口和时钟。地址界按程序的所有状态计算。 -/
namespace BitRace.EF.Criterion.LucasNine
open BitRace.Replay BitRace.Replay.Composite Sweep LucasSweep LucasResident
open LucasWatch (Verdict flags done used)
open LucasCache (span)
variable {K N n x v t : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

/-- 旧扫描地址中的列内读写空间也计入可用预算。 -/
theorem bank (hk : 5 ≤ K) :
    131072*(2^K)^25 ≤ Fintype.card (LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) := by
  rw [Fintype.card_prod,LucasStates.pc (A := LucasFive.Old K)]
  have hm : 0 < Fintype.card LucasBridge.Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  rw [show (25:ℕ) = 22+3 by decide,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (LucasRoom.floor hk) (LucasRoom.pcLower K)

theorem space (hn : N ≤ 12) (ht : t+1 ≤ (2^K)^25) :
    (9*(span K N+1)+4)*((2^K)^N*(2^K)^N) + (t+1) ≤ 131072*(2^K)^25 := by
  have h : K < 2^K := Nat.lt_two_pow_self
  have ha : 9*(span K N+1)+4 ≤ 1024*2^K := by
    unfold span bits
    have := Nat.mul_le_mul_left (3*K+1+1) hn
    omega
  have hb : (2^K)^N*(2^K)^N ≤ (2^K)^24 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have hc := Nat.mul_le_mul ha hb
  rw [mul_assoc,← pow_succ',show 24+1=25 by rfl] at hc
  omega

theorem addresses (hk : 5 ≤ K) (hn : N ≤ 12) (ht : t+1 ≤ (2^K)^25) (S : Type) [Fintype S] :
    Fintype.card (Addr K N t S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) ⊕ S) := by
  conv_rhs => rw [Fintype.card_sum]
  apply le_trans _ (Nat.add_le_add_right ((space hn ht).trans (bank hk)) _)
  simp only [LucasResident.Addr,Aux,LucasTrie.Addr,LucasTrie.Cursor,LucasRegister.Reg,LucasTrie.Seed,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    show Fintype.card Verdict = 4 by simp [Verdict]]
  exact le_of_eq (by ring)

theorem lengthFits (hk : 5 ≤ K) : 131071+1 ≤ (2^K)^25 := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 17 ≤ K*25)

noncomputable section
def enter (d : Codec K) (exit : Verdict → S) (fixed : Bool) (f : Verdict) : Addr K N t S :=
  if done f then jump (exit f) else entry d exit false fixed

theorem fromFrame (exit : Verdict → S) (e : Full 16384) (ext : Mont.Ext 16384)
    (d : Codec 16384) (fixed : Bool) (next : S → Cmd (Addr 16384 N t S))
    (pn : 1 < n) (ho : Odd n) (hr : 4*n ≤ (2^16384)^N) (hu : (2^16384)^N ≤ 4*2^16384*n)
    (hx : x < 2*n) (hv : x ≡ (2^16384)^N*v [MOD n]) (miss : Early.auto n = false)
    (r : let j := if done (flags n v) then 0 else used n v t
         ∀ z, z < 2*n → z ≡ (2^16384)^N*v^(2^j) [MOD n] →
         Runs (code d exit false fixed next) (jump (exit (flags n (v^(2^j)))))
           u (stack (ready d N z n) a) b tree) :
    Runs (LucasFocus.program e ext d (enter d exit fixed) (code d exit false fixed next))
      (LucasFocus.go (.begin none)) u (stack (BitRace.Frame.ready e ext N n x) a) b
      (timed (LucasFocus.outward N + LucasFocus.inward N +
        (if done (flags n v) then 0 else fee 16384 N t false fixed)) tree) := by
  rw [timed_add]
  apply LucasFocus.passed e ext d _ _ pn (by omega) miss
  have h : LucasStop.measure d (ready d N x n) = flags n v :=
    LucasStop.measure_input e d (by decide) ho hr hu hx hv 0
  rw [h,enter]
  cases hit : done (flags n v) with
  | true =>
    simp only [hit,ite_true,pow_zero,pow_one,timed] at r ⊢
    exact r x hx hv
  | false =>
    simp only [hit,Bool.false_eq_true,ite_false] at r ⊢
    exact LucasResident.run d exit false fixed next e (by decide) ho hr hu hx hv r
end

theorem prices :
    fee 16384 9 1 false false = 884776 ∧
    fee 16384 9 131071 false false = 1146916 ∧
    fee 16384 9 131071 false true = 884772 ∧
    fee 16384 9 131071 true true = 884774 ∧
    166318246 + LucasFocus.outward 9 + LucasFocus.inward 9 + fee 16384 9 131071 false false + 1 = 169529623 ∧
    166318246 + LucasFocus.outward 9 + LucasFocus.inward 9 + fee 16384 9 131071 false true + 1 = 169267479 ∧
    169529623 < BitRace.CM.V 131072 + 49153 := by decide +kernel

end BitRace.EF.Criterion.LucasNine
