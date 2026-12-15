import BitRace.Replay.Continuation

/-! The only remaining times to supply are for large odd inputs on
which the actual guard continues. Every other path is already covered. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep
open Marked.MontGuard

variable {K M Q : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- This is an absolute allowance on the remaining program.
It excludes scanning, preparation, the guard and the final halt.
The tolerance c is a constant, independent of input and word. -/
def Allow (Q n c : ℕ) := ∀ z, reached K M n z →
  Q*J.steps n z + n.size^2 ≤ Q*(CM.V n.size + c)

def Slope (Q n : ℕ) := ∀ z, reached K M n z →
  3*Q*J.steps n z + 3*n.size^2 ≤ 2*Q*n.size^2

theorem of_slope {n c : ℕ} (hb : 2048 ≤ n.size) (h : J.Slope Q n) : J.Allow Q n c := by
  intro z hz
  have h1 := Nat.mul_le_mul_left Q (CM.two_sq_lt_three_V hb).le
  nlinarith only [h z hz,h1,Nat.zero_le (Q*c)]

theorem charge {n c : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K) (hb : M ≤ n.size) (h : J.Allow Q n c) :
    (J.core hk hm).Deadline n c := by
  intro z len
  have base : 2048 ≤ n.size := by omega
  have vs := CM.two_sq_lt_three_V base
  have fast : n.size^2 ≤ Q*(CM.V n.size + c) := by
    have hg := Nat.mul_le_mul_right (CM.V n.size + c) hq
    omega
  change 2*n.size + 2*WordScan.width n.size + J.work n z + 7 ≤ CM.V n.size + c
  rw [work,ite_eq_right (not_lt.mpr hb)]
  by_cases ho : Odd n
  · rw [ite_eq_left ho]
    have lo := Nat.size_le_size (Frame.raw_base base len).2.le
    have share := Frame.share hk fits (hm.trans hb) lo
    have paid : Q*J.charged n z + n.size^2 ≤ Q*(CM.V n.size + c) := by
      unfold charged
      split
      · simpa using fast
      next live => exact h z ⟨hb,ho,len,Bool.eq_false_iff.mpr live⟩
    have sum : 2*n.size + 2*WordScan.width n.size +
        (6*n.size+3 + (preCost K n z + J.charged n z)) + 7 ≤
        (Frame.full K n (Marked.base z) + (6*n.size+3)) + J.charged n z := by
      have := WordScan.width_pos n.size
      unfold Frame.full Frame.prefixFee preCost
      omega
    apply le_trans sum
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Q)
    rw [mul_add]
    omega
  · rw [ite_eq_right ho]
    have w := WordScan.width_small (b := n.size) (by omega)
    have p : 2048*n.size ≤ n.size^2 := by nlinarith
    omega

theorem no_even_prime {n : ℕ} (hp : n.Prime) (hs : 2048 ≤ n.size) : Odd n := by
  apply hp.eq_two_or_odd'.resolve_left
  intro h
  have : n.size ≤ 2 := Nat.size_le.mpr (by omega)
  omega

theorem core_yes (hk : 16384 ≤ K) (hm : 8*K ≤ M) {n : ℕ} {z : Bits}
    (big : M ≤ n.size) (len : z.length = WordScan.width n.size) :
    (J.core hk hm).yes n z = true ↔ reached K M n z ∧ J.yes n z = true := by
  change J.answer n z = true ↔ _
  simp [answer,acceptLarge,reached,big,len,not_lt.mpr big,and_assoc]

end BitRace.Dispatch.Job


/-! Uniform coverage is paid only on the large odd path. The continuation
may use any sound criterion. It does not need to compute the order. -/
namespace BitRace.Dispatch

open Marked.MontGuard ShortOrder Replay

def scale (K p : ℕ) : ZMod p := (((2^K)^limbs p.size K : ℕ) : ZMod p)⁻¹
def high (K p : ℕ) (z : Bits) : Prop :=
  2^height p.size < orderOf ((Marked.base z : ZMod p) * scale K p)

variable {K M p : ℕ}

theorem scale_ne (hp : p.Prime) (hs : 2048 ≤ p.size) (K : ℕ) : scale K p ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := Job.no_even_prime hp hs
  have c := ((Nat.coprime_two_right.mpr ho).pow_right K).pow_right (limbs p.size K)
  have h := ZMod.coe_mul_inv_eq_one _ c.symm
  intro z
  rw [scale] at z
  rw [z,mul_zero] at h
  exact zero_ne_one h

theorem high_reaches {z : Bits} (hp : p.Prime) (hs : 131072 ≤ p.size)
    (big : M ≤ p.size) (len : z.length = WordScan.width p.size)
    (good : high K p z) : reached K M p z := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨big,Job.no_even_prime hp (by omega),len,Bool.eq_false_iff.mpr ?_⟩
  intro yes
  have dv := (Frame.rejects_exactly hp (by omega) len).mp yes
  rw [decode,ZMod.natCast_zmod_val] at dv
  have lim : 12 ≤ 2^height p.size :=
    (show 12 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by unfold height;omega))
  exact good.not_ge ((Nat.le_of_dvd (by decide : 0 < 12) dv).trans lim)

namespace Job
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Handoff

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

def Covers := ∀ (p : ℕ) (z : Bits), p.Prime → reached K M p z → high K p z → J.yes p z = true
def Safe := ∀ n z, reached K M n z → J.yes n z = true → n.Prime

theorem rare (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (ok : J.Covers) :
    2 * (p.size : ℚ) * (1 - ((J.core hk hm).tree p).mass) < 1 := by
  let C := J.core hk hm
  let D := (C.tree p).bad
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (Finset.mem_filter.mp hz).1
  have bad (z) (hz : z ∈ D) : orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^height p.size := by
    by_contra! strong
    have atz := high_reaches (K := K) hp (by omega) big (len z hz) strong
    have yes := (J.core_yes hk hm big (len z hz)).mpr ⟨atz,ok p z hp atz strong⟩
    exact (Finset.mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans yes)
  have count := Marked.scaled_rare hp (by omega) _ (scale_ne hp (by omega) K) len bad
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem generator {Q c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*c ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K)
    (cover : J.Covers)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p c) :
    ∀ b ≥ M, GenerateAll (J.core hk (by omega)).tree b := by
  intro b hb p hp hs
  subst b
  have m : 8*K ≤ M := by omega
  let C := J.core hk m
  apply OrderSample.pays_of_rare (a := c) (by omega) _ _ (J.rare hk m hp hb cover)
  · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
  · intro z hz
    have len := (C.leaf p z).mp hz
    rw [(C.clocks p z len).1]
    exact J.charge hk m hq fits hb (e2 p hp hb) z len

end Job
end BitRace.Dispatch
