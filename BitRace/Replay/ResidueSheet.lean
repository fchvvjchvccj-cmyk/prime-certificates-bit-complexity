import BitRace.Replay.ResidueFence

/-! Bounded-degree, fixed-count global certificate. The local
divisibility premise can be provided by any method. -/
namespace BitRace.ClassBox
open Polynomial Finset
variable {n a F p : ℕ}

structure Sheet where
  r : ℕ
  P : Bundle
  sample : Fin 14 → Finset ℕ

namespace Sheet
variable {D : Sheet}

def Checked (n F a : ℕ) (D : Sheet) : Prop :=
  F*D.r + 1 = n ∧ radix a^18 ≤ F ∧ SetUp n D.r a D.P ∧
  ∀ i : Fin 14, Fence (D.P i) (radix a ^ i.val) (edge a i.val) (D.sample i) ∧
    Clean n F (D.P i) (D.sample i)

theorem sound (two : 2 ≤ n) (hn : n < radix a ^ 64)
    (localDiv : ShortSeeds.Fourth.Common n F) (pass : Checked n F a D) : n.Prime := by
  obtain ⟨data,big,set,checked⟩ := pass
  by_contra bad
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := Nat.minFac_dvd n
  have sq := Nat.minFac_sq_le_self (by omega) bad
  obtain ⟨x,hx⟩ := localDiv _ pr dv
  have h := pr.one_lt
  have pos : 0 < x := by by_contra! no;rw [show x = 0 by omega,mul_zero] at hx;omega
  have e : F*x+1 = n.minFac := by omega
  obtain ⟨i,l,u⟩ := locate pos (window hn big e sq)
  have eq := (set i).root data big e dv l u.le
  have mem := (checked i).1.hit (set i).2.1 l u.le eq
  exact (checked i).2 x mem pos (by rwa [e]) eq (by rwa [e])

theorem make (hp : p.Prime) (ha : 11 ≤ a) (hn : p < radix a ^ 64)
    (big : radix a ^ 18 ≤ F) (div : F ∣ p-1) : ∃ D, Checked p F a D := by
  obtain ⟨r,er⟩ := div
  obtain ⟨P,t⟩ := assemble ha hp.pos hn r
  have hr : 0 < radix a := by unfold radix;positivity
  have pos := lt_of_lt_of_le (pow_pos hr 18) big
  have chooseSamples (i : Fin 14) :=
    enclose (t i).1 (t i).2.1 (Nat.pow_le_pow_right hr (Nat.le_succ i.val))
  choose sample good using chooseSamples
  exact ⟨⟨r,P,sample⟩,(show F*r+1=p by have := hp.one_lt;omega),big,t,
    fun i => ⟨good i,swept hp pos _ _⟩⟩

theorem samples (pass : Checked n F a D) :
    (∑ i, (D.sample i).card) ≤ 1932 := by
  calc
    _ ≤ ∑ _i : Fin 14, 138 := sum_le_sum fun i _ => (pass.2.2.2 i).1.1
    _ = 1932 := by simp

theorem roots (pass : Checked n F a D) :
    (roster D.P).card ≤ 224 := pass.2.2.1.quota

theorem size (pass : Checked n F a D) (i : Fin 14) (x : ℕ) (hx : x ∈ D.sample i) :
    x ≤ radix a ^ 14 := by
  have h := ((pass.2.2.2 i).1.2.2.2.1 x hx).2
  exact h.trans (Nat.pow_le_pow_right (by unfold radix;positivity) (by omega))

end Sheet

theorem fourth (big : radix a ^ 18 ≤ F) (hn : n < radix a ^ 64) : n ≤ F^4 := by
  have pos : 0 < radix a := by unfold radix;positivity
  refine hn.le.trans (le_trans ?_ (Nat.pow_le_pow_left big _))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right pos (by decide)

theorem first (ha : 11 ≤ a) (big : radix a ^ 18 ≤ F) : 3 ≤ F := by
  have h : 3 ≤ radix a := le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right
    (show 0 < 2 by decide) (show 2 ≤ a by omega))
  exact h.trans ((Nat.le_self_pow (by decide : 18 ≠ 0) _).trans big)

theorem large (hb : 704 ≤ n.size) :
    11 ≤ stride n ∧ radix (stride n)^18 ≤ n-1 := by
  have h := Nat.lt_size.mp (show stride n * 18 + 1 < n.size by unfold stride;omega)
  rw [pow_succ] at h
  rw [radix,← pow_mul]
  have pos : 0 < 2^(stride n*18) := by positivity
  unfold stride at *
  omega

end BitRace.ClassBox
