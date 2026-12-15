import tools.e0a.JoinPath

/-! 用真实可变间距费重算时限。只有两道结构筛都漏过、且低阶放行的叶才向后继收费。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

open Early
open SingleLate.Wheel
variable {S : Type} {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    {P : Pattern 16384 3} {hk : 6 ≤ 16384} (hm : 131072 ≤ M) (B : Branch e d P hk M S)

namespace GapScan

theorem honest (safe : (mainEngine hm B).Safe) :
    Ledger.Honest (Sample.width 3) (accepted hm B) := by
  intro n z len yes
  rcases lt_or_ge n.size M with tiny|big
  · rw [accepted,ite_eq_left tiny] at yes
    exact of_decide_eq_true yes
  by_cases ho : Odd n
  · by_cases hit : Stride.detects n
    · have t := (spec ho (larger (hm.trans big))).1.mpr hit
      simp [accepted,not_lt.mpr big,ho,t] at yes
    rw [(preserves hm B big ho hit z).1] at yes
    exact (earlyScout e d hm).safe _ safe n z len yes
  simp [accepted,not_lt.mpr big,ho] at yes

theorem inherits (rate : ∀ p : ℕ, p.Prime → M ≤ p.size →
    (mainEngine hm B).Good p (2*p.size)) :
    Ledger.Quality M (Sample.width 3) (accepted hm B) := by
  intro p hp big D len fail
  have ho := Dispatch.Job.no_even_prime hp (by omega)
  apply (earlyScout e d hm).quality _ rate _ hp big D len
  intro z hz yes
  exact fail z hz ((preserves hm B big ho (fun x => Stride.safe x hp) z).1.trans yes)

noncomputable def charged (n b : ℕ) := Sample.fee 3 b + if n.size=b then wait n else 0

include hm in
theorem rent (big : M ≤ n.size) (ho : Odd n) :
    Engine.Fixed 16384 M (Sample.width 3) (charged n) := by
  intro b hb
  have cap := (Sample.saved (by decide : 3≤32) (le_refl 16384) (hm.trans hb)).2
  unfold Sample.generated Sample.common at cap
  have low := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have square : 2048*b ≤ b^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  unfold charged
  split
  next eq =>
    have paid : 2048*wait n ≤ b^2 := by
      rw [←eq,wait]
      exact Stride.budget (hm.trans big) (spec ho (larger (hm.trans big))).2.2
    constructor <;> omega
  next => constructor <;> omega

def TailDue (n c : ℕ) :=
  ¬ Stride.detects n → auto n=false →
    (mainEngine hm B).Due (charged n) n c

theorem remaining {c : ℕ} (big : M ≤ n.size) (tail : TailDue hm B n c) :
    Ledger.Due (Sample.width 3) (fun n z => Sample.fee 3 n.size + price hm B n z) n c := by
  intro z len
  dsimp only
  by_cases ho : Odd n
  · by_cases hit : Stride.detects n
    · have h := (intercept hm B big ho hit len).2.2
      rw [(clock hm B).time n z len] at h
      omega
    have g := (earlyScout e d hm).due (mainEngine hm B) (rent hm big ho) big (tail hit) z len
    rw [(preserves hm B big ho hit z).2]
    unfold Scout.cost charged at g
    rw [ite_eq_left rfl] at g
    omega
  obtain ⟨_,le⟩ := Sample.rent (by decide : 3≤32) (le_refl 16384) hm _ big
  rw [price,ite_eq_right (not_lt.mpr big),ite_eq_right ho]
  omega

theorem frozen [Fintype S] {a c : ℕ} (safe : (mainEngine hm B).Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → (mainEngine hm B).Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → TailDue hm B p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → TailDue hm B n c) :
    D3.Frozen := by
  apply (clock hm B).frozen (by omega : 1≤M) (Sample.lengths (by decide))
    (fun b hb => (fitsWord P hk hm b hb).2) (honest hm B safe) _ (inherits hm B rate)
    (fun p hp big => remaining hm B big (e2 p hp big))
    (fun n hn big => remaining hm B big (e3 n hn big))
  intro p hp tiny z _
  rw [accepted,ite_eq_left tiny,decide_eq_true hp]

theorem paired_frozen [Fintype S] {a c : ℕ} (impl : B.Paired) (other : B.OtherSafe)
    (backup : ∀ p : ℕ, p.Prime → M ≤ p.size → root p 3 ≤ rest p 3 →
      (mainEngine hm B).Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → TailDue hm B p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → TailDue hm B n c) :
    D3.Frozen := by
  apply frozen hm B (B.pair_safe le_rfl hm impl other) _ e2 e3
  intro p hp big
  rcases lt_or_ge (rest p 3) (root p 3) with lt|ge
  · intro E len fail
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*p.size ≤ 8*p.size))
      (B.pair_rate le_rfl hm impl hp big lt E len fail)
  · exact backup p hp big ge

end GapScan

end BitRace.Focus.Link
