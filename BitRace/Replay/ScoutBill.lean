import BitRace.Replay.ScoutCore
import BitRace.Replay.LeafLedger

/-! 只在结构漏过时要求后继时限。原始重试质量逐字保留，不假设筛命中和随机字独立。 -/

namespace BitRace.Focus.Scout
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n N x b M p : ℕ} {z : Bits} {Q S : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {F : Rewrite K} {w : ℕ → ℕ}

variable (D : Scout e d M Q) (T : Engine e d F M w S)
open Dispatch

theorem keeps (hp : p.Prime) (big : M ≤ p.size) (z : Bits) :
    D.answer T p z=T.answer p z ∧ D.work T p z=T.work p z := by
  by_cases ho : Odd p
  · exact D.missed T (Bool.eq_false_iff.mpr (fun h => D.sound p big ho h hp)) _
  · simp [answer,work,Engine.answer,Engine.work,ho,not_lt.mpr big]

theorem base : Ledger.Base M w (D.answer T) := by
  intro p hp tiny z _
  rw [answer,ite_eq_left tiny,decide_eq_true hp]

theorem safe (ok : T.Safe) : Ledger.Honest w (D.answer T) := by
  intro n z len yes
  rcases lt_or_ge n.size M with lt|big
  · rw [answer,ite_eq_left lt] at yes
    exact of_decide_eq_true yes
  rw [answer,ite_eq_right (not_lt.mpr big)] at yes
  by_cases ho : Odd n
  · rw [ite_eq_left ho,passYes] at yes
    by_cases hit : D.kill n=true
    · rw [ite_eq_left hit] at yes
      contradiction
    rw [ite_eq_right hit,Engine.ok] at yes
    split at yes
    next => contradiction
    next no => exact ok n z ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩ yes
  · rw [ite_eq_right ho] at yes
    contradiction

theorem quality (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size)) :
    Ledger.Quality M w (D.answer T) := by
  intro p hp big R len fail
  apply rate _ hp big R len
  intro z hz hit
  exact fail _ hz (((D.keeps T hp big z).1).trans ((T.yes_iff big (len _ hz)).mpr hit))

def cost (fee : ℕ → ℕ) (n : ℕ) (z : Bits) := fee n.size+D.work T n z

theorem due {fee : ℕ → ℕ} {c : ℕ} (rent : Engine.Fixed K M w fee) (big : M ≤ n.size)
    (live : D.kill n=false → T.Due fee n c) : Ledger.Due w (D.cost T fee) n c := by
  intro z len
  obtain ⟨odd,even⟩ := rent _ big
  unfold cost
  by_cases ho : Odd n
  · cases hh : D.kill n with
    | true =>
      have h := (D.short T big ho hh z).2
      rw [h,Frame.cost,Frame.packCost,stored_length,len]
      unfold Engine.pack at odd
      dsimp only at odd
      have g : trip K n.size ≤ total K (limbs n.size K) := by
        unfold trip total stepCost
        omega
      omega
    | false =>
      rw [(D.missed T hh z).2,T.exact_work big ho len,Engine.used]
      cases hr : Frame.reject K n (Marked.base (F.word n z))
      · simpa [add_assoc] using live hh z ⟨big,ho,len,hr⟩
      · simp only [ite_true]
        omega
  · rw [work,ite_eq_right (not_lt.mpr big),ite_eq_right ho]
    omega

end BitRace.Focus.Scout
