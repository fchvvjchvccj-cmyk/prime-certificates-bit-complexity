import BitRace.Replay.RootDriver

/-! Direct global arithmetic from the original input and local factor.
The backend still owes the local certificate and all running times. -/
namespace BitRace.DigitClass.Lifting
open Relations ShortSeeds.Fourth
variable {n F : ℕ}

def Passed (n F : ℕ) (v : Diagram F) := localTest n F v = true ∧ Check n F

def Found (n : ℕ) := ∃ (F : ℕ) (v : Diagram F), Passed n F v

theorem complete (hp : n.Prime) (hb : 65 ≤ n.size)
    (big : sizeGate n ≤ F) (div : F ∣ n-1) :
    ∃ v : Diagram F, Passed n F v := by
  obtain ⟨v,hv⟩ := local_witness hp ((eligible hb).1.trans big) (strong big) div
  exact ⟨v,hv,direct hp div big⟩

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨F,v,ok,checked⟩ := h
  exact checked.prime (of_decide_eq_true ok).1 (common ok)

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  exact ⟨n-1,complete hp hb (eligible hb).2 (dvd_refl _)⟩

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.DigitClass.Lifting
