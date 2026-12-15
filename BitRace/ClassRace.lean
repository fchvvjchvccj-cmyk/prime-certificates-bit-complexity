import BitRace.Replay.ResidueBits

/-! Replace the global order and discrete-log table by 14 small
polynomials when a sufficiently large local factor is available. -/
namespace BitRace.ClassBox
open Relations ShortSeeds.Fourth

variable {n F : ℕ}

def Passed (n F : ℕ) (v : Diagram F) (D : Sheet) :=
  localTest n F v = true ∧ D.Checked n F (stride n)

def Found (n : ℕ) := ∃ (F : ℕ) (v : Diagram F) (D : Sheet), Passed n F v D

theorem complete (hp : n.Prime) (hb : 704 ≤ n.size)
    (big : radix (stride n)^18 ≤ F) (div : F ∣ n-1) :
    ∃ (v : Diagram F) (D : Sheet), Passed n F v D := by
  have ha := (large hb).1
  obtain ⟨v,hv⟩ := local_witness hp (first ha big) (fourth big (bound n)) div
  obtain ⟨D,ok⟩ := Sheet.make hp ha (bound n) big div
  exact ⟨v,D,hv,ok⟩

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨F,v,D,ok,checked⟩ := h
  have two := (of_decide_eq_true ok).1
  exact Sheet.sound two (bound n) (common ok) checked

theorem exactness (hb : 704 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  exact ⟨n-1,complete hp hb (large hb).2 (dvd_refl _)⟩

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

end BitRace.ClassBox
