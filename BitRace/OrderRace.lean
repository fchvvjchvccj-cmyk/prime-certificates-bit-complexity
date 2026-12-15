import BitRace.WordMachine

/-! Independent handoff for the concrete streaming loader. The backend
must still produce real traces. No prefix, stack move or retry is free. -/

namespace BitRace.WordScan.Backend
open Replay Handoff

variable {S : Type} (B : Backend S)

/-- Includes q search and authentication, both exponentiations, final
screening, and all tape movement. The fixed first pass is charged separately. -/
def Deadline (n c : ℕ) : Prop := ∀ z : Bits, z.length = width n.size →
  2*n.size + 2*width n.size + B.work n z + 4 ≤ CM.V n.size + c

def Coverage (p : ℕ) :=
  B.Served p ∨ 2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1

theorem deadline_iff (n c : ℕ) :
    B.Deadline n c ↔ ∀ w : Bits, w.length ≤ budget n.size → (B.tree n).accept w = false →
      (B.tree n).time w + 1 ≤ CM.V n.size + c := by
  constructor
  · intro bound w _ _
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le (bound z len))
  · intro h z hz
    obtain ⟨bad, time, len⟩ := B.probe n z hz
    exact time.symm.trans_le (h _ len bad)

theorem rate_to_F {a m : ℕ} (hm : 1024 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Coverage p) :
    ∀ b ≥ m, GenerateAll B.tree b := by
  intro b hb p hp hs
  subst b
  exact B.pay hp (hm.trans hb) (e2 p hp hb) (cover p hp hb)

/-- Once enough choices win on large primes, their nonempty successful
leaves follow automatically. Small inputs still need their own witness. -/
theorem valid {m : ℕ}
    (sound : ∀ n : ℕ, ∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime)
    (small : ∀ p : ℕ, p.Prime → p.size < m → ∃ z : Bits, z.length = width p.size ∧
      B.yes p z = true)
    (pay : ∀ b ≥ m, GenerateAll B.tree b) : Valid B.tree := by
  constructor
  · intro p hp
    by_cases tiny : p.size < m
    · obtain ⟨z,hz,yes⟩ := small p hp tiny
      exact ⟨z, (B.spec p z hz).2.trans yes⟩
    · exact Tree.success_of_credit (((B.tree p).pays_iff_credit _).mp
        (pay _ (by omega : m ≤ p.size) p hp rfl))
  · intro n z yes
    have hz := (B.leaf n z).mp (Tree.accepted_leaf yes)
    exact ⟨sound n z hz ((B.spec n z hz).2.symm.trans yes),
      (width_pos n.size).trans_eq hz.symm, hz.trans_le (Nat.le_of_succ_le (width_budget n.size))⟩

/-- Use the same trajectory and verifier for both teams. E3 and E2 have
independent additive constants. Only the actual continuation is missing. -/
theorem frozen [Fintype S] {a c m : ℕ} (hm : 1024 + 2*a ≤ m)
    (sound : ∀ n : ℕ, ∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime)
    (small : ∀ p : ℕ, p.Prime → p.size < m → ∃ z : Bits, z.length = width p.size ∧
      B.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Coverage p) : D3.Frozen := by
  have gen := B.rate_to_F hm e2 cover
  have hc := B.valid sound small gen
  obtain ⟨k,e,entry⟩ := Replay.addresses B.plan.start
  let P := B.plan.candidate e entry hc
  have hf : EF.GeneratorJob P := ⟨m, fun b hb => (B.plan.generator_iff e entry hc b).mpr
    (gen b hb)⟩
  have he : E2 P.M a := ⟨m, fun p hp hs => (B.deadline_iff p a).mp (e2 p hp hs)⟩
  have hn : E3 P.M c := by
    refine ⟨m, fun n np hs w _ => ?_⟩
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le (e3 n np hs z len))
  apply frozen_of_E2_E3_F P (T := B.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) he hn
  obtain ⟨i,h⟩ := hf
  refine ⟨i, fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff P.M p.size).mp
    ((EF.generateAt_iff P p.size).mp (h p.size hs)) p hp rfl).le

end BitRace.WordScan.Backend
