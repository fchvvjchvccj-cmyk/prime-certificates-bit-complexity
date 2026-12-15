import BitRace.Replay.BufferFuel
import BitRace.Replay.Split

namespace BitRace.Replay.Deferred

def cost (d : ℕ) (t : Tree) (z : Bits) :=
  t.time z + (record d (t.accept z) z).length

def saved (d : ℕ) (t : Tree) (z : Bits) :=
  if t.accept z then 0 else min d z.length

theorem cost_identity (d : ℕ) (t : Tree) (z : Bits) :
    cost d t z + saved d t z = t.cost z := by
  rw [cost, record_length, saved, Tree.cost]
  cases h : t.accept z <;> simp
  omega

theorem record_success {d : ℕ} {t : Tree} {z : Bits} (h : t.accept z = true) :
    record d (t.accept z) z = z ∧ cost d t z = t.cost z := by
  simp [record, cost, h, Tree.cost]

variable {S : Type} {d k h : ℕ} (P : Plan S)
  (g : Label S d ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))

def pair : Machines :=
  { P.machine v with
    k := k
    gen := code g P.K
    out := fun n z => ((P.tree n).accept z, record d ((P.tree n).accept z) z)
    g := fun n z => cost d (P.tree n) z }

theorem fuel (hg : g (active P.start (empty d)) = 0) (n : ℕ)
    {z : Bits} (hz : z ∈ (P.tree n).leaves) (u : ℕ) :
    run k (code g P.K) true n z u =
      if cost d (P.tree n) z ≤ u then
        some ((P.tree n).accept z, record d ((P.tree n).accept z) z) else none := by
  rw [run_eq_loop, ← hg]
  exact simulate g (P.runs n) hz (empty d) [] u

theorem generatorCorrect (hg : g (active P.start (empty d)) = 0) (valid : Valid P.tree) :
    GeneratorCorrect (pair P g v) := by
  intro n
  refine ⟨(P.tree n).mass_one, fun _ hu _ hw => (P.tree n).prefix_free hu hw,
    fun z hz => ?_, fun hp => ?_, fun z hz => ?_⟩
  · change z ∈ (P.tree n).leaves at hz
    have ht : 0 < cost d (P.tree n) z := Nat.add_pos_left ((P.tree n).time_pos z) _
    exact ⟨(fuel P g hg n hz _).trans (ite_eq_left le_rfl),
      (fuel P g hg n hz (cost d (P.tree n) z - 1)).trans (ite_eq_right (by omega))⟩
  · obtain ⟨z, ok⟩ := valid.complete n hp
    exact ⟨z, Finset.mem_filter.mpr ⟨Tree.accepted_leaf ok, ok⟩⟩
  · have ok : (P.tree n).accept z = true := (Finset.mem_filter.mp hz).2
    have same : ((pair P g v).out n z).2 = z := (record_success ok).1
    dsimp only
    rw [same]
    exact ⟨(valid.sound n z ok).2.1, (valid.sound n z ok).2.2, ok⟩

def candidate (hg : g (active P.start (empty d)) = 0) (hv : v (Replay.active P.start) = 0)
    (valid : Valid P.tree) : EF.Candidate :=
  ⟨pair P g v, generatorCorrect P g v hg valid, P.verifierCorrect v hv valid⟩

theorem verifier_unchanged (hg : g (active P.start (empty d)) = 0)
    (hv : v (Replay.active P.start) = 0) (valid : Valid P.tree) :
    EF.VerifierJob (candidate P g v hg hv valid) ↔ EF.VerifierJob (P.candidate v hv valid) :=
  Iff.rfl

theorem rate_unchanged (n : ℕ) : successMass (pair P g v) n = successMass (P.machine v) n :=
  rfl

theorem success_unchanged (n : ℕ) :
    successWork (pair P g v) n = successWork (P.machine v) n := by
  unfold successWork
  apply Finset.sum_congr rfl
  intro z hz
  have ok : (P.tree n).accept z = true := (Finset.mem_filter.mp hz).2
  change weight z * (cost d (P.tree n) z : ℚ) = weight z * ((P.tree n).cost z : ℚ)
  rw [(record_success ok).2]

end BitRace.Replay.Deferred
