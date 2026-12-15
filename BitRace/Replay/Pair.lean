import BitRace.Replay.Simulation
import BitRace.EF.Shared

/-! The compilation discharges all clock, prefix, mass and malformed-string
obligations. A new primality test must still prove its mathematical criterion. -/

namespace BitRace.Replay

structure Plan (S : Type) where
  K : S → Cmd S
  start : S
  tree : ℕ → Tree
  runs : ∀ n : ℕ, Runs K start n.bits [] [] (tree n)

/-- The semantic obligations for a proposed core. A successful choice word
must be nonempty, even when the core would otherwise use no randomness. -/
structure Valid (T : ℕ → Tree) : Prop where
  complete : ∀ n : ℕ, n.Prime → ∃ z, (T n).accept z = true
  sound : ∀ n z, (T n).accept z = true →
    n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size

namespace Tree

def good (t : Tree) := t.leaves.filter (fun z => t.accept z = true)

def cost (t : Tree) (z : Bits) := t.time z + z.length

end Tree

namespace Plan

variable {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))

/-- The compiler uses just the finite table and an address permutation.
Only proof-side costs and outputs refer to the unfolding. -/
def machine : Machines where
  k := k
  h := k
  gen := compile e P.K true
  ver := compile e P.K false
  Z := fun n => (P.tree n).leaves
  out := fun n z => ((P.tree n).accept z, z)
  g := fun n => (P.tree n).cost
  ans := fun n c => ((P.tree n).accept c, [])
  v := fun n c => (P.tree n).time c + 1

theorem gen_fuel (entry : e (active P.start) = 0) (n : ℕ) {z : Bits}
    (hz : z ∈ (P.tree n).leaves) (u : ℕ) :
    run k (compile e P.K true) true n z u =
      if (P.tree n).cost z ≤ u then some ((P.tree n).accept z, z) else none := by
  rw [run_eq_loop, ← entry]
  have hg := (P.runs n).gen e hz [] u
  simp only [List.reverse_nil, List.nil_append] at hg
  exact hg

theorem ver_fuel (entry : e (active P.start) = 0) (n : ℕ) (c : Bits) (u : ℕ) :
    run k (compile e P.K false) false n c u =
      if (P.tree n).time c + 1 ≤ u then some ((P.tree n).accept c, []) else none := by
  rw [run_eq_loop, ← entry]
  exact (P.runs n).ver e c u

theorem generatorCorrect (entry : e (active P.start) = 0) (valid : Valid P.tree) :
    GeneratorCorrect (P.machine e) := by
  intro n
  refine ⟨(P.tree n).mass_one, fun _ hu _ hw => (P.tree n).prefix_free hu hw,
    fun z hz => ?_, fun hp => ?_, fun z hz => ?_⟩
  · change z ∈ (P.tree n).leaves at hz
    have pos : 0 < (P.tree n).cost z :=
      Nat.add_pos_left ((P.tree n).time_pos z) _
    exact ⟨(P.gen_fuel e entry n hz _).trans (ite_eq_left le_rfl),
      (P.gen_fuel e entry n hz ((P.tree n).cost z - 1)).trans (ite_eq_right (by omega))⟩
  · obtain ⟨z, h⟩ := valid.complete n hp
    exact ⟨z, Finset.mem_filter.mpr ⟨Tree.accepted_leaf h, h⟩⟩
  · have h : (P.tree n).accept z = true := (Finset.mem_filter.mp hz).2
    exact ⟨(valid.sound n z h).2.1, (valid.sound n z h).2.2, h⟩

theorem verifierCorrect (entry : e (active P.start) = 0) (valid : Valid P.tree) :
    VerifierCorrect (P.machine e) := by
  intro n c
  exact ⟨(P.ver_fuel e entry n c _).trans (ite_eq_left le_rfl),
    (P.ver_fuel e entry n c ((P.tree n).time c + 1 - 1)).trans (ite_eq_right (by omega)), valid.sound n c⟩

def candidate (entry : e (active P.start) = 0) (valid : Valid P.tree) : EF.Candidate :=
  ⟨P.machine e, P.generatorCorrect e entry valid, P.verifierCorrect e entry valid⟩

end Plan
end BitRace.Replay
