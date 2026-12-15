import BitRace.Replay.LogPlan

/-! 等长选择树的统一逐字账本。前端可以更换，停机计入工作步数，验证尾查另计一步。 -/

namespace BitRace.Focus
open Replay Handoff
variable {A : Type} {P : Plan A} {M p n a c : ℕ} {z : Bits}
  {w : ℕ → ℕ} {work : ℕ → Bits → ℕ} {ans : ℕ → Bits → Bool}


structure Ledger (P : Plan A) (w : ℕ → ℕ) (work : ℕ → Bits → ℕ)
    (ans : ℕ → Bits → Bool) : Prop where
  leaf : ∀ n z, z ∈ (P.tree n).leaves ↔ z.length=w n.size
  time : ∀ n z, z.length=w n.size → (P.tree n).time z=work n z
  accepts : ∀ n z, z.length=w n.size → (P.tree n).accept z=ans n z

namespace Ledger
def Honest (w : ℕ → ℕ) (ans : ℕ → Bits → Bool) :=
  ∀ n : ℕ, ∀ z : Bits, z.length=w n.size → ans n z=true → n.Prime

def Base (M : ℕ) (w : ℕ → ℕ) (ans : ℕ → Bits → Bool) :=
  ∀ p : ℕ, p.Prime → p.size < M → ∀ z : Bits, z.length=w p.size → ans p z=true

def Quality (M : ℕ) (w : ℕ → ℕ) (ans : ℕ → Bits → Bool) :=
  ∀ p : ℕ, p.Prime → M ≤ p.size → ∀ D : Finset Bits,
    (∀ z ∈ D, z.length=w p.size) → (∀ z ∈ D, ans p z ≠ true) →
    2*p.size*D.card<2^w p.size

def Due (w : ℕ → ℕ) (work : ℕ → Bits → ℕ) (n c : ℕ) :=
  ∀ z : Bits, z.length=w n.size → work n z+1 ≤ CM.V n.size+c

theorem rare (h : Ledger P w work ans) (quality : Quality M w ans)
    (hp : p.Prime) (big : M ≤ p.size) : 2 * (p.size : ℚ) * (1 - (P.tree p).mass) < 1 := by
  let D := (P.tree p).bad
  have len (z) (hz : z ∈ D) := (h.leaf p z).mp (Finset.mem_filter.mp hz).1
  have count := quality p hp big D len (fun z hz hit => (Finset.mem_filter.mp hz).2
    ((h.accepts p z (len _ hz)).trans hit))
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem bound (h : Ledger P w work ans) (due : Due w work n c) (z : Bits) :
    (P.tree n).time z+1 ≤ CM.V n.size+c := by
  obtain ⟨v,hv,le⟩ := (P.tree n).dominated z
  have len := (h.leaf n v).mp hv
  rw [h.time n v len] at le
  exact (Nat.succ_le_succ le).trans (due v len)

theorem valid (h : Ledger P w work ans) (start : 1 ≤ M) (sizes : Engine.Lengths w)
    (safe : Honest w ans) (small : Base M w ans) (rate : Quality M w ans) :
    Valid P.tree := by
  constructor
  · intro p hp
    by_cases tiny : p.size < M
    · let z := List.replicate (w p.size) false
      have len : z.length = w p.size := List.length_replicate
      refine ⟨z,(h.accepts p z len).trans ?_⟩
      exact small p hp tiny z len
    have big := not_lt.mp tiny
    have rel := h.rare rate hp big
    by_contra! none
    have empty : (P.tree p).good = ∅ := by
      ext z
      simp [Tree.good,none]
    rw [Tree.mass,empty,Finset.sum_empty,sub_zero,mul_one] at rel
    have le : 1 ≤ 2*p.size := by omega
    exact rel.not_ge (by exact_mod_cast le)
  · intro n z yes
    have len := (h.leaf n z).mp (Tree.accepted_leaf yes)
    have hit := (h.accepts n z len).symm.trans yes
    refine ⟨?_,(sizes n.size).1.trans_eq len.symm,len.trans_le (sizes n.size).2⟩
    exact safe _ _ len hit

theorem frozen [Fintype A] (h : Ledger P w work ans) (start : 1 ≤ M)
    (sizes : Engine.Lengths w) (cap : ∀ b ≥ M, w b+4<b)
    (safe : Honest w ans) (small : Base M w ans) (rate : Quality M w ans)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → Due w work p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → Due w work n c) : D3.Frozen := by
  have valid := h.valid start sizes safe small rate
  obtain ⟨k,e',entry⟩ := Replay.addresses P.start
  let Q := P.candidate e' entry valid
  have gen : EF.GeneratorJob Q := by
    refine ⟨max M (245+2*a),fun b hb => (P.generator_iff e' entry valid b).mpr ?_⟩
    intro p hp eq
    subst b
    have high : M ≤ p.size := by omega
    apply OrderSample.pays_of_rare (by omega : 245+2*a ≤ p.size) _
      (fun z _ => h.bound (e2 p hp high) z) (h.rare rate hp high)
    intro z hz
    rw [(h.leaf p z).mp hz]
    have := cap _ high
    omega
  have prime : E2 Q.M a :=
    ⟨M,fun p hp big z _ _ => h.bound (e2 p hp big) z⟩
  have nonprime : E3 Q.M c :=
    ⟨M,fun n hn big z _ => h.bound (e3 n hn big) z⟩
  apply frozen_of_E2_E3_F Q (T := P.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) prime nonprime
  obtain ⟨i,g⟩ := gen
  refine ⟨i,fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff Q.M p.size).mp
    ((EF.generateAt_iff Q p.size).mp (g p.size hs)) p hp rfl).le

end Ledger

end BitRace.Focus
