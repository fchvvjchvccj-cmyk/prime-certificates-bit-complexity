import RaceRouteDecision
import BitRace.Replay.TwoTests

/-! 一位证书只用于满足非空条件。两个选择运行相同的算法，
    因此素数失败质量为零。下列时限仍要求提供真实的算术后端。 -/

namespace BitRace.PlusTrace.Route

open Replay Replay.TwoTests EF.Criterion.Sweep

structure Backend (S : Type) where
  code : S → Cmd S
  entry : Bool → S
  work : ℕ → ℕ
  trace : ∀ n : ℕ, Runs code (entry (usePlus n.bits)) [] n.bits.reverse []
    (ticks (work n) (decideAll n))

namespace Backend

variable {S : Type} (B : Backend S) {K : ℕ} [NeZero K]

def spent (K n : ℕ) := cost K n.bits + B.work n

def tree (K n : ℕ) : Tree :=
  let t := ticks (B.spent K n) (decideAll n)
  .fork t t

theorem before (m r : ℕ) (ok : Bool) : timed m (ticks r ok) = ticks (m+r) ok := by
  induction m with
  | zero => rw [zero_add];rfl
  | succ j ih => rw [timed_succ,ih,Nat.succ_add,ticks]

def plan (hk : 2 ≤ K) : Plan (State K ⊕ S) where
  K := table B.code B.entry
  start := .inl .start
  tree := B.tree K
  runs n := by
    have h := run hk (B.trace n)
    rw [before] at h
    exact .toss rfl h h

omit [NeZero K] in
theorem accept (n : ℕ) (c : Bits) :
    (B.tree K n).accept c = true ↔ n.Prime ∧ c.length = 1 := by
  cases c with
  | nil => simp [tree,Tree.accept]
  | cons d z => cases d <;> simp [tree,Tree.accept,all_iff]

omit [NeZero K] in
theorem full (n : ℕ) (d : Bool) (z : Bits) :
    (B.tree K n).time (d :: z) + 1 = B.spent K n + 3 ∧
    (B.tree K n).cost [d] = B.spent K n + 3 := by
  cases d <;> simp [tree,Tree.time,Tree.cost]

omit [NeZero K] in
theorem valid : Valid (B.tree K) := by
  constructor
  · intro n hp
    exact ⟨[false], (B.accept n _).mpr ⟨hp,rfl⟩⟩
  · intro n z h
    obtain ⟨hp,hl⟩ := (B.accept n z).mp h
    exact ⟨hp,by omega,by unfold budget;omega⟩

omit [NeZero K] in
theorem mass {p : ℕ} (hp : p.Prime) :
    (B.tree K p).mass = 1 ∧ (B.tree K p).failed = 0 := by
  have he := (all_iff p).mpr hp
  unfold Tree.mass Tree.failed Tree.bad Tree.good
  rw [Finset.sum_filter,Finset.sum_filter]
  norm_num [tree,Tree.leaves,Tree.accept,he,weight]

omit [NeZero K] in
theorem verify (b : ℕ) : VerifyAll (B.tree K) b ↔
    ∀ n : ℕ, n.size = b → B.spent K n + 3 < CM.V b := by
  constructor
  · intro h n hn
    exact ((B.full (K := K) n false []).1.symm.trans_lt
      (h n hn [false] (by simp [tree,Tree.leaves])))
  · intro h n hn z hz
    cases z with
    | nil => simp [tree,Tree.leaves] at hz
    | cons d w => exact (B.full n d w).1.trans_lt (h n hn)

omit [NeZero K] in
theorem generate {p b : ℕ} (hp : p.Prime) :
    (B.tree K p).Pays b ↔ B.spent K p + 3 < CM.U b := by
  rw [Tree.Pays,(B.mass hp).1,mul_one]
  have hl : (B.tree K p).leaves = {[false],[true]} := by simp [tree,Tree.leaves]
  rw [hl]
  simp only [Finset.sum_insert (by simp : [false] ∉ ({[true]} : Finset Bits)),
    Finset.sum_singleton,(B.full (K := K) p false []).2,(B.full (K := K) p true []).2]
  have hh (a : Bool) : weight [a] = 1/2 := by norm_num [weight]
  rw [hh,hh,← add_mul,show (1:ℚ)/2+1/2=1 by norm_num,one_mul,Nat.cast_lt]

theorem frozen [Fintype S] (hk : 2 ≤ K) {m : ℕ}
    (limit : ∀ n : ℕ, m ≤ n.size → B.spent K n + 3 < CM.V n.size) : D3.Frozen := by
  apply frozen_of_replay (B.plan hk) B.valid (E := m) (F := m)
  · intro b hb
    apply (B.verify b).mpr
    intro n hn
    subst b
    exact limit n hb
  · intro b hb p hp hs
    subst b
    exact (B.generate hp).mpr ((limit p hb).trans_le (CM.V_le_U _))

end Backend
end BitRace.PlusTrace.Route
