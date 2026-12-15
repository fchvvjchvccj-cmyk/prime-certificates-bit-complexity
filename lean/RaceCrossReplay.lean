import RaceCrossMachine

/-! 参数化重放接口。完整后端必须以精确的 Runs 交付全部未计工作。 -/
namespace BitRace.PlusTrace.Cross.Read
open Replay Replay.TwoTests EF.Criterion.Sweep

structure Core (K : ℕ) (S : Type) where
  code : S → Cmd S
  entry : R K → S
  work : ℕ → ℕ
  trace : ∀ n : ℕ, Runs code (entry (cut K n)) [] n.bits.reverse []
    (ticks (work n) (tagged n (cut K n)))

namespace Core
variable {S : Type} {K : ℕ} (B : Core K S)

def spent (n : ℕ) := 2*n.size+1+B.work n

def tree (n : ℕ) : Tree :=
  let t := ticks (B.spent n) (Cross.test K n)
  .fork t t

def plan : Plan (PC K ⊕ S) where
  K := table B.code B.entry
  start := .inl .start
  tree := B.tree
  runs n := by
    have h := run (B.trace n)
    rw [Route.Backend.before,exactTag] at h
    exact .toss rfl h h

theorem accept (n : ℕ) (c : Bits) :
    (B.tree n).accept c = true ↔ n.Prime ∧ c.length = 1 := by
  cases c with
  | nil => simp [tree,Tree.accept]
  | cons d z => cases d <;> simp [tree,Tree.accept,Cross.all]

theorem full (n : ℕ) (d : Bool) (z : Bits) :
    (B.tree n).time (d :: z) + 1 = B.spent n + 3 ∧
    (B.tree n).cost [d] = B.spent n + 3 := by
  cases d <;> simp [tree,Tree.time,Tree.cost]

theorem valid : Valid (B.tree) := by
  constructor
  · intro n hp
    exact ⟨[false], (B.accept n _).mpr ⟨hp,rfl⟩⟩
  · intro n z h
    obtain ⟨hp,hl⟩ := (B.accept n z).mp h
    exact ⟨hp,by omega,by unfold budget;omega⟩

theorem mass {p : ℕ} (hp : p.Prime) :
    (B.tree p).mass = 1 ∧ (B.tree p).failed = 0 := by
  have he := (Cross.all K p).mpr hp
  unfold Tree.mass Tree.failed Tree.bad Tree.good
  rw [Finset.sum_filter,Finset.sum_filter]
  norm_num [tree,Tree.leaves,Tree.accept,he,weight]

theorem verify (b : ℕ) : VerifyAll (B.tree) b ↔
    ∀ n : ℕ, n.size = b → B.spent n + 3 < CM.V b := by
  constructor
  · intro h n hn
    exact ((B.full n false []).1.symm.trans_lt
      (h n hn [false] (by simp [tree,Tree.leaves])))
  · intro h n hn z hz
    cases z with
    | nil => simp [tree,Tree.leaves] at hz
    | cons d w => exact (B.full n d w).1.trans_lt (h n hn)

theorem generate {p b : ℕ} (hp : p.Prime) :
    (B.tree p).Pays b ↔ B.spent p + 3 < CM.U b := by
  rw [Tree.Pays,(B.mass hp).1,mul_one]
  have hl : (B.tree p).leaves = {[false],[true]} := by simp [tree,Tree.leaves]
  rw [hl]
  simp only [Finset.sum_insert (by simp : [false] ∉ ({[true]} : Finset Bits)),
    Finset.sum_singleton,(B.full p false []).2,(B.full p true []).2]
  have hh (a : Bool) : weight [a] = 1/2 := by norm_num [weight]
  rw [hh,hh,← add_mul,show (1:ℚ)/2+1/2=1 by norm_num,one_mul,Nat.cast_lt]

theorem frozen [Fintype S] {m : ℕ}
    (limit : ∀ n : ℕ, m ≤ n.size → B.spent n + 3 < CM.V n.size) : D3.Frozen := by
  apply frozen_of_replay (B.plan) B.valid (E := m) (F := m)
  · intro b hb
    apply (B.verify b).mpr
    intro n hn
    subst b
    exact limit n hb
  · intro b hb p hp hs
    subst b
    exact (B.generate hp).mpr ((limit p hb).trans_le (CM.V_le_U _))

end Core
end BitRace.PlusTrace.Cross.Read
