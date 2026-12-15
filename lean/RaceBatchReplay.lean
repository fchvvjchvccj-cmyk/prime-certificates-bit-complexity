import RaceBatchMachine
import RaceBatchBarrier

/-! 后端只为未被表内分流的输入交付精确运行。 -/
namespace BitRace.PlusTrace.Batch.Gate
open Replay Replay.TwoTests EF.Criterion.Sweep

structure Core (S : Type) where
  code : S → Cmd S
  entry : S
  work : ℕ → ℕ
  trace : ∀ n : ℕ, direct n=none → Runs code entry [] n.bits.reverse []
    (ticks (work n) (test n))

namespace Core
variable {S : Type} (B : Core S)

def spent (n : ℕ) := 2*n.size+1+(if direct n=none then B.work n else 0)

def tree (n : ℕ) : Tree :=
  let t := ticks (B.spent n) (test n)
  .fork t t

theorem path (n : ℕ) :
    Runs (table B.code B.entry) (.inl (.read (Cross.Read.init 1))) n.bits [] []
      (ticks (B.spent n) (test n)) := by
  cases h : direct n with
  | none =>
    rw [spent,h,ite_eq_left rfl,← Route.Backend.before]
    apply run
    rw [h]
    exact embed (B.trace n h)
  | some v =>
    rw [spent,h,ite_eq_right (by simp),Nat.add_zero,correct h]
    exact fast h B.code B.entry

def plan : Plan (PC ⊕ S) where
  K := table B.code B.entry
  start := .inl .start
  tree := B.tree
  runs n := .toss rfl (B.path n) (B.path n)

theorem accept (n : ℕ) (c : Bits) :
    (B.tree n).accept c = true ↔ n.Prime ∧ c.length = 1 := by
  cases c with
  | nil => simp [tree,Tree.accept]
  | cons d z => cases d <;> simp [tree,Tree.accept,Batch.all]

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
  have he := (Batch.all p).mpr hp
  unfold Tree.mass Tree.failed Tree.bad Tree.good
  rw [Finset.sum_filter,Finset.sum_filter]
  norm_num [tree,Tree.leaves,Tree.accept,he,BitRace.weight]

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
  have hh (a : Bool) : BitRace.weight [a] = 1/2 := by norm_num [BitRace.weight]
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

theorem immediate {n : ℕ} {v : Bool} (h : direct n=some v) (d : Bool) (z : Bits) :
    (B.tree n).time (d::z)+1=2*n.size+4 := by
  rw [(B.full n d z).1,spent,h,ite_eq_right (by simp)]

theorem missed {n : ℕ} (hl : Late n) (paid : Fin (width n.size) ↪ Fin (B.work n))
    (d : Bool) (z : Bits) :
    CM.V n.size < (B.tree n).time (d::z)+1 ∧
    CM.U n.size < (B.tree n).cost [d] := by
  obtain ⟨h,_,_,hc⟩ := hl
  have hd : direct n=none := by
    simp [direct,show ¬n<4 by omega,show n%2≠0 by omega,show n%3≠0 by omega]
  obtain ⟨hv,hu⟩ := hc _ paid
  rw [(B.full n d z).1,(B.full n d z).2,spent,hd,ite_eq_left rfl]
  omega

end Core
end BitRace.PlusTrace.Batch.Gate
