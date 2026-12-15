import RaceFoldReplay

/-! 两个后继相同的连续抛币可以从入口消掉。按冻结 run 给出精确燃料等式。 -/
namespace BitRace.PlusTrace.Fold
open Replay

variable {S : Type} {K : S → Cmd S} {s q : S} {f k : ℕ}

inductive Skip (K : S → Cmd S) : ℕ → S → S → Prop where
  | stop (q : S) : Skip K 0 q q
  | step {s r q : S} {f : ℕ} (coin : K s = .toss (fun _ => r))
      (rest : Skip K f r q) : Skip K (f+1) s q

def pad : ℕ → Tree → Tree
  | 0,t => t
  | f+1,t => .fork (pad f t) (pad f t)

theorem prepend {x a b : Bits} {t : Tree} (hs : Skip K f s q)
    (h : Runs K q x a b t) : Runs K s x a b (pad f t) := by
  induction hs with
  | stop => exact h
  | step he _ ih => exact .toss he (ih h) (ih h)

def padded (P : Plan S) (hs : Skip P.K f s P.start) : Plan S where
  K := P.K
  start := s
  tree n := pad f (P.tree n)
  runs n := prepend hs (P.runs n)

theorem follow (t : Tree) (y z : Bits) :
    (y++z ∈ (pad y.length t).leaves ↔ z ∈ t.leaves) ∧
    (pad y.length t).accept (y++z) = t.accept z ∧
    (pad y.length t).time (y++z) = t.time z+y.length := by
  induction y with
  | nil => simp [pad]
  | cons a y ih =>
    cases a <;> simp [pad,Tree.accept,Tree.time,ih,Nat.add_assoc]

theorem short (t : Tree) (y : Bits) (hl : y.length<f) :
    (pad f t).accept y=false ∧ (pad f t).time y=y.length+1 := by
  induction f generalizing y with
  | zero => omega
  | succ f ih =>
    cases y with
    | nil => simp [pad,Tree.accept,Tree.time]
    | cons a y =>
      have hh := ih y (Nat.lt_of_succ_lt_succ hl)
      cases a <;> simp [pad,Tree.accept,Tree.time,hh]

variable (P : Plan S) (hs : Skip P.K f s P.start) (e : Addr S ≃ Fin (k+1))
  (entry : e (active s)=0)
include hs entry

theorem generate (n : ℕ) (y : Bits) (hy : y.length=f) {z : Bits}
    (hz : z ∈ (P.tree n).leaves) (u : ℕ) :
    run k (compile e P.K true) true n (y++z) u =
      if (P.tree n).cost z+2*f ≤ u then some ((P.tree n).accept z,y++z) else none := by
  subst f
  obtain ⟨hm,ha,ht⟩ := follow (P.tree n) y z
  erw [(padded P hs).gen_fuel e entry n (hm.mpr hz) u]
  simp only [padded,Tree.cost,ht,ha,List.length_append]
  rw [show (P.tree n).time z+y.length+(y.length+z.length)=
      (P.tree n).time z+z.length+2*y.length by omega]
  rfl

theorem verify (n : ℕ) (y z : Bits) (hy : y.length=f) (u : ℕ) :
    run k (compile e P.K false) false n (y++z) u =
      if (P.tree n).time z+1+f ≤ u then some ((P.tree n).accept z,[]) else none := by
  subst f
  obtain ⟨_,ha,ht⟩ := follow (P.tree n) y z
  erw [(padded P hs).ver_fuel e entry n (y++z) u]
  simp only [padded,ht,ha]
  rw [Nat.add_right_comm]

theorem truncate (n : ℕ) (y : Bits) (hy : y.length<f) (u : ℕ) :
    run k (compile e P.K false) false n y u =
      if y.length+2 ≤ u then some (false,[]) else none := by
  erw [(padded P hs).ver_fuel e entry n y u]
  obtain ⟨ha,ht⟩ := short (P.tree n) y hy
  simp only [padded,ha,ht]

end BitRace.PlusTrace.Fold
