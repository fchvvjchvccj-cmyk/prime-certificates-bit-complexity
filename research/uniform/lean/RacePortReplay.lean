import RacePortRead

/-! 从地址零开始，量化任意燃料和任意验证证书，包括空串和任意长尾。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

theorem finite (K N : ℕ) :
    ∃ k, ∃ j : Replay.Addr (Ctrl K N) ≃ Fin (k+1), j (active (init K N))=0 :=
  Replay.addresses (init K N)

def clock (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  delay K N W A n bit+3

def verdict (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) : Bits → Bool
  | [] => false
  | bit::c => ok K N W A n bit && c.isEmpty

def bill (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) : Bits → ℕ
  | [] => 2
  | bit::_ => clock K N W A n bit

theorem sound {K N : ℕ} {W : Recipe} {A : Pick} {c : Bits}
    (h : verdict K N W A n c=true) :
    n.Prime ∧ c.length=1 ∧ 0<c.length ∧ c.length≤BitRace.budget n.size := by
  cases c with
  | nil => contradiction
  | cons bit c =>
    simp only [verdict,ok,Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨_,e⟩,rfl⟩ := h
    refine ⟨Joint.Cert.sound e,rfl,by simp,?_⟩
    simp only [BitRace.budget,List.length_cons,List.length_nil];omega

variable {k : ℕ} (j : Replay.Addr (Ctrl K N) ≃ Fin (k+1)) (hj : j (active (init K N))=0)
include hj

theorem genRun (n : ℕ) (bit : Bool) (t : ℕ) :
    BitRace.run k (compile j (code d N W A) true) true n [bit] t =
      if clock K N W A n bit≤t then some (ok K N W A n bit,[bit]) else none := by
  have leaf : [bit] ∈ (treeAt K N W A n).leaves := by
    cases bit <;> simp only [treeAt,Replay.Tree.left_mem,Replay.Tree.right_mem,child] <;>
      exact (Hardware.answer _ _ []).2
  have h := (execute d N W A n).gen j leaf [] t
  rw [hj] at h
  cases bit <;> simp only [treeAt,Replay.Tree.time,Replay.Tree.accept,child,timed_time,
    (Hardware.answer _ _ _).1,List.isEmpty_nil,Bool.and_true,List.length_cons,List.length_nil,
    List.reverse_nil,List.nil_append,show ∀ e : ℕ, 1+e+1+1=e+3 by intro;omega] at h <;> exact h

theorem verRun (n : ℕ) (c : Bits) (t : ℕ) :
    BitRace.run k (compile j (code d N W A) false) false n c t =
      if bill K N W A n c≤t then some (verdict K N W A n c,[]) else none := by
  have h := (execute d N W A n).ver j c t
  rw [hj] at h
  cases c with
  | nil => exact h
  | cons bit c =>
    cases bit <;> simp only [treeAt,Replay.Tree.time,Replay.Tree.accept,child,timed_time,
      (Hardware.answer _ _ _).1,show ∀ e : ℕ, 1+e+1+1=e+3 by intro;omega] at h <;> exact h
end
end Entry
end BitRace.OrbitEnd.Feed.Port
