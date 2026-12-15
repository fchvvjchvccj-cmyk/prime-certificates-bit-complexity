import RacePortReplay

/-! 同一台入口机器。长样例用已有的种子生成，短样例用合数迟拒配方。
    另一分支取零根。两分支都必须给出真实步数。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

open Joint

def family (n : ℕ) := if n.size≤16 then late else issue blank n 11 5
def selectRoot (n : ℕ) (bit : Bool) := if bit then (family n).a else 0

theorem chosen :
    cert 32 3 family selectRoot exampleN true=large ∧
    cert 32 3 family selectRoot 14299 true=late := by
  have e : family exampleN=large := by
    rw [family,ite_eq_right (by decide +kernel : ¬exampleN.size≤16),generated]
  have f : family 14299=late := by rw [family,ite_eq_left (by decide +kernel : (14299:ℕ).size≤16)]
  simp only [cert,bind,rootAt,selectRoot,↓reduceIte,e,f]
  constructor <;> rfl

theorem lateValues :
    (2^32)^3*13511%14299=3915 ∧ (2^32)^3*11405%14299=4035 ∧
    shift ((2^32)^3) 14299 3915=7663 ∧ shift ((2^32)^3) 14299 4035=7783 ∧
    Narrow.hit 14299 7663 7783=false ∧ Narrow.hit 14299 3913 4033=true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem casesPaid :
    ok 32 3 family selectRoot exampleN true=true ∧ clock 32 3 family selectRoot exampleN true=4509 ∧
    ok 32 3 family selectRoot exampleN false=false ∧ clock 32 3 family selectRoot exampleN false=84 ∧
    ok 32 3 family selectRoot 14299 true=false ∧ clock 32 3 family selectRoot 14299 true=4443 ∧
    ok 32 3 family selectRoot 14299 false=false ∧ clock 32 3 family selectRoot 14299 false=18 := by
  unfold ok clock delay activeGate
  rw [chosen.1,chosen.2,largeAccepted,miss.2.2.2.2.2.2.1]
  decide +kernel

variable (d₀ : Codec 32) {k : ℕ} (j : Replay.Addr (Ctrl 32 3) ≃ Fin (k+1)) (hj : j (active (init 32 3))=0)
include hj

theorem sample (t : ℕ) :
    BitRace.run k (compile j (code d₀ 3 family selectRoot) true) true exampleN [true] t =
      (if 4509≤t then some (true,[true]) else none) ∧
    BitRace.run k (compile j (code d₀ 3 family selectRoot) false) false exampleN [true] t =
      (if 4509≤t then some (true,[]) else none) ∧
    BitRace.run k (compile j (code d₀ 3 family selectRoot) false) false exampleN [true,false] t =
      (if 4509≤t then some (false,[]) else none) ∧
    BitRace.run k (compile j (code d₀ 3 family selectRoot) false) false 14299 [true] t =
      (if 4443≤t then some (false,[]) else none) ∧
    BitRace.run k (compile j (code d₀ 3 family selectRoot) false) false (2^96) [true] t =
      (if 100≤t then some (false,[]) else none) ∧
    BitRace.run k (compile j (code d₀ 3 family selectRoot) false) false n [] t =
      (if 2≤t then some (false,[]) else none) := by
  have h : ok 32 3 family selectRoot (2^96) true=false ∧
      clock 32 3 family selectRoot (2^96) true=100 := by decide +kernel
  obtain ⟨e₁,e₂,_,_,e₅,e₆,_⟩ := casesPaid
  simp only [genRun d₀ 3 family selectRoot j hj,verRun d₀ 3 family selectRoot j hj,
    bill,verdict,e₁,e₂,e₅,e₆,h.1,h.2,List.isEmpty_nil,List.isEmpty_cons,Bool.and_true,
    Bool.and_false,true_and]
  rfl
end
end Entry
end BitRace.OrbitEnd.Feed.Port
