import HighAnchor
import tools.e3.JetExample

/-! 把单个主素数幂的界扩展到任意长度的互素块表。 -/
namespace BitRace.OrbitEnd.Credit.High

variable {q k t : ℕ} {U : List ℕ}

def separated : List ℕ → Bool
  | [] => true
  | x::xs => decide (Nat.Coprime x xs.prod) && separated xs

theorem locate (hq : q.Prime) (pos : 0<k) (sep : separated U = true)
    (dv : q^k ∣ U.prod) : ∃ x ∈ U, q^k ∣ x := by
  induction U with
  | nil =>
    exact False.elim (hq.not_dvd_one ((dvd_pow_self q pos.ne').trans dv))
  | cons x xs ih =>
    obtain ⟨cp,tail⟩ := Bool.and_eq_true_iff.mp sep
    rw [List.prod_cons] at dv
    rcases splitPower hq dv (of_decide_eq_true cp) with v|v
    · exact ⟨x,List.mem_cons_self,v⟩
    obtain ⟨y,m,d⟩ := ih tail v
    exact ⟨y,List.mem_cons_of_mem _ m,d⟩

theorem blockBound (hq : q.Prime) (sep : separated U = true) (dv : q^k ∣ U.prod)
    (pos : 0<t) (size : ∀ x ∈ U, 0<x ∧ x^2<2^t) : (seed (q^k)).points < t := by
  by_cases zero : k=0
  · rw [zero,pow_zero]; exact (show (seed 1).points=0 by decide).symm ▸ pos
  obtain ⟨x,m,d⟩ := locate hq (by omega) sep dv
  have h := size x m
  have low : 2^(seed (q^k)).points ≤ (q^k)^2 :=
    Packet.lower (a:=seed (q^k)) (show 0<q^k from pow_pos hq.pos _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((low.trans (Nat.pow_le_pow_left (Nat.le_of_dvd h.1 d) 2)).trans_lt h.2)

namespace Jet
open Replay.Composite ShapeTest.Power JetGate

abbrev N := ones exponent
def X : ℕ := 2^12433
def m : ℕ := 13*249903301
def blocks : List ℕ := [(X^4-X^2+1)/m,6*m*(X^2-1),X^2+1,X^2+X+1,(X^2-X+1)/3]

theorem decomposition : N-1=blocks.prod ∧ separated blocks = true ∧
    ∀ x ∈ blocks, 0<x ∧ x^2<2^99401 := by decide +kernel

theorem seedBound (hq : q.Prime) (dv : q^k ∣ N-1) :
    (seed (q^k)).points ≤ 99400 := by
  rw [decomposition.1] at dv
  have h := blockBound (t:=99401) hq decomposition.2.1 dv (by decide) decomposition.2.2
  omega

end Jet
end BitRace.OrbitEnd.Credit.High
