import RaceTurnTrace

/-! 合并两侧，扣除第一次访问、没有保存结果的阶段和高度变化。 -/
namespace BitRace.PlusTrace.Turn
open Step Finset Replay

variable {p : ℕ} {S : Type} {P : Plan S} {z : Bits} {a : Profile p} {c : Choice p}

def allowance (b n : ℕ) := 8*n+4*b+n*(2*reserve b)
def Target.total (W : Target a) := ∑ i ∈ range a.stop, 2*W.gain (i+1)

namespace Trace
variable (H : Trace P p a c z) (W : Target a)

def loss := H.variation+H.missed*(2*p.size)

theorem combine :
    W.total+a.stop*(2*reserve p.size) ≤
      (∑ i ∈ range a.stop, H.charge W false (i+1))+
      (∑ i ∈ range a.stop, H.charge W true (i+1))+H.missed*(2*p.size) := by
  have hc : ∀ i ∈ range a.stop, 2*W.gain (i+1)+2*reserve p.size ≤
      H.charge W false (i+1) + H.charge W true (i+1) +
      (if H.slot (i+1)=none then 2*p.size else 0) := by
    intro i hi
    have := W.cap (i+1) (mem_range.mp hi)
    unfold charge
    cases H.slot (i+1) with
    | none => simp;omega
    | some d =>
      cases d <;> simp
      omega
  have h := sum_le_sum hc
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,sum_add_distrib,
    sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at h
  exact h

theorem cost (hg : z ∈ (P.tree p).good) (hr : z ∉ exceptions a c (P.tree p)) :
    W.total ≤ (P.tree p).time z + H.loss + allowance p.size a.stop := by
  have sideCost (d : Bool) :
      (∑ i ∈ range a.stop, H.charge W d (i+1)) ≤ spent (track P p z) d (H.stamp a.stop)+
        H.drift d a.stop+4*a.stop+2*p.size+a.stop*(2*reserve p.size) := by
    have h := H.ledger W hg hr d a.stop le_rfl
    have he := (H.earlier d a.stop).1
    have hm := mono (track P p z) d (H.order he)
    unfold meter at h
    omega
  have hh := H.combine W
  have h₁ := sideCost false
  have h₂ := sideCost true
  have ht := (bill P p z (H.stamp a.stop)).trans H.last
  unfold loss variation allowance
  omega

end Trace
end BitRace.PlusTrace.Turn
