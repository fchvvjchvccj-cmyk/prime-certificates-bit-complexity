import RaceTurnShift

/-! 同一个选择字的两栈分别记账。任一阶段都可以换栈，也可以完全不落栈。 -/
namespace BitRace.PlusTrace.Turn
open Step Replay Finset

variable {p : ℕ} {S : Type} {P : Plan S} {z : Bits} {a : Profile p} {c : Choice p}

structure Trace (P : Plan S) (p : ℕ) (a : Profile p) (c : Choice p) (z : Bits) where
  stamp : ℕ → ℕ
  slot : ℕ → Option Bool
  floor : Bool → ℕ
  order : Monotone stamp
  last : stamp a.stop ≤ (P.tree p).time z
  holds : ∀ j, 0<j → j≤ a.stop → ∀ d, slot j=some d →
    let x := side d (track P p z (stamp j))
    floor d ≤ x.length ∧ ∃ u ∈ c.weights j, (word (floor d) x:ZMod p)=u*base p z^a.exp j

structure Target (a : Profile p) where
  gain : ℕ → ℕ
  cap : ∀ j ≤ a.stop, gain j ≤ p.size
  price : ∀ i j, i<j → j≤ a.stop → gain j ≤ a.score i j + 2*(j-i)

namespace Trace
variable (H : Trace P p a c z) (W : Target a)

def bank (d : Bool) (j : ℕ) := side d (track P p z (H.stamp j))
def meter (d : Bool) (j : ℕ) := spent (track P p z) d (H.stamp j)

def prev (d : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => if H.slot (i+1)=some d then i+1 else prev d i

theorem earlier (d : Bool) (i : ℕ) : H.prev d i ≤ i ∧
    (H.prev d i ≠ 0 → H.slot (H.prev d i)=some d) := by
  induction i with
  | zero => simp [prev]
  | succ i ih =>
    rw [prev]
    split
    next h => exact ⟨le_rfl,fun _ => h⟩
    · exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩

def drift (d : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => drift d i + if H.slot (i+1)=some d ∧ H.prev d i ≠ 0 then
      gap (H.bank d (H.prev d i)) (H.bank d (i+1)) else 0

def variation := H.drift false a.stop + H.drift true a.stop

def charge (d : Bool) (j : ℕ) :=
  if H.slot j=some d then 2*W.gain j else 2*reserve p.size

def missed := ((range a.stop).filter fun i => H.slot (i+1)=none).card

theorem empty (d : Bool) (i : ℕ) (hz : H.prev d i=0) :
    (∑ j ∈ range i, H.charge W d (j+1)) ≤ i*(2*reserve p.size) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [prev] at hz
    split at hz
    · omega
    next hne =>
      rw [sum_range_succ,charge,ite_eq_right hne,add_mul,one_mul]
      exact Nat.add_le_add_right (ih hz) _

variable (hg : z ∈ (P.tree p).good) (hr : z ∉ exceptions a c (P.tree p))
include hg hr

theorem segment (d : Bool) {i j : ℕ} (hi : 0 < i) (h : i<j) (hj : j≤ a.stop)
    (si : H.slot i=some d) (sj : H.slot j=some d) :
    H.meter d i + 2*W.gain j ≤ H.meter d j + gap (H.bank d i) (H.bank d j) +
      2*reserve p.size + 4*(j-i) := by
  obtain ⟨hu,x,hx,hi'⟩ := H.holds i hi (h.le.trans hj) d si
  obtain ⟨hv,y,hy,hj'⟩ := H.holds j (hi.trans h) hj d sj
  have hp := distance h hj hg hr (link P p z d (H.order h.le)) hu hv hx hy hi' hj'
  have hf := mono (track P p z) d (H.order h.le)
  have := W.price i j h hj
  unfold meter bank
  omega

theorem ledger (d : Bool) (n : ℕ) (hn : n≤ a.stop) :
    (∑ i ∈ range n, H.charge W d (i+1)) ≤ H.meter d (H.prev d n)+H.drift d n+
      4*H.prev d n+2*p.size+n*(2*reserve p.size) := by
  induction n with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    obtain ⟨hl,hu⟩ := H.earlier d i
    rw [sum_range_succ,prev,drift,charge,add_mul,one_mul]
    by_cases he : H.slot (i+1)=some d
    · rw [ite_eq_left he,ite_eq_left he]
      by_cases hz : H.prev d i=0
      · have hx := W.cap _ hn
        have hzero := H.empty W d i hz
        omega
      · rw [ite_eq_left (And.intro he hz)]
        have hx := H.segment W hg hr d (Nat.pos_of_ne_zero hz) (by omega) hn (hu hz) he
        omega
    · rw [ite_eq_right he,ite_eq_right he,ite_eq_right (fun h => he h.1)]
      omega

end Trace
end BitRace.PlusTrace.Turn
