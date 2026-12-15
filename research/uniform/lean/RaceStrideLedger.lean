import RaceStridePower

/-! 按指数位位置给每栈记账，每个实际移动至多收费一次。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Finset Replay

def gain {b : ℕ} (g : Grid b) (i : ℕ) := max (g.atBit g.n-g.atBit i) (g.atBit i)
def total {b : ℕ} (g : Grid b) := ∑ i ∈ range g.n, 2*gain g (i+1)

variable {p : ℕ} [Fact p.Prime] {S : Type} {P : Plan S} {c : Choice p} {z : Bits}
  {hb : 36≤p.size} {h8 : p%8=5} {g : Grid p.size}
  (H : Trace P p (plan hb h8 g) c z)

def due (d : Bool) (j : ℕ) := if H.slot j=some d then 2*gain g j else 0

theorem cap {b i : ℕ} {G : Grid b} (hi : i≤G.n) : gain G i ≤ b := by
  have := G.last
  have := G.inc.monotone hi
  unfold gain;omega

variable (hg : z ∈ (P.tree p).good) (hr : z ∉ exceptions (plan hb h8 g) c (P.tree p))
include hg hr

theorem segment (d : Bool) {i j : ℕ} (hi : 0 < i) (h : i<j) (hj : j≤g.n)
    (si : H.slot i=some d) (sj : H.slot j=some d) :
    H.meter d i + 2*gain g j + 2*g.atBit i ≤ H.meter d j +
      gap (H.bank d i) (H.bank d j) + 2*reserve p.size + 2*g.atBit j := by
  obtain ⟨hu,x,hx,hi'⟩ := H.holds i hi (h.le.trans hj) d si
  obtain ⟨hv,y,hy,hj'⟩ := H.holds j (hi.trans h) hj d sj
  have hp := distance h hj hg hr (link P p z d (H.order h.le)) hu hv hx hy hi' hj'
  have hf := mono (track P p z) d (H.order h.le)
  have := g.inc h
  have := g.last
  simp only [plan] at hp
  unfold Trace.meter Trace.bank gain
  omega

theorem ledger (d : Bool) (n : ℕ) (hn : n≤g.n) :
    (∑ i ∈ range n, due H d (i+1)) ≤ H.meter d (H.prev d n)+H.drift d n+
      2*g.atBit (H.prev d n)+(if H.prev d n=0 then 0 else 2*p.size)+n*(2*reserve p.size) := by
  induction n with
  | zero => simp [Trace.prev]
  | succ i ih =>
    have h := ih (by omega)
    obtain ⟨hl,hu⟩ := H.earlier d i
    rw [sum_range_succ,Trace.prev,Trace.drift,due,add_mul,one_mul]
    by_cases he : H.slot (i+1)=some d
    · rw [ite_eq_left he,ite_eq_left he]
      rw [ite_eq_right (show i+1≠0 by omega)]
      by_cases hz : H.prev d i=0
      · rw [ite_eq_left hz] at h
        have hx := cap hn
        have hm := mono (track P p z) d (H.order (show H.prev d i ≤ i+1 by omega))
        have := g.inc.monotone (show H.prev d i ≤ i+1 by omega)
        unfold Trace.meter at *
        omega
      · rw [ite_eq_right hz] at h
        rw [ite_eq_left (And.intro he hz)]
        have hx := segment H hg hr d (Nat.pos_of_ne_zero hz) (by omega) hn (hu hz) he
        omega
    · rw [ite_eq_right he,ite_eq_right he,ite_eq_right (fun h => he h.1)]
      omega

def tax (b n : ℕ) := 8*b+2*n*(2*reserve b)

theorem cost : total g ≤ (P.tree p).time z + H.loss + tax p.size g.n := by
  have sideCost (d : Bool) :
      (∑ i ∈ range g.n, due H d (i+1)) ≤ spent (track P p z) d (H.stamp g.n)+
        H.drift d g.n+4*p.size+g.n*(2*reserve p.size) := by
    have h := ledger H hg hr d g.n le_rfl
    have he := (H.earlier d g.n).1
    have hm := mono (track P p z) d (H.order he)
    have := g.inc.monotone he
    have := g.last
    unfold Trace.meter at h
    split at h <;> omega
  have hc : ∀ i ∈ range g.n, 2*gain g (i+1) ≤ due H false (i+1) + due H true (i+1) +
      (if H.slot (i+1)=none then 2*p.size else 0) := by
    intro i hi
    have := cap (G:=g) (i:=i+1) (mem_range.mp hi)
    unfold due
    cases H.slot (i+1) with
    | none => simp;omega
    | some d => cases d <;> simp
  have h := sum_le_sum hc
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at h
  have h₁ := sideCost false
  have h₂ := sideCost true
  have ht := (bill P p z (H.stamp g.n)).trans H.last
  unfold total Trace.loss Trace.variation Trace.missed tax
  change _ ≤ _ + (H.drift false g.n + H.drift true g.n +
    ((range g.n).filter fun i => H.slot (i+1)=none).card*(2*p.size)) + _
  rw [mul_assoc 2 g.n]
  omega

end BitRace.PlusTrace.Turn.Stride
