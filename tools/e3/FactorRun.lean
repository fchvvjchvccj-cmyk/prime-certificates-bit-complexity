import tools.e3.FactorRound

/-! 只计至第一个真因子。未命中时所有模数均已检查且原串已经复原。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def block (b : ℕ) := (b+1)*cost 5 (width b)
def spend (b k j : ℕ) := (j-k)*block b + (if last b j then b else 0)

def Finish (b j : ℕ) :=
  1 ≤ j ∧ j ≤ b.size+1 ∧ (hit b j=true ∨ last b j=true) ∧
  (∀ i, 1 ≤ i → i < j → hit b i = false)

theorem batch (go : Bool → S) (pos : 0 < b) (fuel k d r : ℕ) (e : k+fuel=b.size)
    (prior : ∀ i, 1 ≤ i → i ≤ k → hit b i = false) :
    ∃ j, Finish b j ∧ k < j ∧
      Step (core go L) (enter .init) []
        (tape (width b) b d (k*b) r (b.size+k)) []
        (enter (.clear (hit b j))) [] (work b j) (saved (last b j) b) (spend b k j) := by
  induction fuel using Nat.strong_induction_on generalizing k d r with
  | ind fuel ih =>
    have k_le : k ≤ b.size := by omega
    have a := single (L:=L) go pos k_le d r
    by_cases endNow : hit b (k+1)=true ∨ last b (k+1)=true
    · refine ⟨k+1,⟨by omega,by omega,endNow,fun i lo hi => prior i lo (by omega)⟩,
        by omega,?_⟩
      have endEq : dest b (k+1) = .clear (hit b (k+1)) := by
        unfold dest
        cases c : hit b (k+1)
        · simp [endNow.resolve_left (by simp [c])]
        · rfl
      have clock : spend b k (k+1) = tick b (k+1) := by
        unfold spend tick block
        cases last b (k+1) <;> simp <;> ring
      rw [endEq,← clock] at a
      exact a
    · have clear := Bool.eq_false_iff.mpr (mt Or.inl endNow)
      have more := Bool.eq_false_iff.mpr (mt Or.inr endNow)
      have lt : k < b.size := by simp [last] at more;omega
      have old (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ k+1) : hit b i=false := by
        by_cases h : i=k+1
        · rwa [h]
        · exact prior i lo (by omega)
      obtain ⟨j,ok,lb,next⟩ := ih (fuel-1) (by omega) (k+1) b (rem ((k+1)*b) b) (by omega) old
      refine ⟨j,ok,by omega,?_⟩
      have ex : dest b (k+1)=.init := by simp [dest,clear,more]
      have emp : saved (last b (k+1)) b=[] := by simp [saved,more]
      have clock : spend b k j=tick b (k+1)+spend b (k+1) j := by
        rw [spend,show j-k=j-(k+1)+1 by omega,spend,tick,more,block]
        simp
        ring
      rw [ex,emp] at a
      rw [clock]
      exact a.trans next

theorem finish_iff (ok : Finish b j) : hit b j=true ↔ detects b := by
  obtain ⟨lo,le,out,prior⟩ := ok
  constructor
  · intro h
    rw [hit,decide_eq_true_eq] at h
    exact ⟨h.1,j,lo,le,h.2⟩
  · rintro ⟨w,i,pos,hi,div⟩
    rcases out with yes|done
    · exact yes
    simp [last] at done
    have h : hit b i=true := by rw [hit,decide_eq_true_eq];exact ⟨w,div⟩
    by_cases eq : i=j
    · rwa [← eq]
    · rw [prior i pos (by omega)] at h;contradiction

end BitRace.Replay.Composite.FactorGate
