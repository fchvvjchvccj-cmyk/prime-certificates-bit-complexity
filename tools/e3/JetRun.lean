import tools.e3.JetRound

/-! 按轮次给出首个命中，未命中必须走完整个双轨循环。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (left right mode gap rows row_length stack_length xval yval saved count_eq countTime prepared Load loader pair hit low locate)
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def block (b : ℕ) := ((b+1)/2+1)*cost 6 (width b)
def spend (b k j : ℕ) := (j-k)*block b + (if last b j then b else 0)

def detects (b : ℕ) := 11 ≤ width b ∧ ∃ k, 1 ≤ k ∧ k ≤ rounds b ∧ pair b k

def Finish (b j : ℕ) :=
  1 ≤ j ∧ j ≤ rounds b ∧ (hit b j=true ∨ last b j=true) ∧
  (∀ i, 1 ≤ i → i < j → hit b i = false)

theorem batch (go : Bool → S) (pos : 1 < b) (fuel k d r t : ℕ) (e : k+fuel+1=rounds b)
    (prior : ∀ i, 1 ≤ i → i ≤ k → hit b i = false) :
    ∃ j, Finish b j ∧ k < j ∧
      Step (core go L) (enter (.init (advance b k))) []
        (stack (rows (width b) b d (k*b) r t (progress b k)) []) []
        (enter (.clear (hit b j))) [] (work b j) (saved (last b j) b) (spend b k j) := by
  induction fuel using Nat.strong_induction_on generalizing k d r t with
  | ind fuel ih =>
    have k_le : k < rounds b := by omega
    have a := single (L:=L) go pos k_le d r t
    by_cases endNow : hit b (k+1)=true ∨ last b (k+1)=true
    · refine ⟨k+1,⟨by omega,by omega,endNow,fun i lo hi => prior i lo (by omega)⟩,
        by omega,?_⟩
      have endEq : dest b (k+1) = .clear (hit b (k+1)) := by
        unfold dest
        cases c : hit b (k+1)
        · simp [endNow.resolve_left (by simp [c])]
        · rfl
      have clock : spend b k (k+1) = tick b (k+1) := by
        unfold spend tick ticks block
        cases last b (k+1) <;> simp <;> ring
      rw [endEq,← clock] at a
      exact a
    · have clear := Bool.eq_false_iff.mpr (mt Or.inl endNow)
      have more := Bool.eq_false_iff.mpr (mt Or.inr endNow)
      have lt : k+1 < rounds b := by simp [last] at more;omega
      have old (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ k+1) : hit b i=false := by
        by_cases h : i=k+1
        · rwa [h]
        · exact prior i lo (by omega)
      obtain ⟨j,ok,lb,next⟩ := ih (fuel-1) (by omega) (k+1) b (xval b ((k+1)*b) b) (yval ((k+1)*b) b) (by omega) old
      refine ⟨j,ok,by omega,?_⟩
      have ex : dest b (k+1)=.init (advance b (k+1)) := by simp [dest,clear,more]
      have emp : saved (last b (k+1)) b=[] := by simp [saved,more]
      have clock : spend b k j=tick b (k+1)+spend b (k+1) j := by
        rw [spend,show j-k=j-(k+1)+1 by omega,spend,tick,more,ticks,block]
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

end BitRace.Replay.Composite.JetGate
