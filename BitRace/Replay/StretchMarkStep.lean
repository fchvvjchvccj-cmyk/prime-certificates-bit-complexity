import BitRace.Replay.StretchRevolve

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Crank
open Wheel

def phase (j : ℕ) : Fin 4 := ⟨j%4,by omega⟩
def pulse (j : ℕ) := 2^(j/4)
def moving (j : ℕ) := decide (phase j=3)

theorem phase_succ (j : ℕ) : phase j+1=phase (j+1) := by
  apply Fin.ext
  change (j%4+1)%4=(j+1)%4
  omega

theorem moving_iff (j : ℕ) : moving j=true ↔ j%4=3 := by
  rw [moving,decide_eq_true_eq,Fin.ext_iff]
  rfl

theorem tag_succ (j : ℕ) : tag (moving j) (pulse j)=pulse (j+1) := by
  unfold tag pulse
  split
  · rename_i h
    have := (moving_iff j).mp h
    rw [show (j+1)/4=j/4+1 by omega,pow_succ']
  · rename_i h
    have := mt (moving_iff j).mpr h
    rw [show (j+1)/4=j/4 by omega]

theorem stop_iff {j J : ℕ} (h : j<4*J) :
    (moving j && bit ((2*pulse j)/2^J))=true ↔ j+1=4*J := by
  rw [Bool.and_eq_true,moving_iff,pulse,← pow_succ']
  by_cases eq : j+1=4*J
  · rw [show j/4+1=J by omega,Nat.div_self (by positivity),eq]
    exact iff_of_true ⟨by omega,by decide⟩ rfl
  · have v : j%4=3 → j/4+1<J := by omega
    refine iff_of_false ?_ eq
    rintro ⟨r,s⟩
    have e : (2:ℕ)^(j/4+1)<2^J := pow_lt_pow_right₀ (by decide) (v r)
    rw [Nat.div_eq_of_lt e] at s
    contradiction

end BitRace.PowerClass.Stretch.Sparse.Descend.Crank
