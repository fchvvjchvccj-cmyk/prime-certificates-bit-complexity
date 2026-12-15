import tools.e3.IntervalGap

/-! 用统一的二进制长度写出多项式区间界，保留显式常数。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
variable {k u : ℕ}

theorem narrow (hu : 131072 ≤ u) : 4096*(u.size+1) ≤ u := by
  have hi : 17 < u.size := Nat.lt_size.mpr (by norm_num;omega)
  have step (i : ℕ) (lo : 17 ≤ i) : 4096*(i+2) ≤ 2^i := by
    induction i,lo using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ];omega
  have := step (u.size-1) (by omega)
  have := Nat.lt_size.mp (show u.size-1 < u.size by omega)
  omega

theorem polynomial (hk : 131072 ≤ k.size) (count : u.primeFactors.card ≤ k)
    (hu : 0 < u) (y : ℕ) :
    ∃ j < 2^(13*k.size+k.size/4), (y+j).Coprime u := by
  let a := k.size
  let l := a+11*(a.size+1)+2
  have ha : 131072 ≤ a := hk
  have small := narrow ha
  have size : (l-1).size ≤ a.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self a
    unfold l
    omega
  have room : 2^(budget l+l) ≤ 2^(13*k.size+k.size/4) := by
    apply Nat.pow_le_pow_right (by decide)
    change budget l+l ≤ 13*a+a/4
    unfold budget
    have eq : l = a+11*(a.size+1)+2 := rfl
    omega
  have safe : 2^(11*(l-1).size+1)*(2*k) < 2^l := by
    calc
      _ < 2^(11*(l-1).size+1)*(2*2^a) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self k) (by decide)
      _ ≤ 2^l := by
        rw [← pow_succ',← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have eq : l = a+11*(a.size+1)+2 := rfl
        omega
  by_cases zero : y=0
  · exact ⟨1,one_lt_pow₀ (by decide) (by omega),by simp [zero]⟩
  obtain ⟨i,lo,hi,good⟩ := survivors (by unfold l;omega : 1 ≤ l) room hu count safe (y-1)
  exact ⟨i+1-y,by omega,by rw [show y+(i+1-y)=i+1 by omega];exact good⟩

theorem gap (hk : 131072 ≤ k.size) : Gap k (2^(13*k.size+k.size/4)) :=
  fun _ hu _ count y => polynomial hk count hu y

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval
