import BitRace.Replay.StretchPairMux
import BitRace.Replay.StretchPairWitness

/-! Concrete and disjoint families that use the two arms of the selector. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux

variable {K J t : ℕ}

theorem picked (bound : t ≤ 75) : pick (5776-t^2) = true := by
  rw [pick,decide_eq_true_eq,Pair.lo,Pair.hi,Pair.offsets bound]
  have tt := Pair.form 0 bound
  simpa only [Pair.member,zero_pow (by decide : 2≠0),Nat.mul_zero,Nat.add_zero] using tt.symm

theorem picks_pair (big : 5776 < 2^K) (j : ℕ) (bound : t ≤ 75)
    (fit : Pair.member ((2^K)^(j+1)) t < (2^K)^J) (x : ℕ) (i : Slot) :
    inspect K J (Pair.member ((2^K)^(j+1)) t) x i = .reject := by
  rw [inspect,which,Pair.below big j bound,picked bound,ite_eq_left rfl,
    Pair.caught big j bound fit,ite_eq_left rfl]

theorem picks_norm (big : 1444 < 2^K) (j : ℕ)
    (fit : norm ((2^K)^(j+1)) < (2^K)^J) (x : ℕ) (i : Slot) :
    inspect K J (norm ((2^K)^(j+1))) x i = .restricted := by
  have block : norm ((2^K)^(j+1)) % 2^K = 23 := by
    rw [show norm ((2^K)^(j+1)) =
      23 + 2^K*((2^K)^j*(152+1444*(2^K)^(j+1))) by unfold norm root; rw [pow_succ'];ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨act,ok⟩ := armed (x:=x) big j fit i
  rw [inspect,which,block,show pick 23 = false by decide +kernel,ite_eq_right (by decide),
    reported,ite_eq_left act,vote,decide_eq_true ok,ite_eq_left rfl]

end BitRace.PowerClass.Stretch.Nineteen.Mux
