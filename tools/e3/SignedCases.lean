import tools.e3.SignedGate

namespace BitRace.Signed

theorem positive : D (25:ZMod 19) 5=0 ∧ D (25:ZMod 19) 5≠25 ∧ D (25:ZMod 5) 1=0 := by
  decide +kernel

theorem adversary : D (8190:ZMod 5459) 1365=0 ∧ D (8190:ZMod 5459) 1365≠8190 ∧
    D (8190:ZMod 1365) 341=0 ∧ ¬Nat.Prime 5459 := by
  have e (n k : ℕ) : D (8190:ZMod n) k=(runPair 8190 n k).1 := by rw [checkPair]; simp
  rw [e,e]
  refine ⟨?_,?_,?_,fun h => ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  have a := (Nat.dvd_prime h).mp (show 53 ∣ 5459 by decide)
  omega

theorem caught : Pattern (-5459) (-4) 1365 (-341) := by
  refine ⟨-3,-1,2,0,?_⟩
  decide +kernel

end BitRace.Signed
