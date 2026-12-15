import RaceFeedPrice

/-! 以同一台三轨程序检验两种真实证书并覆盖进位、借位和冗余零。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

open Joint

set_option maxRecDepth 16000 in
theorem goodData : Inputs large exampleN (leftVal+2) (rightVal+2) raw ∧
    Inputs large exampleN leftVal rightVal none := by
  change (0= (0:Carry) ∧ 0=(0:Carry) ∧ traces large exampleN=[leftVal+2,rightVal+2]) ∧
    rightDigits large exampleN=[leftVal,rightVal]
  decide +kernel

theorem badData : Inputs late 14299 13511 11405 raw ∧ Inputs late 14299 13509 11403 none := by
  change (0= (0:Carry) ∧ 0=(0:Carry) ∧ traces late 14299=[13511,11405]) ∧
    rightDigits late 14299=[13509,11403]
  decide +kernel

theorem underflow : Rel 0 1 9 7 8 raw ∧ Rel 2 8 9 9 15 raw ∧
    Narrow.hit 9 7 8=true ∧ Narrow.hit 9 9 15=false ∧ Narrow.hit 9 3 3=false := by
  refine ⟨rawRel (by decide : 2≤9) 0 1,rawRel (by decide : 2≤9) 2 8,?_⟩
  decide +kernel

variable {k : ℕ} (d : Codec 32) (j : Replay.Addr (State 32) ≃ Fin (k+1)) (u a b c : Bits)

theorem winLoop (t : ℕ) :
    loop (compile j (machine d) false) false t (j (active (initial 32 raw))) u c
      (stack (ready d 3 (leftVal+2) exampleN) a) (stack (ready d 3 (rightVal+2) exampleN) b) [] =
      if 3837≤t then some (c.isEmpty,[]) else none := by
  rw [verifier d u a b j (by decide : 0<3) (by decide : 4*exampleN≤(2^32)^3)
    win.1 goodData.1,largeAccepted,Bool.true_and]
  rfl

theorem badLoop (t : ℕ) :
    loop (compile j (machine d) false) false t (j (active (initial 32 raw))) u c
      (stack (ready d 3 13511 14299) a) (stack (ready d 3 11405 14299) b) [] =
      if 3837≤t then some (false,[]) else none := by
  rw [verifier d u a b j (by decide : 0<3) (by decide : 4*14299≤(2^32)^3)
    miss.2.1 badData.1,miss.2.2.2.2.2.2.1,Bool.false_and]
  rfl

theorem tinyLoop (t : ℕ) :
    loop (compile j (machine d) false) false t (j (active (initial 32 raw))) u c
      (stack (ready d 1 0 9) a) (stack (ready d 1 1 9) b) [] =
      if 497≤t then some (c.isEmpty,[]) else none := by
  rw [ver j (halt d u a b underflow.1 (by decide : 0<1) (by decide)
    (by decide) (by decide) (by decide)),underflow.2.2.1,Bool.true_and]
  rfl

theorem emitLoop (o : Bits) (t : ℕ) :
    loop (compile j (machine d) true) true t (j (active (initial 32 none))) u []
      (stack (ready d 3 leftVal exampleN) a) (stack (ready d 3 rightVal exampleN) b) o =
      if 3836≤t then some (true,o.reverse) else none := by
  rw [generator d u a b j (by decide : 0<3) (by decide : 4*exampleN≤(2^32)^3)
    win.1 goodData.2,largeAccepted]
  rfl

end Stream
end BitRace.OrbitEnd.Feed
