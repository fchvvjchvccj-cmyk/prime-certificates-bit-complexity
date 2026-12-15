import BitRace.Replay.DuoFree
import RaceDuoBarrier

/-! 以非零判定替换末次互素检查，保留原双投影的抽样和逐字输出。 -/

namespace BitRace.PlusTrace.Duo.Free
open Replay

def choose (n a : ℕ) : Bool :=
  if n.size<36 then EuclidStrip.decideAll n else openWord n a && check n a

theorem choose_eq (n a : ℕ) : choose n a = Duo.choose n a := by
  simp only [choose,check_eq,Duo.choose,Duo.attempt]

theorem uniform {n : ℕ} {t : Tree} (len : ∀ z, z ∈ t.leaves ↔ z.length=width n)
    (yes : ∀ z ∈ t.leaves, t.accept z=choose n (read z)) : Uniform n t :=
  ⟨len, fun z h => (yes z h).trans (choose_eq n (read z))⟩

end BitRace.PlusTrace.Duo.Free
