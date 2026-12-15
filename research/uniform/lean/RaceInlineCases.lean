import RaceInlineShortcut
import RaceJointSeeds

namespace BitRace.OrbitEnd.Inline
open Joint EF.Criterion Sweep PlusTrace

def badPlan : Joint.Tree :=
  .fork (.fork (.left (.left (.left (.right .tip)))) .tip) (.left (.right .tip))

def late : Cert := ⟨6,1762,65,997,259,false,[2,3],[13,5],badPlan⟩

theorem miss : 14299=79*181 ∧ readySix late 14299=true ∧ rightDigits late 14299=[13509,11403] ∧
    (13509:ZMod 14299)≠0 ∧ (11403:ZMod 14299)≠0 ∧ (13509:ZMod 14299)*11403=0 ∧
    late.run 14299=false ∧ run late 14299=false := by decide +kernel

theorem shortWin : run short 39367=true ∧ run dual 39367=true ∧ run small 39367=true ∧
    fast dual 39367=true ∧ readySix short 39367=false := by decide +kernel

def leftVal := 478818306916146358555556
def rightVal := 541741231392420333266278

set_option maxRecDepth 16000 in
theorem win : readySix large exampleN=true ∧ rightDigits large exampleN=[leftVal,rightVal] ∧
    run large exampleN=true ∧ fast large exampleN=true := by decide +kernel

theorem seedWin : run (issue blank exampleN 11 5) exampleN=true := by
  rw [generated];exact win.2.2.1

set_option maxRecDepth 16000 in
theorem fullFrame : digits large exampleN=
    [604462909855043753607167,137259327214663510155319,leftVal,rightVal] ∧
    Premise large exampleN := by
  unfold Premise
  decide +kernel

theorem atWidth {n : ℕ} (h : n.size=131072) : Joint.depth n=17 := by
  rw [Joint.depth,h];decide +kernel

theorem clocks : Joint.depth exampleN=7 ∧
    3*Hardware.bill 16384 9+2=95554514 ∧ Mont.bill 16384 9+2=21234350 ∧
    3*Hardware.bill 32 3+2=21098 ∧ Mont.bill 32 3+2=4694 ∧
    3*Hardware.bill 16384 9-3*Mont.bill 16384 9=31851468 := by
  decide +kernel

theorem loaded {k : ℕ} (e : Hardware.Full 32)
    (j : Replay.Addr (Narrow.Control 32) ≃ Fin (k+1)) (u c a b : Bits) (t : ℕ) :
    loop (Replay.compile j (Narrow.program e) false) false t
      (j (Replay.active (.inl (Narrow.initial 32)))) u c
      (stack (MulDigit.rows e 3 leftVal rightVal exampleN 0 1) a) b [] =
    if 4694≤t then some (c.isEmpty,[]) else none := by
  rw [narrowCompiled e j u c a b (by decide : 0<3)
    (by decide : 4*exampleN≤(2^32)^3) win.1 win.2.1,largeAccepted,Bool.true_and]
  rfl

theorem rejected {k : ℕ} (e : Hardware.Full 32)
    (j : Replay.Addr (Narrow.Control 32) ≃ Fin (k+1)) (u c a b : Bits) (t : ℕ) :
    loop (Replay.compile j (Narrow.program e) false) false t
      (j (Replay.active (.inl (Narrow.initial 32)))) u c
      (stack (MulDigit.rows e 3 13509 11403 14299 0 1) a) b [] =
    if 4694≤t then some (false,[]) else none := by
  rw [narrowCompiled e j u c a b (by decide : 0<3)
    (by decide : 4*14299≤(2^32)^3) miss.2.1 miss.2.2.1,miss.2.2.2.2.2.2.1,Bool.false_and]
  rfl

end BitRace.OrbitEnd.Inline
