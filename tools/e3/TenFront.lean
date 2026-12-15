import tools.e3.TenCount
import tools.e3.TenFrame
import tools.e3.CarrySweep

/-! 由确定性把试除和双步筛的精确运行接到已安装的抽样程序。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {S : Type} {b : ℕ}

def frontTime (b : ℕ) := 2*b+(LengthGate.price b b (LengthGate.harmonic b (b-1))+price b (rounds b))

theorem exact_run (J : Ternary.Tail S) (no : ¬ refuses b) :
    Runs (program J) (.inl .one) (ones b).bits.tail [] []
      (timed (frontTime b) (Ternary.outcome J (ones b) false)) := by
  have hp : b.Prime := not_not.mp (fun h => no (.inl h))
  have h := hp.one_lt
  have odd := odd_ones hp.pos
  have gt := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
  obtain ⟨j,ok,r⟩ := loop_run J h
  have f := Bool.eq_false_iff.mpr (mt (finish_iff ok).mp (fun u => no (.inr u)))
  have e := ok.2.2.1.resolve_left (by simp [f])
  simp [last] at e
  rw [f,le_antisymm ok.2.1 e] at r
  have run : Runs (test J) (.inl .count) [] (ones b).bits.reverse []
      (timed (LengthGate.price b b (LengthGate.harmonic b (b-1))+price b (rounds b))
        (Ternary.outcome J (ones b) false)) := by
    rw [all_bits,List.reverse_replicate,timed_add,LengthGate.price,timed_add]
    apply LengthGate.prepared
    apply Frame.swapped
    apply LengthGate.execute _ (LengthGate.prime_path hp) (Nat.size_le.mp le_rfl)
    apply Frame.swapped
    exact Ternary.keep r
  rw [frontTime,show 2*b=2*(ones b).size by rw [size_ones],timed_add]
  apply LengthGate.read_odd _ odd (by omega)
  rw [select,ite_eq_left ((LengthGate.full_iff odd).mpr (by rw [size_ones]))]
  exact reroute (L:=test J) (branch J) Sum.inl (fun _ => rfl) run

theorem exact_prefix : frontTime exponent = 3884816840 := by
  rw [frontTime,LengthGate.actual_price,full_cost]
  decide

theorem unique_time {J : Ternary.Tail S} {P : OddPlan (Front S)} (ok : Installed J P)
    (no : ¬ refuses b) (z : Bits) :
    (P.plan.tree (ones b)).time z = (J.tree (ones b)).time z + frontTime b + 1 := by
  have odd := Nat.odd_iff.mp (odd_ones (show 0 < b from
    (show b.Prime from not_not.mp (fun h => no (.inl h))).pos))
  have r := P.runs _ odd
  rw [ok.1,ok.2.1.1] at r
  have e := CarryTrap.Clock.unique r (exact_run J no)
  simp only [OddPlan.plan,OddPlan.wrapped,odd,ite_true,e,Ternary.outcome,
    Bool.false_eq_true,ite_false,Tree.time,timed_time]

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {M : ℕ} {Q : Type}
    {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {ext : Mont.Ext 16384}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep 16384) M (Sample.width 0) S}
    {hk : 16384 ≤ 16384} {hm : 8*16384 ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place 16384 M Q S))}

theorem live (le : M ≤ exponent) (c : Bool) :
    Focus.live (Brief.keep 16384) M (Sample.width 0) input [c] :=
  both_live (b:=exponent) (by decide) (by rwa [size_ones])
    (fun _ pos hi => LengthGate.survivor exponent_prime pos (by unfold exponent;omega)) _ c

theorem charged (ok : Installed (Coin.backend D T hk hm) P)
    (le : M ≤ exponent) (wheel : D.kill input=false) :
    (P.plan.tree input).time [] + 1 = 3884816843 ∧
    ∀ c : Bool, ∀ tail : Bits, (P.plan.tree input).time (c::tail) + 1 =
      4075698083 + T.steps input [c] := by
  have time := unique_time ok miss
  rw [exact_prefix] at time
  constructor
  · rw [input,time]
    change 1 + 3884816840 + 1 + 1 = _
    rfl
  intro c tail
  rw [input,time]
  change (Coin.fork (D.work T input) (D.answer T input)).time (c::tail) + 3884816840 + 1 + 1 = _
  rw [Coin.time,live_price (n:=input) (odd_ones exponent_prime.pos) (by rwa [input,size_ones]) wheel _ (live le c),
    show input.size=exponent from size_ones _,show Coin.base 16384 exponent=190881234 by decide +kernel]
  unfold input
  omega

end BitRace.Replay.Composite.JetGate.TenFrame
