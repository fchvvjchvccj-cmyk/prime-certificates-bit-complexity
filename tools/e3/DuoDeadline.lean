import tools.e3.DuoOrbit

/-! 相同首位及任意证书后缀下，五列段单独在时限内，合并必要前置费后超时。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem old_cost : price FactorGate.exponent 5 = 814325603 := by
  have e := count_eq FactorGate.exponent
  rw [show 16*FactorGate.exponent.bits.count true=144 by decide +kernel,
    show 33*FactorGate.exponent+14*FactorGate.exponent.size=4874649 by decide] at e
  rw [price,show countTime FactorGate.exponent=4874505 by omega]
  decide +kernel

theorem miss_charge (no : ¬ refuses b) (s : schedule (ones b) t) :
    ∃ j, j ≤ b*(b.size+2) ∧ t=2*b+LengthGate.price b b j+price b (b.size+3) := by
  rw [schedule,size_ones,ite_eq_left rfl] at s
  obtain ⟨u,⟨y,i,j,ok,le,e⟩,rfl⟩ := s
  have f : y=false := Bool.eq_false_iff.mpr (fun h => no (.inl (ok.2.1.mp h)))
  rw [ite_eq_right (by simp [f])] at e
  obtain ⟨k,good,rfl⟩ := e
  have a := good.2.2.1.resolve_left (fun h => no (.inr ((finish_iff good).mp h)))
  simp [last] at a
  have ek := le_antisymm good.2.1 a
  exact ⟨j,le,by rw [ok.2.2 f,ek,add_assoc]⟩

theorem full_cost : price exponent (exponent.size+3) = 3476585772 := by
  have e := count_eq exponent
  have a : 16*exponent.bits.count true=144 := by decide +kernel
  rw [a,show 33*exponent+14*exponent.size=4977543 by decide] at e
  rw [price,show countTime exponent=4977399 by omega]
  decide +kernel

theorem precise {m : ℕ} (no : ¬ refuses b) (fee : 2*b+price b (b.size+3)=m) (ok : Installed (Coin.backend D T hk hm) P)
    (le : M ≤ b) (wheel : D.kill (ones b) = false) :
    ∃ j, j ≤ b*(b.size+2) ∧
      let t := m + LengthGate.price b b j
      (P.plan.tree (ones b)).time []+1=t+3 ∧
        ∀ c : Bool, ∀ tail : Bits,
          (P.plan.tree (ones b)).time (c::tail)+1 =
            overhead K b t + T.steps (ones b) [c] := by
  obtain ⟨t,s,empty,all,_⟩ := last_pair (b:=b) ok no (by rw [size_ones];exact le) wheel
  obtain ⟨j,lo,eq⟩ := miss_charge (b:=b) (t:=t) no s
  have charge : m + LengthGate.price b b j = t := by
    omega
  exact ⟨j,lo,by dsimp only;rw [charge];exact ⟨empty,all⟩⟩

theorem example_reached (ok : Installed (Coin.backend D T hk hm) P)
    (le : M ≤ exponent) (wheel : D.kill (ones exponent) = false) :
    ∃ j, j ≤ exponent*(exponent.size+2) ∧
      let t := 3476887426 + LengthGate.price exponent exponent j
      (P.plan.tree (ones exponent)).time []+1=t+3 ∧
        ∀ c : Bool, ∀ tail : Bits,
          (P.plan.tree (ones exponent)).time (c::tail)+1 =
            overhead K exponent t + T.steps (ones exponent) [c] := by
  apply precise (b:=exponent) miss _ ok le wheel
  rw [full_cost]
  decide

theorem example_excess (ok : Installed (Coin.backend D T hk hm) P)
    (le : M ≤ exponent) (wheel : D.kill (ones exponent) = false)
    (c : Bool) (costly : fiveCost 16384 10 2500 ≤ T.steps (ones exponent) [c]) (tail : Bits) :
    CM.V exponent + 599597371 ≤ (P.plan.tree (ones exponent)).time (c::tail)+1 := by
  obtain ⟨_,_,_,all⟩ := example_reached ok le wheel
  rw [all,overhead,clock_example.2.1]
  rw [clock_example.2.2.1] at costly
  omega

theorem segment_alone : fiveCost 16384 10 2500 + 2877290064 = CM.V exponent := by
  rw [clock_example.2.1,clock_example.2.2.1]

end BitRace.Replay.Composite.DuoGate
