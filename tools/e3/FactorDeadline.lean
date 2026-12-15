import tools.e3.FactorOrbit

/-! 素数位长时恰好筛去最小因子小于界的输入。把未命中费用和真实后端合并。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem exact_screen (pr : b.Prime) (big : 8 ≤ b) :
    rejects (ones b) ↔ ∃ p, Nat.Prime p ∧ p ∣ ones b ∧ p < floor b := by
  rw [hit_ones]
  constructor
  · rintro (bad|⟨_,k,lo,hi,dv⟩)
    · exact (bad pr).elim
    have a := Nat.mul_le_mul_right b lo
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (by omega : 2*(k*b)+1 ≠ 1)
    have small := Nat.le_of_dvd (by omega : 0 < 2*(k*b)+1) div
    have upper := Nat.mul_le_mul_right b hi
    exact ⟨p,hp,div.trans dv,by unfold floor;rw [Nat.succ_mul (b.size+1)];omega⟩
  · rintro ⟨p,hp,dv,lt⟩
    by_contra miss
    exact lt.not_ge (prime_floor big miss hp dv)

theorem miss_charge (no : ¬ refuses b) (s : schedule (ones b) t) :
    ∃ j, j ≤ b*(b.size+2) ∧ t=2*b+LengthGate.price b b j+price b (b.size+1) := by
  rw [schedule,size_ones,ite_eq_left rfl] at s
  obtain ⟨u,⟨y,i,j,ok,le,e⟩,rfl⟩ := s
  have f : y=false := Bool.eq_false_iff.mpr (fun h => no (.inl (ok.2.1.mp h)))
  rw [ite_eq_right (by simp [f])] at e
  obtain ⟨k,good,rfl⟩ := e
  have a := good.2.2.1.resolve_left (fun h => no (.inr ((finish_iff good).mp h)))
  simp [last] at a
  have ek := le_antisymm good.2.1 a
  exact ⟨j,le,by rw [ok.2.2 f,ek,add_assoc]⟩

theorem full_cost : price exponent (exponent.size+1) = 2507820672 := by
  have e := count_eq exponent
  have a : 14*exponent.bits.count true=126 := by decide +kernel
  rw [a,show 29*exponent+12*exponent.size=4283777 by decide] at e
  rw [price,show countTime exponent=4283651 by omega]
  decide +kernel

theorem precise {m : ℕ} (no : ¬ refuses b) (fee : 2*b+price b (b.size+1)=m) (ok : Installed (Coin.backend D T hk hm) P)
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
      let t := 2508116090 + LengthGate.price exponent exponent j
      (P.plan.tree (ones exponent)).time []+1=t+3 ∧
        ∀ c : Bool, ∀ tail : Bits,
          (P.plan.tree (ones exponent)).time (c::tail)+1 =
            overhead K exponent t + T.steps (ones exponent) [c] := by
  apply precise (b:=exponent) miss _ ok le wheel
  rw [full_cost]
  decide

theorem example_excess (ok : Installed (Coin.backend D T hk hm) P)
    (le : M ≤ exponent) (wheel : D.kill (ones exponent) = false)
    (c : Bool) (costly : fiveCost 16384 10 3188 ≤ T.steps (ones exponent) [c]) (tail : Bits) :
    CM.V exponent + 3633135403 ≤ (P.plan.tree (ones exponent)).time (c::tail)+1 := by
  obtain ⟨_,_,_,all⟩ := example_reached ok le wheel
  rw [all,overhead,clock_example.2.1]
  rw [clock_example.2.2.1] at costly
  omega

end BitRace.Replay.Composite.FactorGate
