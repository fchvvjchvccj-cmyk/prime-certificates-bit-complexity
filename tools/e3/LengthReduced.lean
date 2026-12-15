import tools.e3.LengthClose

/-! 分离非全一漏筛与素指数全一合数。对后一类，观察器放行后两条标记分支都必须计价。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem hit_ones (b : ℕ) : rejects (ones b) ↔ ¬ b.Prime := by
  rw [rejects,size_ones,ite_eq_left rfl]

theorem stopped_ones {J : Ternary.Tail S} {A : OddPlan (LengthGate.Front S)}
    (ok : Installed J A) (lb : 131072 ≤ b) (bad : ¬ b.Prime) :
    ∃ t, 16*t ≤ b^2 ∧ t < CM.V b ∧ ∀ z : Bits,
      (A.plan.tree (ones b)).accept z = false ∧ (A.plan.tree (ones b)).time z + 1 = t := by
  obtain ⟨t,_,a⟩ := refuses ok (odd_ones (by omega : 0 < b))
    (by rwa [size_ones]) ((hit_ones b).mpr bad)
  have h := a []
  rw [size_ones] at h
  exact ⟨t+3,by omega,by omega,fun z => ⟨(a z).1,(a z).2.1⟩⟩

theorem survivor (hp : b.Prime) (pos : 0 < n) (small : n < b) :
    n.Coprime (ones b) := by
  apply ShapeTest.Power.transfer (r:=n) hp.pos _ pos le_rfl
  intro x hx le
  exact (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr (le.trans_lt small)) (Nat.le_of_dvd hx h))).symm

theorem last_pair (ok : Installed (Coin.backend D T hk hm) P)
    (hp : b.Prime) (big : M ≤ (ones b).size) (wheel : D.kill (ones b) = false) :
    ∃ j, schedule (ones b) j ∧ (P.plan.tree (ones b)).time [] + 1 = j+3 ∧
      (∀ c : Bool, ∀ tail : Bits, (P.plan.tree (ones b)).time (c::tail)+1 =
        overhead K b j + T.steps (ones b) [c]) ∧
      ((∀ z : Bits, z.length ≤ BitRace.budget b →
        (P.plan.tree (ones b)).time z + 1 < CM.V b) ↔
        ∀ c : Bool, overhead K b j + T.steps (ones b) [c] < CM.V b) := by
  have lb : 131072 ≤ b := by rw [size_ones] at big;omega
  have odd := odd_ones hp.pos
  have live := both_live lb big (fun _ pos le => survivor hp pos (by omega)) K
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big (fun h => (hit_ones b).mp h hp)
  have full (c : Bool) (tail : Bits) : (P.plan.tree (ones b)).time (c::tail)+1 =
      overhead K b t + T.steps (ones b) [c] := by
    rw [clock,live_price odd big wheel _ (live c),size_ones,overhead];omega
  refine ⟨t,s,empty,full,?_⟩
  constructor
  · intro all c
    rw [← full c []]
    exact all [c] (by simp [BitRace.budget];omega)
  · intro both z _
    cases z with
    | nil => have h := both false; unfold overhead at h;omega
    | cons c tail => rw [full];exact both c

def OtherCases (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S) :=
  ∀ n : ℕ, ¬n.Prime → Odd n → M ≤ n.size → n ≠ ones n.size →
    ¬Ternary.detects n → D.kill n=false →
    ∀ j : ℕ, (0 < j ↔ Ternary.near n) → j ≤ Ternary.rounds n.size →
      ∀ z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
        Coin.allowance K n.size j + T.steps n z < CM.V n.size

def MersenneCases (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S) :=
  ∀ b : ℕ, b.Prime → ¬(ones b).Prime → M ≤ b → D.kill (ones b)=false →
    ∀ c : Bool, overhead K b (bound b - 3) + T.steps (ones b) [c] < CM.V b

theorem reduce (other : OtherCases D T) (mersenne : MersenneCases D T) : Remaining D T := by
  intro n bad odd big miss t sch wheel z live
  unfold schedule at sch
  unfold rejects at miss
  by_cases eq : n = ones n.size
  · rw [ite_eq_left eq] at miss sch
    have hp := not_not.mp miss
    obtain ⟨_,_,_,ok,le,rfl⟩ := sch
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (live.2.2.1.trans (Brief.one n.size))
    have no : ¬(ones n.size).Prime := by rw [← eq];exact bad
    have w : D.kill (ones n.size) = false := by rw [← eq];exact wheel
    have h := mersenne n.size hp no big w c
    rw [← eq] at h
    have a := affordable ok.1 le
    unfold overhead at *
    omega
  · rw [ite_eq_right eq] at miss sch
    obtain ⟨j,sel,hi,rfl⟩ := sch
    exact other n bad odd big eq miss wheel j sel hi z live

end BitRace.Replay.Composite.LengthGate
