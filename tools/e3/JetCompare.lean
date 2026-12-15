import tools.e3.JetReduced

/-! 同一位长下比较两个真实停轮，分别处理早退和跑满。上轮刚好漏掉的最小素因子在本轮首次命中。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (Dual width left right mode gap rows row_length stack_length dual rule xval yval saved
  reset fresh Reset col count_eq countTime prepared Load loader pair hit low)
open FactorGate (bitTest rem rem_step rem_bound)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem faster (hb : 131072 ≤ b) (old : DuoGate.Finish b i) (curr : Finish b j) :
    price b j < DuoGate.price b i := by
  have prior := curr.2.2.2
  have pos := old.1
  have hi := old.2.1
  by_cases full : i=b.size+3
  · rw [full]
    apply lt_of_le_of_lt _ (full_price hb)
    have le := Nat.mul_le_mul_right (block b) curr.2.1
    simp only [price,spend,Nat.sub_zero,last,le_refl,decide_true,ite_true]
    by_cases he : rounds b ≤ j <;> simp [he] <;> omega
  have no : DuoGate.last b i=false := by simp [DuoGate.last];omega
  have hitOld := old.2.2.1.resolve_right (by simp [no])
  have le : j ≤ i := by
    by_contra! bad
    rw [prior i pos bad] at hitOld
    contradiction
  have lt : last b j=false := by simp [last,more (by omega : 8 ≤ b)];omega
  have less : block b < DuoGate.block b := by
    unfold block DuoGate.block
    exact Nat.mul_lt_mul_of_pos_right (by omega : (b+1)/2+1 < b+1) (by unfold cost;omega)
  have := lt_of_le_of_lt (Nat.mul_le_mul_right (block b) le) (Nat.mul_lt_mul_of_pos_left less pos)
  simp only [price,DuoGate.price,spend,DuoGate.spend,lt,no,Nat.sub_zero,Bool.false_eq_true,ite_false]
  unfold width DuoGate.width
  omega

theorem previous_hit : hit DuoGate.exponent 22=true := by
  rw [hit,decide_eq_true_eq]
  refine ⟨by decide,Or.inl ?_⟩
  rw [show 2*left DuoGate.exponent (22*DuoGate.exponent)+1=DuoGate.modulus by decide]
  exact DuoGate.counter.1

theorem previous_round (ok : Finish DuoGate.exponent j) : j=22 := by
  have le : j ≤ 22 := by
    by_contra! h
    have a := ok.2.2.2 22 (by decide) h
    rw [previous_hit] at a
    contradiction
  by_contra! h
  have yes := ok.2.2.1.resolve_right (by rw [last,show rounds DuoGate.exponent=41 by decide];simp;omega)
  rw [hit,decide_eq_true_eq] at yes
  exact DuoGate.miss (.inr ⟨yes.1,j,ok.1,by rw [show DuoGate.exponent.size=18 by decide];omega,yes.2⟩)


theorem previous_rejected {J : Ternary.Tail S} {P : OddPlan (Front S)} (ok : Installed J P) :
    ∃ t, 4*t ≤ DuoGate.exponent^2 ∧ t < CM.V DuoGate.exponent ∧ ∀ z : Bits,
      (P.plan.tree (ones DuoGate.exponent)).accept z = false ∧
      (P.plan.tree (ones DuoGate.exponent)).time z + 1 = t := by
  have h := previous_hit
  rw [hit,decide_eq_true_eq] at h
  exact stopped_ones ok (by decide) (.inr ⟨h.1,22,by decide,by decide,h.2⟩)

theorem previous_cost : price DuoGate.exponent 22 = 1823384177 := by
  have e := count_eq DuoGate.exponent
  rw [show 16*DuoGate.exponent.bits.count true=144 by decide +kernel,
    show 33*DuoGate.exponent+14*DuoGate.exponent.size=4977543 by decide] at e
  rw [price,show countTime DuoGate.exponent=4977399 by omega]
  decide +kernel

end BitRace.Replay.Composite.JetGate
