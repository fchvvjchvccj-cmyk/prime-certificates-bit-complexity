import tools.e3.FactorCells

/-! 每趟把 r 更新为 2r+1 或 2r−2h，并比较下一趟是否要减模。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem spinning (s b d h r f z : ℕ) (q : Spin)
    (e : 2*r+q.c.val=z+sub q.neg h+2)
    (hb : b < 2^s) (hd : d+q.plus.toNat < 2^s) (hh : h < 2^s) (hz : z < 2^s) :
    let w := walk rule q (rows s b d h r f)
    w.2=rows s b (d+q.plus.toNat) h z f ∧
    (w.1.same=true ↔ q.same=true ∧ b=d+q.plus.toNat) ∧
    (w.1.zero=true ↔ q.zero=true ∧ z=0) ∧
    w.1.cmp=order z h q.cmp := by
  induction s generalizing b d h r f z q with
  | zero =>
    have db : d+q.plus.toNat=0 := by omega
    have : b=0 := by omega
    have : h=0 := by omega
    have : z=0 := by omega
    subst b h z
    simp [rows,walk,order,db]
  | succ s ih =>
    rw [pow_succ] at hb hd hh hz
    obtain ⟨et,eq,ea,ec⟩ := split_spin q d h r z e
    let a := (lo d).toNat + q.plus.toNat
    let t := total q (lo h) (lo r)
    let q' := (digitStep q (lo b) (lo d) (lo h) (lo r) (decide (f=0))).1
    have dc : d/2+q'.plus.toNat=(d+q.plus.toNat)/2 := ec
    have core := ih (b/2) (d/2) (h/2) (r/2) (f-1) (z/2) q' eq
      (by omega) (by omega) (by omega) (by omega)
    dsimp only at core
    rw [dc] at core
    have step : rule q (col (lo b) (lo d) (lo h) (lo r) (decide (f=0))) =
        (q',col (lo b) (lo (d+q.plus.toNat)) (lo h) (lo z) (decide (f=0))) := by
      change (q',col (lo b) (lo a) (lo h) (lo t) (decide (f=0))) = _
      rw [(lo_iff a _).mpr ea,(lo_iff t _).mpr et]
    simp only [rows,walk,step,core.1,core.2.1,core.2.2.1,core.2.2.2,true_and]
    rw [digit] at ea
    simp only [q',digitStep,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      lo_iff,lo_zero,et,ea,digit,higher,and_true]
    simp only [and_assoc]
    constructor <;> apply and_congr_right <;> intro _ <;> omega

def bitTest (h r : ℕ) := decide (h ≤ r)
def double (h r : ℕ) := if h ≤ r then 2*r-2*h else 2*r+1
theorem next_eq (h r : ℕ) :
    2*r+(spin (bitTest h r)).c.val = double h r+sub (bitTest h r) h+2 := by
  by_cases c : h ≤ r <;> simp [spin,bitTest,c,double,sub]

theorem spin_trip (s b d h r f : ℕ) (hb : b < 2^s) (hd : d < b)
    (hh : 2*h < 2^s) (hr : r ≤ 2*h) :
    let w := both (act rule) (spin (bitTest h r)) (rows s b d h r f)
    w.2=rows s b (d+1) h (double h r) f ∧
    (w.1.same=true ↔ b=d+1) ∧ (w.1.zero=true ↔ double h r=0) ∧
    (decide (w.1.cmp ≠ .less)) = bitTest h (double h r) := by
  have a := spinning s b d h r f _ _ (next_eq h r) hb
    (by change d+1 < _;omega) (by omega) (by unfold double;split <;> omega)
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false]
  simp only [show (spin (bitTest h r)).plus.toNat=1 from rfl,show (spin (bitTest h r)).same=true from rfl,show (spin (bitTest h r)).zero=true from rfl,true_and] at a
  refine ⟨a.1,a.2.1,a.2.2.1,?_⟩
  rw [a.2.2.2]
  change decide (order (double h r) h .same ≠ .less) = _
  by_cases e : double h r < h
  · simp [order,bitTest,e,not_le.mpr e]
  · simp [bitTest,le_of_not_gt e,order,e];split <;> decide

end BitRace.Replay.Composite.FactorGate
