import tools.e3.FactorSpin

/-! 每轮清零计数及余数，把半模数加上 b 并消耗一个进度位。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

structure Reset where
  c : Bool
  pending : Bool
  last : Bool
  seen : Fin 10
  deriving Fintype

def reset : Reset := ⟨false,true,true,0⟩

def newCell (q : Reset) (b h u : Bool) : Reset × Column 5 :=
  let a := b.toNat+h.toNat+q.c.toNat
  let w := u && !q.pending
  (⟨small a,q.pending && !u,q.last && !w,⟨min (q.seen.val+1) 9,by omega⟩⟩,
    col b false (lo a) false w)

def fresh : Rule Reset 5 := fun q w => newCell q w.val[1]! w.val[3]! w.val.head!

theorem marker (f : ℕ) (p : Bool) :
    ((decide (f=0)) && !p) = decide (f+p.toNat=0) ∧
    f-1+(p && !(decide (f=0))).toNat = f+p.toNat-1 := by
  cases p <;> by_cases e : f=0 <;> simp [e];omega

theorem resetting (s b d h r f : ℕ) (q : Reset) :
    let w := walk fresh q (rows s b d h r f)
    w.2=rows s b 0 (b+h+q.c.toNat) 0 (f+q.pending.toNat) ∧
    (w.1.last=true ↔ q.last=true ∧ s ≤ f+q.pending.toNat) ∧
    w.1.seen.val=min (q.seen.val+s) 9 := by
  induction s generalizing b d h r f q with
  | zero => simp [walk,rows];omega
  | succ s ih =>
    let u := decide (f=0)
    let a := (lo b).toNat+(lo h).toNat+q.c.toNat
    let q' := (newCell q (lo b) (lo h) u).1
    have c : q.c.toNat ≤ 1 := by cases q.c <;> decide
    have e : lo a=lo (b+h+q.c.toNat) := by rw [lo_iff];unfold a;rw [digit,digit];omega
    have hi : b/2+h/2+q'.c.toNat=(b+h+q.c.toNat)/2 := by
      change b/2+h/2+(small a).toNat=_
      unfold a
      rw [digit,digit,carry_bit _ (by omega)];omega
    have step : fresh q (col (lo b) (lo d) (lo h) (lo r) (decide (f=0))) =
        (q',col (lo b) false (lo (b+h+q.c.toNat)) false (decide (f+q.pending.toNat=0))) := by
      change (q',col (lo b) false (lo a) false (decide (f=0) && !q.pending)) = _
      rw [e,(marker f q.pending).1]
    have core := ih (b/2) (d/2) (h/2) (r/2) (f-1) q'
    dsimp only at core
    have mf : f-1+q'.pending.toNat = f+q.pending.toNat-1 := (marker f q.pending).2
    rw [hi,mf] at core
    simp only [rows,walk,step,core.1,core.2.1,core.2.2]
    have out : q'.last = (q.last && !(decide (f+q.pending.toNat=0))) := by
      rw [← (marker f q.pending).1];rfl
    rw [out]
    have size : q'.seen.val=min (q.seen.val+1) 9 := rfl
    simp [size,lo,and_assoc]
    cases q.pending <;> simp <;> omega

theorem fresh_trip (s b d h r f : ℕ) :
    let w := both (act fresh) reset (rows s b d h r f)
    w.2=rows s b 0 (b+h) 0 (f+1) ∧
    (w.1.last=true ↔ s ≤ f+1) ∧ (w.1.seen.val=9 ↔ 9 ≤ s) := by
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false]
  have a := resetting s b d h r f reset
  unfold reset at *
  simp at a
  exact ⟨a.1,a.2.1,by rw [a.2.2];omega⟩

end BitRace.Replay.Composite.FactorGate
