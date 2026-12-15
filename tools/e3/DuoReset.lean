import tools.e3.DuoSpin

/-! 换模时读取位长的次低位，决定第一条轨道要检查的同余类。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

structure Reset where
  c : Bool
  pending : Bool
  last : Bool
  seen : Fin 12
  m : Bool
  deriving Fintype

def reset : Reset := ⟨false,true,true,0,false⟩

def newCell (q : Reset) (b h u : Bool) : Reset × Column 6 :=
  let a := b.toNat+h.toNat+q.c.toNat
  let w := u && !q.pending
  (⟨small a,q.pending && !u,q.last && !w,⟨min (q.seen.val+1) 11,by omega⟩,if q.seen.val=1 then b else q.m⟩,
    col b false (lo a) false false w)

def fresh : Rule Reset 6 := fun q w => newCell q w.val[1]! w.val[3]! w.val.head!

theorem marker (f : ℕ) (p : Bool) :
    ((decide (f=0)) && !p) = decide (f+p.toNat=0) ∧
    f-1+(p && !(decide (f=0))).toNat = f+p.toNat-1 := by
  cases p <;> by_cases e : f=0 <;> simp [e];omega

def peek (s b i : ℕ) (m : Bool) :=
  if i=0 ∧ 2 ≤ s then mode b else if i=1 ∧ 1 ≤ s then lo b else m

theorem peek_step (s b i : ℕ) (m : Bool) :
    peek s (b/2) (min (i+1) 11) (if i=1 then lo b else m) = peek (s+1) b i m := by
  unfold peek mode
  split_ifs <;> first | rfl | omega

theorem resetting (s b d h r t f : ℕ) (q : Reset) :
    let w := walk fresh q (rows s b d h r t f)
    w.2=rows s b 0 (b+h+q.c.toNat) 0 0 (f+q.pending.toNat) ∧
    (w.1.last=true ↔ q.last=true ∧ s ≤ f+q.pending.toNat) ∧
    w.1.seen.val=min (q.seen.val+s) 11 ∧ w.1.m = peek s b q.seen.val q.m := by
  induction s generalizing b d h r t f q with
  | zero => simp [walk,rows,peek];omega
  | succ s ih =>
    let u := decide (f=0)
    let a := (lo b).toNat+(lo h).toNat+q.c.toNat
    let q' := (newCell q (lo b) (lo h) u).1
    have c : q.c.toNat ≤ 1 := by cases q.c <;> decide
    have e : lo a=lo (b+h+q.c.toNat) := by rw [lo_iff];unfold a;rw [digit,digit];omega
    have hi : b/2+h/2+q'.c.toNat=(b+h+q.c.toNat)/2 := by
      change b/2+h/2+(small a).toNat=_
      unfold a
      rw [digit,digit,FactorGate.carry_bit _ (by omega)];omega
    have step : fresh q (col (lo b) (lo d) (lo h) (lo r) (lo t) (decide (f=0))) =
        (q',col (lo b) false (lo (b+h+q.c.toNat)) false false (decide (f+q.pending.toNat=0))) := by
      change (q',col (lo b) false (lo a) false false (decide (f=0) && !q.pending)) = _
      rw [e,(marker f q.pending).1]
    have core := ih (b/2) (d/2) (h/2) (r/2) (t/2) (f-1) q'
    dsimp only at core
    have mf : f-1+q'.pending.toNat = f+q.pending.toNat-1 := (marker f q.pending).2
    rw [hi,mf] at core
    simp only [rows,walk,step,core.1,core.2.1,core.2.2.1,core.2.2.2]
    have out : q'.last = (q.last && !(decide (f+q.pending.toNat=0))) := by
      rw [← (marker f q.pending).1];rfl
    rw [out]
    have size : q'.seen.val=min (q.seen.val+1) 11 := rfl
    have m : q'.m=(if q.seen.val=1 then lo b else q.m) := rfl
    rw [size,m,peek_step]
    simp [lo,and_assoc]
    cases q.pending <;> simp <;> omega

theorem fresh_trip (s b d h r t f : ℕ) (len : 2 ≤ s) :
    let w := both (act fresh) reset (rows s b d h r t f)
    w.2=rows s b 0 (b+h) 0 0 (f+1) ∧
    (w.1.last=true ↔ s ≤ f+1) ∧ (w.1.seen.val=11 ↔ 11 ≤ s) ∧ w.1.m=mode b := by
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false]
  have a := resetting s b d h r t f reset
  unfold reset at *
  simp [peek,len] at a
  exact ⟨a.1,a.2.1,by rw [a.2.2.1];omega,a.2.2.2⟩

end BitRace.Replay.Composite.DuoGate
