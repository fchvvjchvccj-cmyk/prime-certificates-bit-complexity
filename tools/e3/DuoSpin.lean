import tools.e3.DuoCells

/-! 同一次物理往返同时模拟两个模数的余数递推。只读取一次共享列。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem simulate (s b d h r t f n p : ℕ) (q : Dual)
    (e : repr (some q.m) q.c b h n) (g : repr none q.u b h p) :
    let cs := rows s b d h r t f
    let w := walk rule q cs
    let a := walk FactorGate.rule q.a (FactorGate.rows s b d n r f)
    let v := walk FactorGate.rule q.v (FactorGate.rows s b d p t f)
    w.1.a=a.1 ∧ w.1.v=v.1 ∧ w.2=merge cs a.2 v.2 := by
  induction s generalizing b d h r t f n p q with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ s ih =>
    let u := decide (f=0)
    let c := col (lo b) (lo d) (lo h) (lo r) (lo t) u
    let i := FactorGate.rule q.a (FactorGate.col (lo b) (lo d) (lo n) (lo r) u)
    let j := FactorGate.rule q.v (FactorGate.col (lo b) (lo d) (lo p) (lo t) u)
    let z : Dual := ⟨q.m,high (some q.m) q.c (lo b) (lo h),high none q.u (lo b) (lo h),i.1,j.1⟩
    have st : rule q c = (z,pick c i.2 j.2) := by
      change turn q (lo b) (lo d) (lo h) (lo r) (lo t) u = _
      rw [turn,(digit_eq _ _ e).1,(digit_eq _ _ g).1];rfl
    have core := ih (b/2) (d/2) (h/2) (r/2) (t/2) (f-1) (n/2) (p/2) z
      (digit_eq _ _ e).2 (digit_eq _ _ g).2
    dsimp only at core
    unfold c u at st
    simp only [rows,FactorGate.rows,walk,st,merge,core.1,core.2.1,core.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem trip (s b d h r t f : ℕ) (hb : b < 2^s) (hd : d < b) (bh : b ≤ h)
    (hh : 2*right h < 2^s) (hr : r ≤ 2*left b h) (ht : t ≤ 2*right h) :
    let w := both (act rule) (dual (mode b) (bitTest (left b h) r) (bitTest (right h) t))
      (rows s b d h r t f)
    w.2=rows s b (d+1) h (FactorGate.double (left b h) r) (FactorGate.double (right h) t) f ∧
    (w.1.a.same=true ↔ b=d+1) ∧
    (w.1.a.zero=true ↔ FactorGate.double (left b h) r=0) ∧
    (w.1.v.zero=true ↔ FactorGate.double (right h) t=0) ∧
    decide (w.1.a.cmp ≠ .less) = bitTest (left b h) (FactorGate.double (left b h) r) ∧
    decide (w.1.v.cmp ≠ .less) = bitTest (right h) (FactorGate.double (right h) t) := by
  have lb := Nat.mul_le_mul_right b (low b).2
  have g : repr (some (mode b)) 3 b h (left b h) := by
    simp [repr,skip,left];omega
  have a := FactorGate.spin_trip s b d (left b h) r f hb hd
    (by unfold right at hh;unfold left;omega) hr
  have v := FactorGate.spin_trip s b d (right h) t f hb hd hh ht
  have w := simulate s b d h r t f (left b h) (right h)
    (dual (mode b) (bitTest (left b h) r) (bitTest (right h) t)) g
    (by simp [repr,dual,skip,right])
  simp only [both,walk_back,Sweep.flip_flip] at a v ⊢
  simp only [act,Bool.false_eq_true,ite_false,dual] at a v w ⊢
  rw [w.1,w.2.1,w.2.2,a.1,v.1,joined]
  exact ⟨rfl,a.2.1,a.2.2.1,v.2.2.1,a.2.2.2,v.2.2.2⟩

end BitRace.Replay.Composite.DuoGate
