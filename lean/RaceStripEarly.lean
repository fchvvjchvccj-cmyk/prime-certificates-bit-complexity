import RaceStripDecision

/-! 可先试余类筛再付模幂费用。命中时由真因子直接拒绝，
    未命中时必须补齐两侧证据。 -/
namespace BitRace.PlusTrace.EuclidStrip
open Prefix BitRace.PlusTrace.Cross

def finish (n s u : ℕ) : Bool :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let z := fastRoot n
    if z=1 then Free.basic n s u
    else if z^2+z+1=0 then
      if s=0 then true
      else decide (tail (pair (seed (pick n).1 : ZMod n) u).1 s = 0)
    else false
  else false

def early (n s u j : ℕ) :=
  if 2≤j ∧ useStrip n s u (3^j)=true then
    if EuclidStrip.sieve (2^(s+2)*3^j) n then false else finish n s u
  else EuclidStrip.applyRoot n s u j

theorem early_eq {n s u j : ℕ} (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hj : 0 < j) (hd : 3^j ∣ n-1) :
    early n s u j = EuclidStrip.applyRoot n s u j := by
  unfold early
  split
  next h =>
    split
    next hx =>
      symm
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := (EuclidStrip.applyRoot_iff hn h4 hu hj hd).mp ht
      exact Bool.false_ne_true ((EuclidStrip.clear hp).symm.trans hx)
    next hx =>
      have hpos : 0<n := by omega
      simp [finish,EuclidStrip.applyRoot,show j≠1 by omega,EuclidStrip.choose,h.2,via,hx,hpos]
  · rfl

def decideAll (n : ℕ) :=
  let j := Lift.depth n.size (n-1)
  if n%4=3 ∧ 0<j then
    let m := (n+1)/4
    let s := Route.ones (m-1).bits
    early n s (m/2^s) j
  else Lift.route n (Lift.depth n.size ((n+1)/4))

theorem decision (n : ℕ) : decideAll n = dynamic n := by
  simp only [decideAll,dynamic,EuclidStrip.test,EuclidStrip.dispatch]
  split
  next h =>
    let m := (n+1)/4
    let s := Route.ones (m-1).bits
    obtain ⟨u,ho,he⟩ := Route.factor (m-1)
    rw [Nat.sub_add_cancel (by unfold m;omega : 1 ≤ m)] at he
    change m=2^s*u at he
    have hd : m/2^s=u := by rw [he,Nat.mul_div_cancel_left _ (by positivity)]
    have ht : 2^(s+2)*u=4*m := by rw [he,pow_add];ring
    apply early_eq _ h.1 _ h.2 (Lift.depth_dvd _ _)
    · change n+1=2^(s+2)*(m/2^s)
      rw [hd,ht];unfold m;omega
    · change Odd (m/2^s)
      rwa [hd]
  · rfl

theorem correct (n : ℕ) : decideAll n=true ↔ n.Prime := by rw [decision,dynamic_iff]

theorem skip {n s u j A B : ℕ} (hj : 2≤j) (sel : useStrip n s u (3^j)=true)
    (hn : n=A*B) (ha : 1<A) (hb : 1<B) (hd : 2^(s+2)*3^j ∣ A-1) :
    early n s u j=false := by
  have hw := sel
  simp only [useStrip,decide_eq_true_eq] at hw
  simp [early,hj,sel,caughtDivisor hn hw.1 hd ha hb (by positivity)]

end BitRace.PlusTrace.EuclidStrip
