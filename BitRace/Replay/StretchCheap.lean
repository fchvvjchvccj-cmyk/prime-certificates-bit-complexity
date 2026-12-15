import BitRace.Replay.StretchFastLane

/-! Merge the old zero test and the partial split in one invocation.
Run the longer key only on the precise residual class which can use it. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Fast
open Wheel Replay Fork

variable {K J n : ℕ}

def need (r : ZMod 11) (pair : Bool × Bool) :=
  !pair.2 && (exclude r && !pair.1)

def grade (r : ZMod 11) (pair : Bool × Bool) (wide : Bool) :=
  Fork.reject r pair.1 wide || pair.2

def observed (K J n : ℕ) [NeZero n] :=
  Probe.hit K J ((Seek.seed K J n true : ℕ) : ZMod n) small

def widebit (K J n : ℕ) [NeZero n] :=
  Atlas.hit K J ((Seek.seed K J n true : ℕ) : ZMod n) large

def fails (K J n : ℕ) [NeZero n] :=
  Tunnel.signal K J n || Blade.signal K J n

theorem grade_eq [NeZero n] (K J : ℕ) :
    grade (n : ZMod 11) (observed K J n) (widebit K J n)=fails K J n := rfl

theorem stopping (r : ZMod 11) (pair : Bool × Bool) (v : Bool) :
    grade r pair v = if need r pair then v else pair.2 := by
  rcases pair with ⟨x,y⟩
  unfold grade need Fork.reject
  cases exclude r <;> cases x <;> cases y <;> cases v <;> rfl

theorem early [NeZero n] (ho : Odd n) (big : 209<n) (hj : 0<J) (h : n%2^K≠1) :
    fails K J n=smallDiv (n : ZMod (codeWidth K)) := by
  rw [fails,no_wide ho big hj h,small_dvd ho big hj h,low_div,Bool.false_or]

theorem sound [NeZero n] (ho : Odd n) (hit : fails K J n=true) : ¬n.Prime := by
  rw [fails,Bool.or_eq_true] at hit
  rcases hit with h|h
  · exact Tunnel.negative ho h
  · exact Blade.negative ho h

def afterSmall (K J : ℕ) (r : ZMod 11) (p : Bool × Bool) :=
  if need r p then Seek.cost K J large else 0

def work (K J n : ℕ) [NeZero n] :=
  Probe.cost K J small+afterSmall K J (n : ZMod 11) (observed K J n)

def bill (K J n : ℕ) [NeZero n] :=
  Mont.cycle K J+if n%2^K=1 then work K J n else 0

theorem one_pass [NeZero n] (h : n%2^K≠1) : bill K J n=Mont.cycle K J := by
  rw [bill,ite_eq_right h,add_zero]

theorem saved [NeZero n] (K J : ℕ) : bill K J n+Seek.cost K J small≤debit K J := by
  have h : afterSmall K J (n : ZMod 11) (observed K J n) ≤ Seek.cost K J large := by
    unfold afterSmall
    split <;> omega
  unfold bill work Probe.cost debit Fork.bill
  split <;> omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Fast
