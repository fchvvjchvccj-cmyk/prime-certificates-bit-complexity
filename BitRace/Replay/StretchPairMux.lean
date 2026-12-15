import BitRace.Replay.StretchPairRun
import BitRace.Replay.StretchDispatch

/-! Multiplex the two tests using a single low-block comparison. Selection
is permanent for the remainder of the stream. There is still only one batch. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux

variable {K J n x : ℕ}

def pick (z : ℕ) := decide (z = Pair.lo z * Pair.hi z)
def which (K n : ℕ) := pick (n%2^K)
abbrev State := Bool × Control
def initial : State := (false,beginState)

def withFlag {R : Type} (tag : Bool) (p : Control × R) : State × R := ((tag,p.1),p.2)

def useStream (K : ℕ) (tag : Bool) := if tag then Pair.load K else feeder K

def load (K : ℕ) : Feeder State Slot K := fun q z v =>
  let tag := if q.2.1 then pick z.val else q.1
  withFlag tag (useStream K tag q.2 z v)

def ready (q : State) := if q.1 then Pair.ready q.2 else activate q.2

theorem march (K : ℕ) (tag : Bool) (q : Control) (z v : Block K) :
    (useStream K tag q z v).1 = update K q z := by
  cases tag <;> rfl

theorem locked (tag : Bool) (q : Control) (phase : q.1 = false) (J n x : ℕ) :
    build (load K) (tag,q) J n x = withFlag tag (build (useStream K tag) q J n x) := by
  induction J generalizing q n x with
  | zero => rfl
  | succ J ih =>
    have step : load K (tag,q) (low K n) (low K x) =
        withFlag tag (useStream K tag q (low K n) (low K x)) := by
      simp only [load,phase,Bool.false_eq_true,ite_false]
    have hq : (useStream K tag q (low K n) (low K x)).1.1 = false := by rw [march]; rfl
    rw [build,step,build]
    simp only [withFlag,ih _ hq]

theorem resolved (pos : 0 < J) (K n x : ℕ) :
    build (load K) initial J n x =
      withFlag (which K n) (build (useStream K (which K n)) beginState J n x) := by
  cases J with
  | zero => omega
  | succ J =>
    have step : load K initial (low K n) (low K x) =
        withFlag (which K n) (useStream K (which K n) beginState (low K n) (low K x)) := rfl
    have hq : (useStream K (which K n) beginState (low K n) (low K x)).1.1 = false := by
      rw [march];rfl
    rw [build,step,build]
    simp only [withFlag,locked _ _ hq]

inductive Result where
  | reject
  | restricted
  | miss
deriving DecidableEq

def send (q : State) (hit : Bool) :=
  if hit then if q.1 then Result.reject else Result.restricted else Result.miss

def inspect (K J n x : ℕ) (j : Slot) : Result :=
  if which K n then
    if Pair.rejectBit K J n x j then .reject else .miss
  else
    if reported K J n x j then .restricted else .miss

theorem reject_safe (big : 152 < 2^K) {j : Slot} (hit : inspect K J n x j = .reject) :
    ¬ n.Prime := by
  unfold inspect at hit
  split at hit
  · split at hit
    · rename_i boom;exact Pair.sound big boom
    · contradiction
  · split at hit <;> contradiction

theorem restriction_safe (fit : n < (2^K)^J) (odd : Odd n)
    {j : Slot} (hit : inspect K J n x j = .restricted) :
    1 < 19 ∧ n.Coprime 19 ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ i < orderOf (n : ZMod 19), p ≡ n^i [MOD 19] := by
  unfold inspect at hit
  split at hit
  · split at hit <;> contradiction
  · split at hit
    · rename_i boom;exact reported_orbit fit odd boom
    · contradiction

end BitRace.PowerClass.Stretch.Nineteen.Mux
