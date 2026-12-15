import BitRace.Replay.StretchOutput

/-! Preserve the raw word through the wide machine. The tagged frame contains
two copies of its low digit. This code keeps one bounded copy in the control,
not in an arbitrary integer register. It works in particular for 19 and 27. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {Q I : Type} {K : ℕ}

abbrev Memo (Q : Type) (K : ℕ) := Option (Block K) × Q

def remember (F : Feeder Q I K) : Feeder (Memo Q K) I K := fun z n x =>
  let t := F z.2 n x
  ((some (z.1.getD x),t.1),t.2)

theorem remember_some (F : Feeder Q I K) (q : Q) (saved : Block K) (J n x : ℕ) :
    build (remember F) (some saved,q) J n x =
      ((some saved,(build F q J n x).1),(build F q J n x).2) := by
  induction J generalizing q n x with
  | zero => rfl
  | succ J ih =>
    simp only [build,remember,Option.getD_some,ih]

theorem remember_first (F : Feeder Q I K) (q : Q) {J : ℕ} (lo : 0 < J) (n x : ℕ) :
    build (remember F) (none,q) J n x =
      ((some (low K x),(build F q J n x).1),(build F q J n x).2) := by
  cases J with
  | zero => omega
  | succ J =>
    rw [build,build]
    change (let t := build (remember F) (some (low K x),(F q (low K n) (low K x)).1)
              J (n/2^K) (x/2^K)
            (t.1,joinBlock (F q (low K n) (low K x)).2.1 t.2.1,
              joinBlock (F q (low K n) (low K x)).2.2 t.2.2)) = _
    rw [remember_some]

def saved (z : Memo Q K) := z.1.getD (low K 0)

theorem saved_first (F : Feeder Q I K) (q : Q) {J : ℕ} (lo : 0 < J) (n x : ℕ)
    (xh : x < 2^K) :
    (saved (build (remember F) (none,q) J n x).1).val = x := by
  rw [remember_first F q lo]
  exact Nat.mod_eq_of_lt xh

end BitRace.PowerClass.Stretch
