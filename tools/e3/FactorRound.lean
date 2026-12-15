import tools.e3.FactorEngine

/-! 在同一工作区连续执行一个模数的全部扫描，连同换模指令计时。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def tape (s b d h r f : ℕ) := stack (rows s b d h r f) []

theorem cycle_steps (go : Bool → S) (last on : Bool) (hb : b < 2^s)
    (hh : 2*h < 2^s) (d : ℕ) (hd : d ≤ b) (f : ℕ) :
    Step (core go L) (enter (atStep last on b h 0)) [] (tape s b 0 h (rem h 0) f) []
      (enter (atStep last on b h d)) [] (tape s b d h (rem h d) f) (saved last d)
      (d*(cost 5 s+last.toNat)) := by
  induction d with
  | zero =>
    rw [zero_mul]
    intro t a
    simp [saved] at a;exact a
  | succ d ih =>
    rw [Nat.succ_mul]
    refine Step.trans (ih (by omega)) ?_
    intro t a
    exact iterate_one go last on hb hd hh a

def last (b k : ℕ) := decide (b.size+1 ≤ k)
def hit (b k : ℕ) := decide (9 ≤ width b ∧ 2*(k*b)+1 ∣ ones b)
def dest (b k : ℕ) : Place :=
  if hit b k then .clear true else if last b k then .clear false else .init
def tick (b k : ℕ) := cost 5 (width b)+b*(cost 5 (width b)+(last b k).toNat)

def work (b k : ℕ) := tape (width b) b b (k*b) (rem (k*b) b) (b.size+k)

theorem single (go : Bool → S) (pos : 0 < b) (le : k ≤ b.size) (d r : ℕ) :
    Step (core go L) (enter .init) []
      (tape (width b) b d (k*b) r (b.size+k)) []
      (enter (dest b (k+1))) [] (work b (k+1)) (saved (last b (k+1)) b) (tick b (k+1)) := by
  let on := decide (9 ≤ width b)
  let a := last b (k+1)
  have plus : b+k*b=(k+1)*b := by ring
  have h := cycle_steps (L:=L) go a on (length_room b)
    (room (show k+1 ≤ b.size+1 by omega)) b le_rfl (b.size+(k+1))
  have m : rem ((k+1)*b) 0=0 := by simp [rem,ones]
  have st : atStep a on b ((k+1)*b) 0 = .scan a on false := by
    simp [atStep,bitTest,m,pos.ne']
  have en : atStep a on b ((k+1)*b) b = dest b (k+1) := by
    have eq : (on && decide (rem ((k+1)*b) b=0)) = hit b (k+1) := by
      rw [Bool.eq_iff_iff]
      rw [hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      exact and_congr Iff.rfl Nat.dvd_iff_mod_eq_zero.symm
    simp only [atStep,ite_true,stop,eq,dest,a]
  rw [st,en,m] at h
  unfold tick
  refine Step.trans ?_ h
  intro t run
  have trip := fresh_trip (width b) b d (k*b) r (b.size+k)
  dsimp only at trip
  rw [plus] at trip
  let q := (both (act fresh) reset (rows (width b) b d (k*b) r (b.size+k))).1
  have el : q.last = a := by
    unfold a
    rw [Bool.eq_iff_iff,last,decide_eq_true_eq,show q.last=true ↔ _ from trip.2.1]
    unfold width;omega
  have eo : decide (q.seen.val=9) = on := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,show q.seen.val=9 ↔ _ from trip.2.2]
    simp [on]
  unfold q at el eo
  rw [show cost 5 (width b) = cost 5 (rows (width b) b d (k*b) r (b.size+k)).length by rw [row_length]]
  apply both_runs (fresh_connected go) (q:=reset)
  rw [trip.1,start,el,eo]
  exact run

end BitRace.Replay.Composite.FactorGate
