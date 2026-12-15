import tools.e3.DuoEngine

/-! 每轮只执行一次换模和 b 次双轨更新，保留两个余数的实际出口。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def tape (s b d h r t f : ℕ) := stack (rows s b d h r t f) []

theorem cycle_steps (go : Bool → S) (last on : Bool) (hb : b < 2^s)
    (bh : b ≤ h) (hh : 2*right h < 2^s) (d : ℕ) (hd : d ≤ b) (f : ℕ) :
    Step (core go L) (enter (atStep last on b h 0)) [] (tape s b 0 h (xval b h 0) (yval h 0) f) []
      (enter (atStep last on b h d)) [] (tape s b d h (xval b h d) (yval h d) f) (saved last d)
      (d*(cost 6 s+last.toNat)) := by
  induction d with
  | zero =>
    rw [zero_mul]
    intro t a
    simp [saved] at a;exact a
  | succ d ih =>
    rw [Nat.succ_mul]
    refine Step.trans (ih (by omega)) ?_
    intro t a
    exact iterate_one go last on hb hd bh hh a

def last (b k : ℕ) := decide (b.size+3 ≤ k)
def hit (b k : ℕ) := decide (11 ≤ width b ∧ (2*left b (k*b)+1 ∣ ones b ∨ 2*right (k*b)+1 ∣ ones b))
def dest (b k : ℕ) : Place :=
  if hit b k then .clear true else if last b k then .clear false else .init
def tick (b k : ℕ) := cost 6 (width b)+b*(cost 6 (width b)+(last b k).toNat)

def work (b k : ℕ) := tape (width b) b b (k*b) (xval b (k*b) b) (yval (k*b) b) (b.size+k)

theorem single (go : Bool → S) (pos : 1 < b) (le : k ≤ b.size+2) (d r t : ℕ) :
    Step (core go L) (enter .init) []
      (tape (width b) b d (k*b) r t (b.size+k)) []
      (enter (dest b (k+1))) [] (work b (k+1)) (saved (last b (k+1)) b) (tick b (k+1)) := by
  let on := decide (11 ≤ width b)
  let a := last b (k+1)
  have plus : b+k*b=(k+1)*b := by ring
  have h := cycle_steps (L:=L) go a on (length_room b)
    (by rw [Nat.succ_mul];omega) (fits pos (show k+1 ≤ b.size+3 by omega)) b le_rfl (b.size+(k+1))
  have m (n : ℕ) : rem n 0=0 := by simp [rem,ones]
  have st : atStep a on b ((k+1)*b) 0 = .scan a on (mode b) false false := by
    have l := Nat.mul_le_mul_right b (low b).2
    simp [atStep,bitTest,xval,yval,m,left,right,Nat.succ_mul,show b ≠ 0 by omega]
    omega
  have en : atStep a on b ((k+1)*b) b = dest b (k+1) := by
    have eq : (on && decide (xval b ((k+1)*b) b=0 ∨ yval ((k+1)*b) b=0)) = hit b (k+1) := by
      rw [Bool.eq_iff_iff]
      rw [hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      exact and_congr Iff.rfl (or_congr Nat.dvd_iff_mod_eq_zero.symm Nat.dvd_iff_mod_eq_zero.symm)
    simp only [atStep,ite_true,stop,eq,dest,a]
  rw [st,en,show xval b ((k+1)*b) 0=0 from m _,show yval ((k+1)*b) 0=0 from m _] at h
  unfold tick
  refine Step.trans ?_ h
  intro tree run
  have trip := fresh_trip (width b) b d (k*b) r t (b.size+k) (by unfold width;omega)
  dsimp only at trip
  rw [plus] at trip
  let q := (both (act fresh) reset (rows (width b) b d (k*b) r t (b.size+k))).1
  have el : q.last = a := by
    unfold a
    rw [Bool.eq_iff_iff,last,decide_eq_true_eq,show q.last=true ↔ _ from trip.2.1]
    unfold width;omega
  have eo : decide (q.seen.val=11) = on := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,show q.seen.val=11 ↔ _ from trip.2.2.1]
    simp [on]
  unfold q at el eo
  rw [show cost 6 (width b) = cost 6 (rows (width b) b d (k*b) r t (b.size+k)).length by rw [row_length]]
  apply both_runs (fresh_connected go) (q:=reset)
  rw [trip.1,start,el,eo,trip.2.2.2]
  exact run

end BitRace.Replay.Composite.DuoGate
