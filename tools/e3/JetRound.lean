import tools.e3.JetCycle

/-! 大位长在奇数轮推进标记，偶数轮只换模。短输入保留每轮推进。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (Dual left right mode gap rows row_length stack_length dual rule xval yval saved
  reset fresh Reset col count_eq countTime prepared Load loader pair hit low)
open FactorGate (bitTest rem rem_step rem_bound)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def width (b : ℕ) := 2*b.size+3
def on (b : ℕ) := decide (11 ≤ width b)
def rounds (b : ℕ) := if on b then 2*b.size+5 else b.size+3
def progress (b k : ℕ) := b.size + (if on b then (k+1)/2 else k)
def advance (b k : ℕ) := !on b || decide (k%2=0)
def last (b k : ℕ) := decide (rounds b ≤ k)
def dest (b k : ℕ) : Place :=
  if hit b k then .clear true else if last b k then .clear false else .init (advance b k)
def tick (b k : ℕ) := cost 6 (width b)+ticks (width b) b (last b k)
def work (b k : ℕ) := mem (width b) b b (k*b) (progress b k)
def path (b k : ℕ) : Route := ⟨last b k,on b,advance b k⟩

theorem shift (b k : ℕ) : progress b k+(advance b k).toNat=progress b (k+1) ∧
    (!on b || !advance b k)=advance b (k+1) ∧
    (width b ≤ progress b (k+1) ↔ rounds b ≤ k+1) := by
  unfold progress advance rounds width
  cases on b <;> by_cases e : k%2=0 <;> simp [e] <;> omega

theorem fits (pos : 1 < b) (le : k ≤ rounds b) : 2*right (k*b) < 2^width b := by
  unfold rounds at le
  split at le
  · rename_i big
    have low := Nat.lt_size.mp (show 3 < b.size by simp [on,width] at big;omega)
    have aux (s : ℕ) (hs : 4 ≤ s) : 2*s+5 ≤ 2^s := by
      induction s,hs using Nat.le_induction with
      | base => decide
      | succ s h ih => rw [pow_succ];omega
    have e : b < 2^b.size := Nat.size_le.mp le_rfl
    rw [width,pow_add,two_mul b.size,pow_add,right]
    have := Nat.mul_le_mul_right b (le.trans (aux _ (Nat.lt_size.mpr low)))
    have lt := Nat.mul_lt_mul_of_pos_left e (show 0 < 2^b.size by positivity)
    omega
  · exact DuoGate.fits pos le

theorem single (go : Bool → S) (pos : 1 < b) (le : k < rounds b) (d r t : ℕ) :
    Step (core go L) (enter (.init (advance b k))) []
      (stack (rows (width b) b d (k*b) r t (progress b k)) []) []
      (enter (dest b (k+1))) [] (work b (k+1)) (saved (last b (k+1)) b) (tick b (k+1)) := by
  let a := path b (k+1)
  have plus : b+k*b=(k+1)*b := by ring
  have h := cycle_steps (h:=(k+1)*b) (L:=L) go a (DuoGate.length_room b)
    (by rw [Nat.succ_mul];omega) (fits pos (show k+1 ≤ rounds b by omega)) b 0 (by omega) (progress b (k+1))
  have m (n : ℕ) : rem n 0=0 := by simp [rem,ones]
  have st : atStep a b ((k+1)*b) 0 = .scan a (mode b) (false,false) (false,false) := by
    have l := Nat.mul_le_mul_right b (low b).2
    have first (n : ℕ) (hn : 1 < n) : rem n 1=1 := by
      rw [rem,show ones 1=1 by decide,Nat.mod_eq_of_lt (by omega)]
    have l1 : 1 < left b ((k+1)*b) := by unfold left;rw [Nat.succ_mul];omega
    have l2 : 1 < right ((k+1)*b) := by unfold right;rw [Nat.succ_mul];omega
    simp [atStep,bitsAt,bitTest,xval,yval,m,first _ l1,first _ l2,
      show b ≠ 0 by omega,show b ≠ 1 by omega]
    omega
  have en : atStep a b ((k+1)*b) b = dest b (k+1) := by
    have eq : (on b && done b ((k+1)*b) b) = hit b (k+1) := by
      rw [Bool.eq_iff_iff,on,done,hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      exact and_congr Iff.rfl (or_congr Nat.dvd_iff_mod_eq_zero.symm Nat.dvd_iff_mod_eq_zero.symm)
    simp only [atStep,ite_true,stop,eq,dest,a,path]
  rw [st,en] at h
  unfold tick
  refine Step.trans ?_ h
  intro tree run
  have trip := refreshed (width b) b d (k*b) r t (progress b k) (advance b k) (by unfold width;omega)
  dsimp only at trip
  rw [plus,(shift b k).1] at trip
  let q := (both (act fresh) (seed (advance b k)) (rows (width b) b d (k*b) r t (progress b k))).1
  have el : q.last = last b (k+1) := by
    rw [Bool.eq_iff_iff,last,decide_eq_true_eq,show q.last=true ↔ _ from trip.2.1]
    exact (shift b k).2.2
  have eo : decide (q.seen.val=11) = on b := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,show q.seen.val=11 ↔ _ from trip.2.2.1]
    simp [on]
  unfold q at el eo
  rw [show cost 6 (width b) = cost 6 (rows (width b) b d (k*b) r t (progress b k)).length by rw [row_length]]
  apply both_runs (fresh_connected go (advance b k)) (q:=seed (advance b k))
  rw [trip.1,start,el,eo,trip.2.2.2,(shift b k).2.1]
  simp only [mem,state,xval,yval,m] at run
  rw [show saved a.last 0=[] by simp [saved]] at run
  exact run

end BitRace.Replay.Composite.JetGate
