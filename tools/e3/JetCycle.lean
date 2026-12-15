import tools.e3.JetCore

/-! 用剩余更新数归纳。奇数尾步用单更新指令，已经到达终点时不读取预演结果。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (Dual width left right mode gap rows row_length stack_length dual rule xval yval saved
  reset fresh Reset col count_eq countTime prepared Load loader pair hit low)
open FactorGate (bitTest rem rem_step rem_bound)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def mem (s b d h f : ℕ) := stack (state s b d h f) []
theorem state_len (s b d h f : ℕ) : (state s b d h f).length = s := DuoGate.row_length ..

theorem tail_step (go : Bool → S) (w : Route) (hb : b < 2^s) (hd : b=d+1)
    (bh : b ≤ h) (hh : 2*right h < 2^s) (f : ℕ) :
    Step (core go L) (enter (atStep w b h d)) [] (mem s b d h f) (saved w.last d)
      (enter (atStep w b h b)) [] (mem s b b h f) (saved w.last b) (cost 6 s+w.last.toNat) := by
  have a := frame hb (show d < b by omega) bh hh f
  intro tree run
  rw [atStep,ite_eq_right (by omega : ¬ b=d),ite_eq_left hd,timed_add]
  rw [show cost 6 s=cost 6 (state s b d h f).length by rw [state_len]]
  apply both_runs (end_connected go w) (q:=beginAt (mode b) (bitsAt b h d))
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false,a.1,endLink,a.2.2.1]
  rw [atStep,ite_eq_left rfl,hd] at run
  rw [hd]
  cases eq : w.last
  · rw [eq] at run;exact run
  · rw [eq,saved,ite_eq_left rfl,List.replicate_succ] at run
    exact .putB rfl run

theorem pair_step (go : Bool → S) (w : Route) (hb : b < 2^s) (hd : d+1 < b)
    (bh : b ≤ h) (hh : 2*right h < 2^s) (f : ℕ) :
    Step (core go L) (enter (atStep w b h d)) [] (mem s b d h f) (saved w.last d)
      (enter (atStep w b h (d+2))) [] (mem s b (d+2) h f) (saved w.last (d+2))
      (cost 6 s+2*w.last.toNat) := by
  let q := pipe (mode b) (bitsAt b h d) (bitsAt b h (d+1))
  let out := both (act compose) q (state s b d h f)
  have a := parallel hb hd bh hh f
  dsimp only at a
  have e : jump w out.1 = atStep w b h (d+2) := by
    unfold out q
    rw [jump,a.2.1,a.2.2.1,atStep]
    by_cases endNow : b=d+2
    · simp only [endNow,decide_true,ite_true]
    have next := a.2.2.2.2.2 (by omega)
    rw [next.1,next.2,a.2.2.2.1,a.2.2.2.2.1]
    simp only [decide_eq_true_eq]
  intro tree run
  rw [atStep,ite_eq_right (by omega : ¬ b=d),ite_eq_right hd.ne',timed_add]
  rw [show cost 6 s=cost 6 (state s b d h f).length by rw [state_len]]
  apply both_runs (spin_connected go w) (q:=q)
  unfold out q at e
  unfold q
  rw [a.1,link,e]
  cases eq : w.last
  · rw [eq] at run;exact run
  · rw [eq,saved,ite_eq_left rfl,List.replicate_succ,List.replicate_succ] at run
    exact .putB rfl (.putB rfl run)

def ticks (s d : ℕ) (last : Bool) := ((d+1)/2)*cost 6 s+d*last.toNat

theorem cycle_steps (go : Bool → S) (w : Route) (hb : b < 2^s)
    (bh : b ≤ h) (hh : 2*right h < 2^s) (k d : ℕ) (hd : d+k=b) (f : ℕ) :
    Step (core go L) (enter (atStep w b h d)) [] (mem s b d h f) (saved w.last d)
      (enter (atStep w b h b)) [] (mem s b b h f) (saved w.last b) (ticks s k w.last) := by
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show d=b by omega,show ticks s 0 w.last=0 by simp [ticks]]
      intro t a;exact a
    | 1 =>
      rw [show ticks s 1 w.last=cost 6 s+w.last.toNat by simp [ticks]]
      exact tail_step go w hb hd.symm bh hh f
    | k+2 =>
      rw [show ticks s (k+2) w.last = cost 6 s+2*w.last.toNat+ticks s k w.last by
        unfold ticks;rw [show (k+2+1)/2=(k+1)/2+1 by omega];ring]
      exact (pair_step go w hb (by omega) bh hh f).trans (ih k (by omega) (d+2) (by omega))

end BitRace.Replay.Composite.JetGate
