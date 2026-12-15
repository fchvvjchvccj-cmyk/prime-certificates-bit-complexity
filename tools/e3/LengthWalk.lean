import tools.e3.LengthCells

/-! 进位越过最高列就判大。超出的倍数在下一趟自增中被覆盖，无需补列。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def resolve (q : State) : Sign := if q.carry then .more else q.sign

theorem traverse (s b d r : ℕ) (q : State) (hb : b < 2^s) (hd : d < 2^s)
    (hr : q.inc = true ∨ r < 2^s) :
    let z := walk action q (rows s b d r)
    z.2 = rows s b (divisor q d r) (value q d r) ∧
    resolve z.1 = order (value q d r) b q.sign := by
  induction s generalizing b d r q with
  | zero =>
    have : b = 0 := by omega
    have : d = 0 := by omega
    subst b d
    obtain ⟨f,c,z⟩ := q
    cases f <;> cases c <;> simp [rows,walk,resolve,order,value] at *
    simp [hr]
  | succ s ih =>
    rw [pow_succ] at hb hd hr
    obtain ⟨w,h⟩ := ih (b/2) (d/2) (r/2) (high q b d r) (by omega) (by omega)
      (by change q.inc = true ∨ _; exact hr.imp_right (fun _ => by omega))
    have e : divisor (high q b d r) (d/2) (r/2) = divisor q d r / 2 := by
      simp only [divisor,(split_value q b d r).1]
      change (if q.inc then _ else _) = _
      split <;> rfl
    rw [e,(split_value q b d r).1] at w
    rw [(split_value q b d r).1] at h
    simp only [rows,walk,pulse_eq,w,h]
    simp only [high,(split_value q b d r).2,higher,true_and]

theorem trip_eq (s b d r : ℕ) (f : Bool) (hb : b < 2^s) (hd : d < 2^s)
    (hr : f = true ∨ r < 2^s) :
    let z := both (act action) (start f) (rows s b d r)
    z.2 = rows s b (if f then d+1 else d) (if f then d+1 else d+r) ∧
    resolve z.1 = order (if f then d+1 else d+r) b .same := by
  simp only [both,walk_back,Sweep.flip_flip]
  have h := traverse s b d r (start f) hb hd hr
  cases f <;> simpa [divisor,value,start,act] using h

end BitRace.Replay.Composite.LengthGate
