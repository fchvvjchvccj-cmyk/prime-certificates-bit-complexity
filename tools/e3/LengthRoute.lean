import tools.e3.LengthRead

/-! 仅在全一串上切换到位长试除，其余输入保留三项筛与原来的精确步数。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Choice (S : Type) := Trial S ⊕ Ternary.Board (Unit ⊕ S)
abbrev Front (S : Type) := Intake ⊕ Choice S

def branch (J : Ternary.Tail S) : Choice S → Cmd (Choice S)
  | .inl p => mapped Sum.inl (test J p)
  | .inr p => mapped Sum.inr (Ternary.wrap (Ternary.choose J.q) (Ternary.forward J.P) p)

def select (q : S) (c : Ternary.Count) (f : Bool) : Choice S :=
  if f then .inl (.inl .count) else .inr (Ternary.whereTo q c)

def program (J : Ternary.Tail S) : Front S → Cmd (Front S) :=
  input (select J.q) (branch J)

def rejects (n : ℕ) :=
  if n = ones n.size then ¬n.size.Prime else Ternary.detects n

def schedule (n t : ℕ) :=
  if n = ones n.size then
    ∃ y i j, valid n.size y i ∧ j ≤ n.size*(n.size.size+2) ∧ t = 2*n.size+price n.size i j
  else ∃ j, (0 < j ↔ Ternary.near n) ∧ j ≤ Ternary.rounds n.size ∧ t = Ternary.label n.size j

theorem regular (J : Ternary.Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ Ternary.detects n) ∧ (0 < j ↔ Ternary.near n) ∧
      j ≤ Ternary.rounds n.size ∧
      Runs (Ternary.wrap (Ternary.choose J.q) (Ternary.forward J.P))
        (Ternary.whereTo J.q (Ternary.tally 0 n.bits.tail)) [] n.bits.reverse []
        (timed (if j=0 then 0 else Ternary.bill n.size j) (Ternary.outcome J n y)) := by
  by_cases h : Ternary.near n
  · obtain ⟨y,j,eq,lo,hi,run⟩ := Ternary.measured hn big
    refine ⟨y,j,eq,iff_of_true lo h,hi,?_⟩
    unfold Ternary.near at h
    rw [Ternary.whereTo,ite_eq_left h,ite_eq_right lo.ne']
    apply run
    cases y with
    | true => exact .halt rfl
    | false => exact Ternary.keep (J.run n hn big)
  · have no := mt Ternary.counted h
    refine ⟨false,0,iff_of_false Bool.false_ne_true no,
      iff_of_false (by omega) h,Nat.zero_le _,?_⟩
    unfold Ternary.near at h
    rw [Ternary.whereTo,ite_eq_right h]
    exact Ternary.bypass _ (J.run n hn big)

theorem route (J : Ternary.Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y t, (y = true ↔ rejects n) ∧ schedule n t ∧
      Runs (program J) (.inl .one) n.bits.tail [] [] (timed t (Ternary.outcome J n y)) := by
  by_cases h : n = ones n.size
  · obtain ⟨y,i,j,ok,le,r⟩ := tested J (Nat.lt_size.mpr (show 2^1 ≤ n by omega))
    rw [← h] at r
    refine ⟨y,2*n.size+price n.size i j,by rw [rejects,ite_eq_left h];exact ok.2.1,
      by rw [schedule,ite_eq_left h];exact ⟨y,i,j,ok,le,rfl⟩,?_⟩
    rw [timed_add]
    apply read_odd _ hn big
    rw [select,ite_eq_left ((full_iff hn).mpr h)]
    exact reroute (L:=test J) (branch J) Sum.inl (fun _ => rfl) r
  · obtain ⟨y,j,eq,sel,hi,r⟩ := regular J hn big
    refine ⟨y,Ternary.label n.size j,by rw [rejects,ite_eq_right h];exact eq,
      by rw [schedule,ite_eq_right h];exact ⟨j,sel,hi,rfl⟩,?_⟩
    rw [Ternary.label,timed_add]
    apply read_odd _ hn big
    rw [select,ite_eq_right (mt (full_iff hn).mp h)]
    exact reroute (L:=Ternary.wrap (Ternary.choose J.q) (Ternary.forward J.P))
      (branch J) Sum.inr (fun _ => rfl) r

end BitRace.Replay.Composite.LengthGate
