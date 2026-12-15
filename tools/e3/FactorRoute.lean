import tools.e3.FactorBound

/-! 全一输入按位长试除、动态因子筛的顺序执行。其余输入仍走原三项门。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open LengthGate (Intake input read_odd full full_iff regular)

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
  if n = ones n.size then refuses n.size else Ternary.detects n

def schedule (n t : ℕ) :=
  if n = ones n.size then
    ∃ u, invoice n.size u ∧ t=2*n.size+u
  else ∃ j, (0 < j ↔ Ternary.near n) ∧ j ≤ Ternary.rounds n.size ∧ t = Ternary.label n.size j

theorem route (J : Ternary.Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y t, (y = true ↔ rejects n) ∧ schedule n t ∧
      Runs (program J) (.inl .one) n.bits.tail [] [] (timed t (Ternary.outcome J n y)) := by
  by_cases h : n = ones n.size
  · obtain ⟨y,u,ok,le,r⟩ := tested J (Nat.lt_size.mpr (show 2^1 ≤ n by omega))
    rw [← h] at r
    refine ⟨y,2*n.size+u,by rw [rejects,ite_eq_left h];exact ok,
      by rw [schedule,ite_eq_left h];exact ⟨u,le,rfl⟩,?_⟩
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

end BitRace.Replay.Composite.FactorGate
