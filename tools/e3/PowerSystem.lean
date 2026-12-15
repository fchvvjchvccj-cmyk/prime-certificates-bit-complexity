import tools.e3.PowerTable

/-! 读入时选择进制。两项及计数溢出时保留原表和原捷径。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def test (gs : List ℕ) :=
  if 2 ≤ gs.length ∧ gs.length < Rad then wrong (gs.length-1) (primeFlag (gs.length-1)) gs
  else hit (raw gs)

def rejects (n : ℕ) := ∃ gs, raw gs=n ∧ test gs

theorem raw_test (gs : List ℕ) : rejects (raw gs) ↔ test gs := by
  constructor
  · rintro ⟨l,e,h⟩
    rwa [unique_raw e] at h
  · exact fun h => ⟨gs,rfl,h⟩

theorem safe_test (big : 1 < n) (h : rejects n) : ¬ n.Prime := by
  obtain ⟨gs,rfl,h⟩ := h
  unfold test at h
  split at h
  next len =>
    obtain ⟨g,all,bad⟩ := h
    have eq : gs = List.replicate gs.length g := by
      clear big len bad
      induction gs with
      | nil => rfl
      | cons a l ih =>
        rw [List.length_cons,List.replicate_succ,all a (by simp)]
        exact congrArg _ (ih (fun k hk => all k (by simp [hk])))
    intro hp
    rw [eq,rep_eq] at hp
    have good := necessary (by omega : 0 < g+1) (by omega : 1 < gs.length+1) hp
    apply bad
    rwa [primeFlag,decide_eq_true_eq,possibleGap,show gs.length-1+2=gs.length+1 by omega]
  next => exact sound_hit big h

theorem runs (J : Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ rejects n) ∧ j ≤ rounds n.size ∧
      Runs (program J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (ticks n.size j) (outcome J n y)) := by
  obtain ⟨gs,rfl⟩ := parse hn
  by_cases on : 2 ≤ gs.length ∧ gs.length < Rad
  · let i := (tag gs.length).1
    have index : i.val = gs.length := Nat.mod_eq_of_lt on.2
    obtain ⟨y,j,e,le,r⟩ := Power.measured (i.val-1) gs big
    refine ⟨y,j,by rw [raw_test,test,ite_eq_left on];rw [index] at e;exact e,le,?_⟩
    have time (b : ℕ) : ticks b j = 2*b+(if j=0 then 0 else Stride.bill b j) := by
      unfold ticks label
      split <;> simp
    rw [time,timed_add]
    apply carryPlus_odd _ hn big
    rw [Power.route,(meter_eq _ _).1,summary_raw]
    simp only [selectSlot,ite_eq_left ((active_iff _).mpr on)]
    exact new_run _ i (r _ _ _ (tail_runs J hn big y))
  · obtain ⟨y,j,e,le,r⟩ := schedule hn big
    refine ⟨y,j,by rw [raw_test,test,ite_eq_right on];exact e,le,?_⟩
    have next := tail_runs J hn big y
    have go : Power.route (Early.choose J.q) (meter 0 (raw gs)) =
        Sum.inr (jump (Early.choose J.q) (quick (raw gs))) := by
      rw [Power.route,(meter_eq _ _).1,quick,summary_raw]
      simp only [selectSlot,ite_eq_right (mt (active_iff _).mp on)]
    rcases r with ⟨rfl,b⟩|⟨lo,b,run⟩
    · apply carryPlus_odd _ hn big
      rw [go,b]
      exact old_run _ (skip _ _ next)
    · rw [ticks,ite_eq_right (by omega : j ≠ 0),label,timed_add]
      apply carryPlus_odd _ hn big
      rw [go,b]
      exact old_run _ (run _ _ _ _ _ next)

end BitRace.Replay.Composite.ShapeTest.Power
