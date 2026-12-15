import BitRace.Replay.BulkFan

/-! Lift an arbitrary reversible-layout sweep to h parallel
instances. A wide column is charged at its full width. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic
variable {h K : ℕ} {Q : Type} (e : Code h K) (s : Cell K ≃ Column (span K))

def orient {w : ℕ} (d : Bool) (c : Column w) := if d then revCol c else c

theorem twice {w : ℕ} (d : Bool) (c : Column w) :
    orient d (orient d c)=c := by cases d <;> simp [orient,Mont.rev_rev]

def readAt (d : Bool) (j : ZMod h) (c : Column (width h K)) :=
  orient d (view e s j (orient d c))

def writeAt (d : Bool) (t : ZMod h → Column (span K)) :=
  orient d (put e s (fun j => orient d (t j)))

theorem slot (d : Bool) (j : ZMod h) (t : ZMod h → Column (span K)) :
    readAt e s d j (writeAt e s d t)=t j := by
  rw [readAt,writeAt,twice,read_put,twice]

def batch (g : Bool → Rule Q (span K)) (d : Bool) :
    Rule (ZMod h → Q) (width h K) :=
  fun q c =>
    let parts (j : ZMod h) := g d (q j) (readAt e s d j c)
    (fun j => (parts j).1,writeAt e s d (fun j => (parts j).2))

theorem each (g : Bool → Rule Q (span K)) (d : Bool) (j : ZMod h)
    (q : ZMod h → Q) (cs : List (Column (width h K))) :
    let r := walk (batch e s g d) q cs
    let t := walk (g d) (q j) (cs.map (readAt e s d j))
    r.1 j=t.1 ∧ r.2.map (readAt e s d j)=t.2 := by
  induction cs generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨lo,hi⟩ := ih (batch e s g d q c).1
    simp only [walk,List.map_cons]
    rw [lo,hi]
    exact ⟨rfl,congrArg (fun z => z :: _) (slot e s d j _)⟩

theorem swap1 (j : ZMod h) (cs : List (Column (width h K))) :
    (Sweep.flip cs).map (readAt e s true j) = Sweep.flip (cs.map (view e s j)) := by
  simp [Sweep.flip,List.map_reverse,readAt,orient,Function.comp_def,Mont.rev_rev]

theorem swap2 (j : ZMod h) (cs : List (Column (width h K))) :
    (Sweep.flip cs).map (view e s j) = Sweep.flip (cs.map (readAt e s true j)) := by
  simp [Sweep.flip,List.map_reverse,readAt,orient,Function.comp_def,Mont.rev_rev]

theorem projection (g : Bool → Rule Q (span K)) (j : ZMod h)
    (q : ZMod h → Q) (cs : List (Column (width h K))) :
    let r := both (batch e s g) q cs
    let t := both g (q j) (cs.map (view e s j))
    r.1 j=t.1 ∧ r.2.map (view e s j)=t.2 := by
  let first := walk (batch e s g false) q cs
  obtain ⟨p,r⟩ := each e s g false j q cs
  change first.1 j = (walk (g false) (q j) (cs.map (view e s j))).1 at p
  change first.2.map (view e s j) = (walk (g false) (q j) (cs.map (view e s j))).2 at r
  obtain ⟨a,b⟩ := each e s g true j first.1 (Sweep.flip first.2)
  rw [p,swap1,r] at a b
  dsimp only [both]
  rw [swap2]
  exact ⟨a,congrArg Sweep.flip b⟩

end BitRace.PowerClass.Parallel
