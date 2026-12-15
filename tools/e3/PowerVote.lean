import tools.e3.PowerWalk

/-! 只有所有间距一致才可拒绝。标志位累计项数素性和已处理低位的幂条件。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem fields (gs : List ℕ) (r : Res d) (ok more : Bool) :
    let q := scan ⟨some r,ok,more⟩ gs
    q.ref = some r ∧
    (q.ok = true ↔ ok = true ∧ ∀ a ∈ gs, a%radix d = r.val) ∧
    (q.more = true ↔ more = true ∨ ∃ a ∈ gs, radix d ≤ a) := by
  induction gs generalizing ok more with
  | nil => simp [scan]
  | cons a gs ih =>
    let q := note ⟨some r,ok,more⟩ (mark d a)
    have h := ih q.ok q.more
    change (scan ⟨some r,q.ok,q.more⟩ gs).ref = _ ∧ _
    simp only [scan,List.foldl_cons,q,note,Option.getD_some,mark] at h ⊢
    rw [h.2.1,h.2.2]
    simp [h.1,and_assoc,or_assoc]
    exact fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem headline (d g : ℕ) (gs : List ℕ) :
    let q := scan (empty d) (g::gs)
    q.ref = some (mark d g).1 ∧
    (q.ok = true ↔ ∀ a ∈ gs, a%radix d = g%radix d) ∧
    (q.more = true ↔ ∃ a ∈ g::gs, radix d ≤ a) := by
  have e : scan (empty d) (g::gs) = scan ⟨some (mark d g).1,true,(mark d g).2⟩ gs := by
    simp [scan,empty,note]
  simp only [e]
  have p := Power.fields gs (mark d g).1 true (mark d g).2
  rw [p.1,p.2.1,p.2.2]
  simp [mark]


def judge (f : Bool) (q : Memo d) : Bool × Option Bool :=
  let a := (q.ref.getD (mark d 0).1).val
  (f && decide (a+1=radix d),
    if q.ok then if q.more then none else some (!(f && finalTest d a))
    else some false)

def wrong (d : ℕ) (f : Bool) (gs : List ℕ) :=
  ∃ g, (∀ a ∈ gs, a=g) ∧ ¬(f=true ∧ possibleGap d g)

theorem head_iff (d g : ℕ) (f : Bool) (gs : List ℕ) :
    wrong d f (g::gs) ↔ (∀ a ∈ gs, a=g) ∧ ¬(f=true ∧ possibleGap d g) := by
  simp [wrong]

theorem decision (d g : ℕ) (f : Bool) (gs : List ℕ) :
    let z := judge f (scan (empty d) (g::gs))
    match z.2 with
    | some y => (y = true ↔ wrong d f (g::gs))
    | none => (∃ a ∈ g::gs, radix d ≤ a) ∧
        (wrong d z.1 ((g::gs).map (·/radix d)) ↔ wrong d f (g::gs)) := by
  have hd := headline d g gs
  simp only [judge,hd.1,Option.getD_some]
  by_cases eq : (scan (empty d) (g::gs)).ok = true
  · have same := hd.2.1.mp eq
    by_cases more : (scan (empty d) (g::gs)).more = true
    · simp only [eq,more,ite_true]
      refine ⟨hd.2.2.mp more,?_⟩
      have all : (∀ a ∈ gs, a/radix d = g/radix d) ↔ ∀ a ∈ gs, a=g := by
        constructor
        · intro h a ha
          have e := Nat.mod_add_div a (radix d)
          rw [same a ha,h a ha,Nat.mod_add_div] at e
          exact e.symm
        · intro h a ha;rw [h a ha]
      simp only [List.map_cons,head_iff,List.forall_mem_map,all]
      by_cases uniform : ∀ a ∈ gs, a=g
      · obtain ⟨a,ha,hi⟩ := hd.2.2.mp more
        have e : a=g := by rcases List.mem_cons.mp ha with s|s;exact s;exact uniform a s
        subst a
        rw [digit_law hi,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
        rfl
      · simp [uniform]
    · have small : ∀ a ∈ g::gs, a < radix d := by simpa using mt hd.2.2.mpr more
      have lo := small g (by simp)
      have all (k : ℕ) (hk : k ∈ gs) : k=g := by
        have := same k hk
        rwa [Nat.mod_eq_of_lt (small k (by simp [hk])),Nat.mod_eq_of_lt lo] at this
      simp only [eq,more,ite_true,Bool.false_eq_true,ite_false,head_iff,and_iff_right all]
      rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true,
        show (mark d g).1.val = g from Nat.mod_eq_of_lt lo,final_iff lo]
  · simp only [eq,ite_false,head_iff,Bool.false_eq_true]
    exact iff_of_false id (fun h => eq (hd.2.1.mpr fun a ha => by rw [h.1 a ha]))

end BitRace.Replay.Composite.ShapeTest.Power
