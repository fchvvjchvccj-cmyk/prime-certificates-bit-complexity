import tools.e3.StrideWalk

/-! 第一段作参照。余数不等时立即放行，只有尚有高位时需要重扫。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}

theorem fields (gs : List ℕ) (r : Digit) (ok more : Bool) :
    let q := collect ⟨some r,ok,more⟩ gs
    q.ref = some r ∧
    (q.ok = true ↔ ok = true ∧ ∀ a ∈ gs, a%Rad = r.val) ∧
    (q.more = true ↔ more = true ∨ ∃ a ∈ gs, Rad ≤ a) := by
  induction gs generalizing ok more with
  | nil => simp [collect]
  | cons a gs ih =>
    let q := record ⟨some r,ok,more⟩ (tag a)
    have h := ih q.ok q.more
    change (collect ⟨some r,q.ok,q.more⟩ gs).ref = _ ∧ _
    simp only [collect,List.foldl_cons,q,record,Option.getD_some,tag] at h ⊢
    rw [h.2.1,h.2.2]
    simp [h.1,and_assoc,or_assoc]
    exact fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem header (g : ℕ) (gs : List ℕ) :
    let q := collect fresh (g::gs)
    q.ref = some (tag g).1 ∧
    (q.ok = true ↔ ∀ a ∈ gs, a%Rad = g%Rad) ∧
    (q.more = true ↔ ∃ a ∈ g::gs, Rad ≤ a) := by
  have e : collect fresh (g::gs) = collect ⟨some (tag g).1,true,(tag g).2⟩ gs := by
    simp [collect,fresh,record]
  simp only [e]
  have p := fields gs (tag g).1 true (tag g).2
  rw [p.1,p.2.1,p.2.2]
  simp [tag]

def greater (a b : ℕ) (tie : Bool) : Bool := decide (a < b) || (decide (a=b) && tie)

def vote (tie : Bool) (s : Cursor) : Bool × Option Bool :=
  let a := (s.1.ref.getD 0).val
  let y := greater a s.2.2.1.val tie
  (y,if !s.1.ok then some false else if s.1.more then none
      else some (decide (0 < a) && (s.2.2.2 || y)))

def choice (tie : Bool) (gs : List ℕ) (t : ℕ) :=
  vote tie (collect fresh gs,tag 0,tag t)

def valid (tie : Bool) (gs : List ℕ) (t : ℕ) : Prop :=
  ∃ a, 0 < a ∧ (∀ x ∈ gs, x=a) ∧ greater a t tie = true

theorem compare_digit (g t : ℕ) (flag : Bool) :
    greater (g/Rad) (t/Rad) (greater (g%Rad) (t%Rad) flag) = true ↔
    greater g t flag = true := by
  cases flag <;> simp [greater,Rad] <;> omega

theorem closed (g : ℕ) (gs : List ℕ) (t : ℕ) (flag : Bool) :
    valid flag (g::gs) t ↔
      0 < g ∧ (∀ x ∈ gs, x=g) ∧ greater g t flag = true := by
  simp [valid,and_assoc]

theorem verdict (fg : Bool) (g : ℕ) (gs : List ℕ) (t : ℕ) :
    let s := choice fg (g::gs) t
    match s.2 with
    | some y => (y = true ↔ valid fg (g::gs) t)
    | none => (∃ a ∈ g::gs, Rad ≤ a) ∧
        (valid s.1 ((g::gs).map (·/Rad)) (t/Rad) ↔ valid fg (g::gs) t) := by
  have hd := header g gs
  simp only [choice,vote,hd.1,Option.getD_some]
  by_cases eq : (collect fresh (g::gs)).ok = true
  · have same := hd.2.1.mp eq
    by_cases more : (collect fresh (g::gs)).more = true
    · simp only [eq,more,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      refine ⟨hd.2.2.mp more,?_⟩
      simp only [List.map_cons,closed,List.forall_mem_map,show (tag g).1.val = g%Rad from rfl,
        show (tag t).1.val = t%Rad from rfl,compare_digit]
      obtain ⟨a,mem,ha⟩ := hd.2.2.mp more
      constructor
      · rintro ⟨pos,all,v⟩
        refine ⟨by unfold Rad at *;omega,fun k hk => ?_,v⟩
        have := all k hk
        have := same k hk
        unfold Rad at *
        omega
      · rintro ⟨_,all,v⟩
        have e : a=g := by rcases List.mem_cons.mp mem with h|h;exact h;exact all a h
        exact ⟨by unfold Rad at *;omega,fun k hk => by rw [all k hk],v⟩
    · have small : ∀ a ∈ g::gs, a < Rad := by
        simpa using mt hd.2.2.mpr more
      have lo := small g (by simp)
      have all (k : ℕ) (hk : k ∈ gs) : k=g := by
        have := same k hk
        rwa [Nat.mod_eq_of_lt (small k (by simp [hk])),Nat.mod_eq_of_lt lo] at this
      simp only [eq,more,Bool.not_true,Bool.false_eq_true,ite_false,tag,Nat.mod_eq_of_lt lo,closed]
      rw [and_iff_right all]
      unfold Rad at lo
      cases fg <;> simp [greater,Rad] <;> omega
  · simp only [eq,Bool.not_false,ite_true,Bool.false_eq_true,closed]
    refine ⟨False.elim, fun h => ?_⟩
    exact eq (hd.2.1.mpr fun k hk => by rw [h.2.1 k hk])

end BitRace.Replay.Composite.Stride
