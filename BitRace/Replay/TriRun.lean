import BitRace.Replay.TriNumber

/-! Track any bad low digit; reject only after all gaps have been proved equal. Adapted from the joint repository at R0010,
StrideTest and ShapeDigit under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}


def countOK (d : Counter) := (!d.2) && (decide (d.1.val=0) || decide (d.1.val=2))
def flagNext (f : Bool) (d : Digit) := f || decide (d.val ≠ 728)
def finalVote (f : Bool) (d : Digit) := f || !smallPower d

def vote (f : Bool) (s : Cursor) : Bool × Option Bool :=
  let x := s.1.ref.getD 0
  (flagNext f x,
    if countOK s.2.2=true ∧ s.1.ok=true then
      if s.1.more then none else some (finalVote f x)
    else some false)

def choice (f : Bool) (gs : List ℕ) (t : ℕ) := vote f (collect fresh gs,tag 0,tag t)

def valid (f : Bool) (gs : List ℕ) (t : ℕ) : Prop :=
  match gs with
  | [] => False
  | g::xs => (t=0 ∨ t=2) ∧ (∀ k ∈ xs, k=g) ∧ (f=true ∨ ¬ power g)

theorem count_eq (t : ℕ) : countOK (tag t)=true ↔ t=0 ∨ t=2 := by
  have tagFact (v : Counter) : countOK v = true ↔
      v.2 = false ∧ (v.1.val=0 ∨ v.1.val=2) := by
    rw [countOK,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
  rw [tagFact]
  by_cases h : t < Rad
  · have no : ¬ Rad≤t := not_le.mpr h
    simp only [tag,decide_eq_false no,Nat.mod_eq_of_lt h,true_and]
  · have hi := not_lt.mp h
    have first : (tag t).2=true := decide_eq_true hi
    constructor
    · rintro ⟨a,_⟩
      exact (Bool.false_ne_true (a.symm.trans first)).elim
    · intro s
      have bound : 729 ≤ t := hi
      omega

theorem small_tag (lo : g < Rad) : smallPower (tag g).1=true ↔ power g := by
  have e : (tag g).1 = ⟨g,lo⟩ := Fin.ext (Nat.mod_eq_of_lt lo)
  rw [e,short lo]

theorem carries (f : Bool) (big : Rad ≤ g) :
    (flagNext f (tag g).1=true ∨ ¬power (g/Rad)) ↔ f=true ∨ ¬power g := by
  have exact' : flagNext f (tag g).1=true ↔ f=true ∨ g%Rad ≠ 728 := by
    rw [flagNext,Bool.or_eq_true,decide_eq_true_eq]
    rfl
  rw [exact',split big]
  tauto

theorem verdict (fg : Bool) (g : ℕ) (gs : List ℕ) (t : ℕ) :
    let s := choice fg (g::gs) t
    match s.2 with
    | some y => (y = true ↔ valid fg (g::gs) t)
    | none => (∃ a ∈ g::gs, Rad ≤ a) ∧
        (valid s.1 ((g::gs).map (·/Rad)) (t/Rad) ↔ valid fg (g::gs) t) := by
  have hd := header g gs
  simp only [choice,vote,hd.1,Option.getD_some,count_eq]
  by_cases ok : (t=0 ∨ t=2) ∧ (collect fresh (g::gs)).ok=true
  · have same := hd.2.1.mp ok.2
    have low : t/Rad=0 := by have := ok.1;unfold Rad;omega
    rw [ite_eq_left ok]
    by_cases more : (collect fresh (g::gs)).more = true
    · rw [ite_eq_left more]
      have large := hd.2.2.mp more
      refine ⟨large,?_⟩
      simp only [List.map_cons,valid,List.forall_mem_map,low,true_or,true_and,
        and_iff_right ok.1]
      obtain ⟨a,mem,ha⟩ := large
      constructor
      · rintro ⟨all,fail⟩
        have eq (k : ℕ) (hk : k ∈ gs) : k=g := by
          have := all k hk
          have := same k hk
          unfold Rad at *
          omega
        have e : a=g := by rcases List.mem_cons.mp mem with h|h;exact h;exact eq a h
        exact ⟨eq,(carries fg (e ▸ ha)).mp fail⟩
      · rintro ⟨eq,fail⟩
        have e : a=g := by rcases List.mem_cons.mp mem with h|h;exact h;exact eq a h
        exact ⟨fun i hi => by rw [eq i hi],(carries fg (e ▸ ha)).mpr fail⟩
    · rw [ite_eq_right more]
      have small : ∀ a ∈ g::gs, a < Rad := by simpa using mt hd.2.2.mpr more
      have lo := small g (by simp)
      have all (k : ℕ) (hk : k ∈ gs) : k=g := by
        have := same k hk
        rwa [Nat.mod_eq_of_lt (small k (by simp [hk])),Nat.mod_eq_of_lt lo] at this
      change finalVote fg (tag g).1=true ↔ valid fg (g::gs) t
      rw [valid,and_iff_right ok.1,and_iff_right all,finalVote,Bool.or_eq_true,
        Bool.not_eq_true',← Bool.not_eq_true,small_tag lo]
  · rw [ite_eq_right ok]
    simp only [valid,Bool.false_eq_true]
    exact ⟨False.elim,fun ⟨a,b,_⟩ => ok ⟨a,hd.2.1.mpr fun k hk => by rw [b k hk]⟩⟩

end BitRace.Replay.Composite.Ternary


/-! Stop on a mismatch, keep a bad digit until the final comparison. Adapted from the joint repository at R0010,
StridePlan and StrideRuns under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def ballot (f : Bool) (xs : Rows) := choice f (lens xs) (marks xs)

inductive Path : Bool → Rows → Bool → ℕ → Prop
  | stop {f xs y} (h : (ballot f xs).2 = some y) : Path f xs y 1
  | next {f xs y j} (h : (ballot f xs).2 = none)
      (rest : Path (ballot f xs).1 (reduce 0 xs) y j) : Path f xs y (j+1)

theorem path_exists (d : ℕ) (xs : Rows) (flag : Bool) (nz : xs ≠ [])
    (room : ∀ a ∈ lens xs, a < Rad^(d+1)) :
    ∃ y j, Path flag xs y j ∧ 0 < j ∧ j ≤ d+1 ∧
      (y = true ↔ valid flag (lens xs) (marks xs)) := by
  induction d generalizing xs flag with
  | _ =>
    have spec :
        match (ballot flag xs).2 with
        | some y => y = true ↔ valid flag (lens xs) (marks xs)
        | none => (∃ a ∈ lens xs, Rad ≤ a) ∧
            (valid (ballot flag xs).1 (lens (reduce 0 xs)) (marks (reduce 0 xs)) ↔
              valid flag (lens xs) (marks xs)) := by
      rw [(reduce_info xs 0).2.2,reduce_marks]
      cases xs with
      | nil => contradiction
      | cons row ys => exact verdict flag (weigh row.1) (lens ys) (marks (row::ys))
    cases h : (ballot flag xs).2 with
    | some y =>
      rw [h] at spec
      exact ⟨y,1,.stop h,by decide,by omega,spec⟩
    | none =>
      rw [h] at spec
      simp only at spec
      obtain ⟨⟨a,mem,big⟩,iff⟩ := spec
      first
      | have := room a mem
        rw [pow_one] at this
        exact (big.not_gt this).elim
      | rename_i d ih
        have ne : reduce 0 xs ≠ [] := by
          cases xs with
          | nil => contradiction
          | cons row ys => obtain ⟨w,v⟩ := row;simp [reduce]
        have less (k : ℕ) (hk : k ∈ lens (reduce 0 xs)) : k < Rad^(d+1) := by
          rw [(reduce_info xs 0).2.2] at hk
          obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
          rw [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
          exact room g hg
        obtain ⟨y,j,path,pos,le,eq⟩ := ih _ (ballot flag xs).1 ne less
        exact ⟨y,j+1,.next h path,by omega,by omega,eq.trans iff⟩


theorem exact_test (gs : List ℕ) : valid false gs gs.length ↔ detects (raw gs) := by
  constructor
  · intro hit
    cases gs with
    | nil => exact False.elim hit
    | cons l rest =>
      rw [valid] at hit
      obtain ⟨num,all,f⟩ := hit
      have len : rest.length=1 := by simp only [List.length_cons] at num;omega
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
      have eq : a=l := all _ (by simp)
      rw [eq,exact_failed]
      exact f.resolve_left Bool.false_ne_true
  · rintro ⟨k,e,fail⟩
    rw [unique_raw e]
    simp [valid,fail]

abbrev Machine (S : Type) := (Bool × PC Cursor 2) ⊕ S

def link (go : Bool → S) (f : Bool) : PC Cursor 2 → Machine S
  | .done q =>
    let out := vote f q
    match out.2 with
    | none => .inl (out.1,.enter false start)
    | some y => .inr (go y)
  | pc => .inl (f,pc)

def loop (go : Bool → S) (L : S → Cmd S) : Machine S → Cmd (Machine S)
  | .inl (f,pc) => command (act action) (link go f) pc
  | .inr s => lift (L s)

theorem loop_connected (go : Bool → S) (f : Bool) :
    Connected (loop go L) (act action) (link go f) := by
  intro r h
  cases r with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem continue_loop (go : Bool → S) {s : S}
    (r : Runs L s u a v tree) : Runs (loop go L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [loop,h];rfl)
  | read h _ ih => exact .read (by rw [loop,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [loop,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [loop,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [loop,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [loop,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [loop,h];rfl) ih

theorem drive (go : Bool → S) {y : Bool} (p : Path flag xs y j)
    (r : Runs L (go y) u (stack (tape ((reduce 0)^[j] xs)) a) v tree) :
    Runs (loop go L) (.inl (flag,.enter false start)) u (stack (tape xs) a) v
      (timed (j*cost 2 (tape xs).length) tree) := by
  induction p with
  | @stop f xs y h =>
    rw [one_mul]
    apply both_runs (loop_connected go f) (q := start)
    rw [travel,link]
    unfold ballot choice at h
    simp only [h]
    exact continue_loop _ r
  | @next f xs y j h _ ih =>
    rw [add_mul,one_mul,add_comm, timed_add]
    apply both_runs (loop_connected go f) (q := start)
    rw [travel,link]
    unfold ballot choice at h
    simp only [h]
    rw [Function.iterate_succ_apply] at r
    have rest := ih r
    rw [(reduce_info xs 0).1] at rest
    exact rest

end BitRace.Replay.Composite.Ternary


/-! Restore the original input on both the hit and the miss paths. Adapted from the joint repository at R0010,
StridePort and StrideReturn under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

abbrev cells (w : Bits) := w.map (fun b => col b true)

inductive Load where
  | init | head | keep (v : Bool) | mark (v w : Bool) | bit (v w : Bool) | endCol (w : Bool)
  deriving Fintype

def loader (s : S) (P : S → Cmd S) : Load ⊕ S → Cmd (Load ⊕ S)
  | .inl .init => .putA false (.inl .head)
  | .inl .head => .getB (fun v => .inl (.keep (v.getD false)))
  | .inl (.keep b) => .getB (fun v => match v with
      | none => .inr s
      | some x => .inl (.mark b x))
  | .inl (.mark b x) => .putA true (.inl (.bit b x))
  | .inl (.bit b x) => .putA b (.inl (.endCol x))
  | .inl (.endCol x) => .putA true (.inl (.keep x))
  | .inr x => lift (P x)

theorem entering (s : S) {q : S}
    (r : Runs L q u a v tree) : Runs (loader s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [loader,h];rfl)
  | read h _ ih => exact .read (by rw [loader,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [loader,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [loader,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [loader,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [loader,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [loader,h];rfl) ih

theorem load_tail (s : S) (w : Bits) (d : Bool)
    (r : Runs L s u (stack (cells (((d::w).dropLast).reverse ++ v)) a) [] tree) :
    Runs (loader s L) (.inl (.keep d)) u (stack (cells v) a)
      w (timed (4*w.length+1) tree) := by
  induction w generalizing d v with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.dropLast_singleton] at r
    rw [timed_succ]
    exact .getB rfl (entering s r)
  | cons x w ih =>
    have sub := ih (v:=d::v) x
    rw [show (d::x::w).dropLast = d::(x::w).dropLast by rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 4*(w.length+1)+1=4*w.length+1+1+1+1+1 by omega]
    rw [timed_succ,timed_succ,timed_succ,timed_succ]
    exact .getB rfl (.putA rfl (.putA rfl (.putA rfl (sub r))))

theorem load (s : S) (w : Bits)
    (r : Runs L s u (stack (cells w) a) [] tree) :
    Runs (loader s L) (.inl .init) u a (true::w).reverse (timed (4*w.length+3) tree) := by
  have aux (vs : Bits) (ne : vs ≠ []) (h : vs.dropLast.reverse = w) :
      Runs (loader s L) (.inl .init) u a vs (timed (4*w.length+3) tree) := by
    cases vs with
    | nil => contradiction
    | cons d ys =>
      have len := congrArg List.length h
      simp at len
      have q := load_tail (v:=[]) s ys d (a:=a) (u:=u) (tree:=tree) (L:=L)
      rw [h,List.append_nil,len] at q
      rw [show 4*w.length+3=4*w.length+1+1+1 by omega,timed_succ,timed_succ]
      exact .putA rfl (.getB rfl (q r))
  exact aux _ (by simp) (by simp)

inductive Exit where
  | begin (y : Bool) | check (y : Bool) | bit (y : Bool) | skip (y x : Bool) | save (y x : Bool)
  deriving Fintype

def unload (go : Bool → S) (L : S → Cmd S) : Exit ⊕ S → Cmd (Exit ⊕ S)
  | .inl (.begin y) => .putB true (.inl (.check y))
  | .inl (.check y) => .getA (fun v => if v.getD false then .inl (.bit y) else .inr (go y))
  | .inl (.bit y) => .getA (fun v => .inl (.skip y (v.getD false)))
  | .inl (.skip y x) => .getA (fun _ => .inl (.save y x))
  | .inl (.save y x) => .putB x (.inl (.check y))
  | .inr x => lift (L x)

theorem leaving (go : Bool → S) {q : S}
    (r : Runs L q u a v tree) : Runs (unload go L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [unload,h];rfl)
  | read h _ ih => exact .read (by rw [unload,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [unload,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [unload,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [unload,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [unload,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [unload,h];rfl) ih

theorem restore_tail (go : Bool → S) (y : Bool) (w : Bits) (cs : List (Column 2))
    (eq : erase cs = cells w) (r : Runs L (go y) u a (w.reverse ++ v) tree) :
    Runs (unload go L) (.inl (.check y)) u (stack cs a) v (timed (4*w.length+1) tree) := by
  induction cs generalizing w v with
  | nil =>
    cases w with
    | nil => rw [timed_succ];exact .getA rfl (leaving go r)
    | cons => simp [cells,erase] at eq
  | cons c cs ih =>
    obtain ⟨x,z,rfl⟩ : ∃ x z, c = col x z := by
      obtain ⟨l,h⟩ := c
      match l with
      | [x,z] => exact ⟨x,z,rfl⟩
      | [] | [_] | _::_::_::_ => simp at h
    cases w with
    | nil => simp [cells,erase] at eq
    | cons b w =>
      simp [erase,cells,col] at eq
      obtain ⟨rfl,eq⟩ := eq
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
      rw [List.length_cons,show 4*(w.length+1)+1=4*w.length+1+1+1+1+1 by omega]
      rw [timed_succ,timed_succ,timed_succ,timed_succ]
      exact .getA rfl (.getA rfl (.getA rfl (.putB rfl (ih w eq r))))

def back (y : Bool) : Exit ⊕ S := .inl (.begin y)
abbrev Board (S : Type) := Load ⊕ Machine (Exit ⊕ S)

def wrap (go : Bool → S) (L : S → Cmd S) : Board S → Cmd (Board S) :=
  Frame.mirror (loader (.inl (false,.enter false start)) (loop back (unload go (Frame.mirror L))))

def bill (b j : ℕ) := 8*(b-1)+5+j*cost 2 (b-1)

theorem wrap_finite [Fintype S] : Nonempty (Fintype (Board S)) := ⟨inferInstance⟩

theorem wrapped (go : Bool → S) {y : Bool} (p : Path false xs y j) (w : Bits)
    (shape : tape xs = cells w) (r : Runs L (go y) u (true::w).reverse v tree) :
    Runs (wrap go L) (.inl .init) u (true::w).reverse v
      (timed (bill (w.length+1) j) tree) := by
  have len : (tape xs).length = w.length := by simp [shape,cells]
  have price : bill (w.length+1) j =
      4*w.length+3+(j*cost 2 (tape xs).length + (4*w.length+2)) := by
    rw [len];unfold bill;simp;omega
  rw [price,timed_add,timed_add (j*cost 2 (tape xs).length)]
  apply Frame.swapped
  apply load
  rw [← shape]
  apply drive back p
  rw [show 4*w.length+2=4*w.length+1+1 by omega,timed_succ]
  refine .putB rfl ?_
  have endEq : erase (tape ((reduce 0)^[j] xs)) = cells w := by
    rw [(clean_size j xs).2,shape]
    simp [erase,cells,Function.comp_def,col]
  apply restore_tail go y w _ endEq
  rw [← List.reverse_cons]
  exact Frame.swapped r

end BitRace.Replay.Composite.Ternary
