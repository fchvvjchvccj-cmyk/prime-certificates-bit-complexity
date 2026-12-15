import BitRace.Replay.Composite.Front

/-! 有限状态逐位展开到 B，读到末尾后补齐，再整栈倒入 A。 -/
namespace BitRace.Replay.Composite.Loader

open Columns
noncomputable section

variable {Q S : Type} {w : ℕ}

structure Rule (Q : Type) (w : ℕ) where
  advance : Q → Bool → Q
  out : Q → Bool → Buf w
  suffix : Q → Buf w
  reject : Q → Bool

inductive PC (Q S : Type) (w : ℕ)
  | rd (q : Q)
  | wr (m : Q ⊕ Bool) (ds : Buf w)
  | rev (bad : Bool)
  | put (bad v : Bool)
  | no
  | go (s : S)
  deriving Fintype

def start : Q ⊕ Bool → PC Q S w
  | .inl q => .rd q
  | .inr v => .rev v

def emit (m : Q ⊕ Bool) (ds : Bits) : PC Q S w :=
  if ds = [] then start m else if h : ds.length ≤ w then .wr m ⟨ds,h⟩ else .no

def lift : Cmd S → Cmd (PC Q S w)
  | .halt v => .halt v
  | .read j => .read fun d => .go (j d)
  | .toss j => .toss fun d => .go (j d)
  | .putA v q => .putA v (.go q)
  | .putB v q => .putB v (.go q)
  | .getA j => .getA fun d => .go (j d)
  | .getB j => .getB fun d => .go (j d)

variable (F : Rule Q w) (L : S → Cmd S) (s : S)

def table : PC Q S w → Cmd (PC Q S w)
  | .rd q => .read fun
    | some d => emit (.inl (F.advance q d)) (F.out q d).val
    | none => emit (.inr (F.reject q)) (F.suffix q).val
  | .wr m ds => .putB (ds.val.head?.getD false) (emit m ds.val.tail)
  | .rev v => .getB fun
    | some d => .put v d
    | none => if v then .no else .go s
  | .put v d => .putA d (.rev v)
  | .no => .halt false
  | .go i => lift (L i)

def data (q : Q) : Bits → Bits
  | [] => (F.suffix q).val
  | d::x => (F.out q d).val ++ data (F.advance q d) x

variable {x a b : Bits} {t : Tree}

theorem lifted {i : S} (h : Runs L i x a b t) : Runs (table F L s) (.go i) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h]; rfl)
  | read h _ ih => exact .read (by rw [table,h]; rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [table,h]; rfl) ih il
  | putA h _ ih => exact .putA (by rw [table,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h]; rfl) ih

theorem pad_add (i j : ℕ) (z : Tree) : pad (i+j) z = pad i (pad j z) :=
  Function.iterate_add_apply _ _ _ _

theorem put_all (m : Q ⊕ Bool) (ds : Bits) (h : ds.length ≤ w)
    (hr : Runs (table F L s) (start m) x [] (ds.reverse ++ b) t) :
    Runs (table F L s) (emit m ds) x [] b (pad ds.length t) := by
  induction ds generalizing b with
  | nil => simpa [emit,pad] using hr
  | cons d ds ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hr
    rw [emit,ite_eq_right (List.cons_ne_nil _ _),dite_eq_left h,List.length_cons,
      pad,Function.iterate_succ_apply']
    exact .putB rfl (ih (by simp at h; omega) hr)

theorem turn (v : Bool)
    (h : v = false → Runs L s [] (b.reverse ++ a) [] t) :
    Runs (table F L s) (.rev v) [] a b
      (pad (2*b.length+1) (if v then .halt false else t)) := by
  induction b generalizing a with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at h
    cases v
    · exact .getB rfl (lifted F L s (h rfl))
    · exact .getB rfl (.halt rfl)
  | cons d b ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,show 2*(b.length+1)+1 = 2+(2*b.length+1) by omega,pad_add]
    exact .getB rfl (.putA rfl (ih h))

theorem scan (q : Q)
    (h : Runs (table F L s) (.rev (F.reject (x.foldl F.advance q))) []
      [] ((data F q x).reverse ++ b) t) :
    Runs (table F L s) (.rd q) x [] b (pad (x.length+(data F q x).length+1) t) := by
  induction x generalizing b q with
  | nil =>
    rw [data,List.length_nil,zero_add,pad,Function.iterate_succ_apply']
    exact .read rfl (put_all F L s (.inr (F.reject q)) _ (F.suffix q).property h)
  | cons d x ih =>
    simp only [List.foldl_cons,data,List.reverse_append,List.append_assoc] at h
    rw [data,List.length_append,List.length_cons,show x.length+1+
        ((F.out q d).val.length+(data F (F.advance q d) x).length)+1 =
        1+((F.out q d).val.length+(x.length+(data F (F.advance q d) x).length+1)) by omega,
      pad_add,pad_add]
    exact .read rfl (put_all F L s (.inl (F.advance q d)) _ (F.out q d).property (ih _ h))

theorem runs (q : Q) (ds : Buf w)
    (h : F.reject (x.foldl F.advance q) = false → Runs L s [] (ds.val ++ data F q x) [] t) :
    Runs (table F L s) (emit (.inl q) ds.val) x [] []
      (pad (x.length+3*(ds.val ++ data F q x).length+2)
        (if F.reject (x.foldl F.advance q) then .halt false else t)) := by
  have ht := turn F L s (a := []) (b := (ds.val ++ data F q x).reverse)
    (F.reject (x.foldl F.advance q)) (t := t) (by simpa using h)
  rw [List.length_reverse,List.reverse_append] at ht
  have hh := scan F L s q ht
  rw [show x.length+3*(ds.val ++ data F q x).length+2 =
    ds.val.length + ((x.length+(data F q x).length+1) +
      (2*(ds.val ++ data F q x).length+1)) by rw [List.length_append]; omega,
    pad_add,pad_add]
  apply put_all F L s _ _ ds.property
  simpa [start] using hh

end
end BitRace.Replay.Composite.Loader
