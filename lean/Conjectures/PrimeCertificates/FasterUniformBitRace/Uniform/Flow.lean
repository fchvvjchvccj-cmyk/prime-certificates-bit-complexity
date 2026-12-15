import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Simulation

namespace UniformPair.Flow

open Many

abbrev Store := List Bits

/-- 一条结构化程序只能通过位和空栈标志分支。循环每轮先从指定栈读一位。 -/
inductive Job where
  | skip
  | new
  | free
  | put (i : ℕ) (b : Bool)
  | pop (i : ℕ) (f : Option Bool → Job)
  | seq (a b : Job)
  | loop (i : ℕ) (f : Bool → Job)

inductive Run : Job → Store → Store → ℕ → Prop where
  | skip {m} : Run .skip m m 1
  | new {m} : Run .new m ([] :: m) 1
  | free {m} : Run .free ([] :: m) m 1
  | put {l r : Store} {w : Bits} {b : Bool} {i : ℕ} (hi : l.length = i) :
      Run (.put i b) (l ++ w :: r) (l ++ (b :: w) :: r) 1
  | pop {l r : Store} {w : Bits} {f i m t} (hi : l.length = i)
      (body : Run (f w.head?) (l ++ w.tail :: r) m t) :
      Run (.pop i f) (l ++ w :: r) m (t+1)
  | seq {a b l m r t u} (left : Run a l m t) (right : Run b m r u) :
      Run (.seq a b) l r (t+u+1)
  | done {l r : Store} {i f} (hi : l.length = i) :
      Run (.loop i f) (l ++ [] :: r) (l ++ [] :: r) 1
  | more {l r : Store} {i f b w m s t u} (hi : l.length = i)
      (first : Run (f b) (l ++ w :: r) m t) (rest : Run (.loop i f) m s u) :
      Run (.loop i f) (l ++ (b :: w) :: r) s (t+u+1)
  | weaken {a l r t u} (run : Run a l r t) (hu : t ≤ u) : Run a l r u

/-- 每个程序点由未执行的指令和固定的后续代码组成。 -/
inductive PC where
  | load
  | add (b : Bool)
  | go (p : List Job)
  | finish (b : Bool)

def nodes : Job → List Job → List PC
  | .seq a b, q => .go (.seq a b :: q) :: (nodes a (b :: q) ++ nodes b q)
  | .pop i f, q => .go (.pop i f :: q) ::
      (nodes (f none) q ++ nodes (f (some false)) q ++ nodes (f (some true)) q)
  | .loop i f, q => .go (.loop i f :: q) ::
      (nodes (f false) (.loop i f :: q) ++ nodes (f true) (.loop i f :: q))
  | p, q => [.go (p :: q)]

def graph (p : Job) : List PC :=
  [.load, .add false, .add true, .go [], .finish false, .finish true] ++ nodes p []

def index : PC → ℕ
  | .go (.put i _ :: _) | .go (.pop i _ :: _) | .go (.loop i _ :: _) => i
  | _ => 0

def width (p : Job) := (graph p).map index |>.sum

theorem index_le {p : Job} {x : PC} (h : x ∈ graph p) : index x ≤ width p :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)

abbrev Loc (p : Job) := {x : PC // x ∈ graph p}

noncomputable def label (p : Job) (s : PC) : Loc p := by
  classical
  exact if h : s ∈ graph p then ⟨s,h⟩ else ⟨.load, by simp [graph]⟩

theorem decode {p : Job} {x : PC} (h : x ∈ graph p) : (label p x).val = x := by
  simp [label, h]

def slot (p : Job) (i : ℕ) : Fin (width p + 1) := ⟨min i (width p), by omega⟩

noncomputable def step (p : Job) (a : Loc p) : Inst (Loc p) (width p + 1) :=
  let g := fun q => label p (.go q)
  match a.val with
  | .load => .input (fun b => match b with
      | none => g [p]
      | some v => label p (.add v))
  | .add v => .access 0 (.put v (label p .load))
  | .finish v => .stop v
  | .go [] => .access 0 (.get (fun b => label p (.finish b.isSome)))
  | .go (.skip :: q) => .input (fun _ => g q)
  | .go (.new :: q) => .fresh (g q)
  | .go (.free :: q) => .release (g q)
  | .go (.put i b :: q) => .access (slot p i) (.put b (g q))
  | .go (.pop i f :: q) => .access (slot p i) (.get (fun b => g (f b :: q)))
  | .go (.seq a b :: q) => .input (fun _ => g (a :: b :: q))
  | .go (.loop i f :: q) => .access (slot p i) (.get (fun b => label p (match b with
      | none => .go q
      | some v => .go (f v :: .loop i f :: q))))

/-- 寄存器编号的上界仅由程序的语法树决定。 -/
theorem here {p a : Job} {q : List Job} (h : nodes a q ⊆ graph p) :
    PC.go (a :: q) ∈ graph p := by
  apply h
  cases a <;> simp [nodes]

def flatten : Store → Tape
  | [] => []
  | w :: m => w.map some ++ none :: flatten m

theorem flatten_append (a b : Store) : flatten (a ++ b) = flatten a ++ flatten b := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [List.cons_append, flatten, ih, List.append_assoc]

theorem pass_store (l : Store) : Pass l.length (flatten l) := by
  induction l with
  | nil => exact .nil
  | cons w l ih =>
    induction w with
    | nil => exact .sep ih
    | cons b w stepw => exact .data b stepw

theorem pass_slot {p : Job} {i : ℕ} (l : Store) (hi : l.length = i)
    (h : i ≤ width p) : Pass (slot p i).val (flatten l) := by
  simp only [slot, min_eq_left h]
  rw [← hi]
  exact pass_store l


def Wins (p : Job) (a : PC) (x : Bits) (m : Tape) (v : Bool) (t : ℕ) :=
  ∃ u ≤ t, Trace (step p) u (label p a) x m v

variable {p : Job} {a b : PC} {x : Bits} {m : Tape} {v : Bool} {t u : ℕ}

theorem Wins.weaken (h : Wins p a x m v t) (hu : t ≤ u) : Wins p a x m v u := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.trans hu,h⟩

theorem Wins.jump (h : Wins p b [] m v t)
    (he : step p (label p a) = .input (fun _ => label p b)) :
    Wins p a [] m v (t+1) := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i+1,by omega,.input he h⟩

theorem Wins.read {i : Fin (width p+1)} {l r : Tape} (w : Bits)
    (j : Option Bool → PC) (ok : Pass i.val l)
    (he : step p (label p a) = .access i (.get (fun z => label p (j z))))
    (h : Wins p (j w.head?) x (l ++ (w.tail.map some ++ r)) v t)
    (hr : ∃ tail, r = none :: tail) :
    Wins p a x (l ++ (w.map some ++ r)) v (t+1) := by
  obtain ⟨tail, rfl⟩ := hr
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i+1,by omega,?_⟩
  cases w with
  | nil => exact .empty he ok h
  | cons z w => exact .get he ok h

theorem sub (a b c : List PC) (h : a ++ b ⊆ c) : a ⊆ c ∧ b ⊆ c :=
  ⟨fun _ e => h (List.mem_append_left _ e), fun _ e => h (List.mem_append_right _ e)⟩

theorem emit {j : Job} {l r : Store} (h : Run j l r t) (q : List Job)
    (hg : nodes j q ⊆ graph p) (tail : Wins p (.go q) [] (flatten r) v u) :
    Wins p (.go (j :: q)) [] (flatten l) v (t+u) := by
  induction h generalizing q u with
  | skip =>
    rw [add_comm]
    apply tail.jump
    simp only [step, decode (here hg)]
  | new =>
    obtain ⟨i,hi,h⟩ := tail
    exact ⟨i+1, by omega, .fresh (by simp only [step, decode (here hg)]) h⟩
  | free =>
    obtain ⟨i,hi,h⟩ := tail
    exact ⟨i+1, by omega, .release (by simp only [step, decode (here hg)]) h⟩
  | @put l r w z i hi =>
    have addr : i ≤ width p := index_le (here hg)
    rw [flatten_append, flatten] at tail ⊢
    obtain ⟨s,hs,h⟩ := tail
    exact ⟨s+1, by omega, .put (by simp only [step, decode (here hg)]) (pass_slot l hi addr) h⟩
  | @pop l r w f i m t hi body ih =>
    have addr : i ≤ width p := index_le (here hg)
    have child : nodes (f w.head?) q ⊆ graph p := by
      intro s hs
      apply hg
      rw [nodes]
      cases e : w.head? with
      | none => rw [e] at hs; simp [hs]
      | some z => rw [e] at hs; cases z <;> simp [hs]
    have cont := ih q child tail
    rw [flatten_append, flatten] at cont ⊢
    rw [show t+1+u = t+u+1 by omega]
    exact Wins.read w (fun z => .go (f z :: q)) (pass_slot l hi addr)
      (by simp only [step, decode (here hg)]) cont ⟨_,rfl⟩
  | @seq a b l m r t d ha hb ia ib =>
    have subs : nodes a (b :: q) ++ nodes b q ⊆ graph p :=
      fun _ hs => hg (by rw [nodes]; exact List.mem_cons_of_mem _ hs)
    obtain ⟨aa,bb⟩ := sub _ _ _ subs
    rw [show t+d+1+u = t+(d+u)+1 by omega]
    apply (ia _ aa (ib _ bb tail)).jump
    simp only [step, decode (here hg)]
  | @done l r i f hi =>
    have addr : i ≤ width p := index_le (here hg)
    rw [flatten_append, flatten] at tail ⊢
    rw [add_comm]
    exact Wins.read [] (fun z => match z with
      | none => .go q
      | some b => .go (f b :: .loop i f :: q)) (pass_slot l hi addr)
      (by simp only [step, decode (here hg)]) tail ⟨_,rfl⟩
  | @more l r i f z w m s t d hi first rest ia ib =>
    have addr : i ≤ width p := index_le (here hg)
    have child : nodes (f z) (.loop i f :: q) ⊆ graph p := by
      intro s hs
      apply hg
      rw [nodes]
      cases z <;> simp [hs]
    have cont := ia _ child (ib _ hg tail)
    rw [flatten_append, flatten] at cont ⊢
    rw [show t+d+1+u = t+(d+u)+1 by omega]
    exact Wins.read (z::w) (fun c => match c with
      | none => .go q
      | some b => .go (f b :: .loop i f :: q)) (pass_slot l hi addr)
      (by simp only [step, decode (here hg)]) cont ⟨_,rfl⟩
  | weaken _ hu ih => exact (ih q hg tail).weaken (by omega)


theorem load (p : Job) (x w : Bits) (r : Tape)
    (h : Wins p (.go [p]) [] ((x.reverse ++ w).map some ++ r) v t) :
    Wins p .load x (w.map some ++ r) v (2*x.length+1+t) := by
  have hl : PC.load ∈ graph p := by simp [graph]
  induction x generalizing w with
  | nil =>
    obtain ⟨u,hu,h⟩ := h
    refine ⟨u+1, by simp; omega, ?_⟩
    apply Trace.input (j := fun b => match b with
      | none => label p (.go [p])
      | some b => label p (.add b))
    · simp only [step, decode hl]
    · exact h
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨u,hu,h⟩ := ih (b :: w) h
    have hm : PC.add b ∈ graph p := by cases b <;> simp [graph]
    refine ⟨u+1+1, by rw [List.length_cons]; omega, ?_⟩
    apply Trace.input (j := fun z => match z with
      | none => label p (.go [p])
      | some c => label p (.add c))
    · simp only [step, decode hl]
    · change Trace _ _ (label p (.add b)) x _ _
      exact Trace.put (l := []) (r := w.map some ++ r) (bit := b)
        (i := 0) (q := label p .load) (by simp only [step, decode hm]) .nil h

theorem output (p : Job) (w : Bits) (r : Tape) :
    Wins p (.go []) [] (w.map some ++ none :: r) w.head?.isSome 2 := by
  have hm : PC.go [] ∈ graph p := by simp [graph]
  have ha : PC.finish w.head?.isSome ∈ graph p := by cases w.head?.isSome <;> simp [graph]
  apply Wins.read (l := []) (i := 0) w (fun z => .finish z.isSome) .nil _ _ ⟨_,rfl⟩
  · simp only [step, decode hm]
  · exact ⟨1,le_rfl,.stop (by simp only [step, decode ha])⟩

theorem compile (p : Job) (x w : Bits) (r : Store) (t : ℕ)
    (h : Run p (x.reverse :: List.replicate (width p) []) (w :: r) t) :
    ∃ j ≤ 2*x.length+1+(t+2),
      Trace (step p) j (label p .load) x (List.replicate (width p + 1) none) w.head?.isSome := by
  have g := emit (p := p) h [] (by intro a ha; simp [graph, ha]) (output p w (flatten r))
  have empty (i : ℕ) : flatten (List.replicate i []) = List.replicate i none := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, flatten, ih, List.replicate_succ]; rfl
  rw [flatten, empty] at g
  rw [List.replicate_succ]
  exact load p x [] _ (by simpa using g)

end UniformPair.Flow
