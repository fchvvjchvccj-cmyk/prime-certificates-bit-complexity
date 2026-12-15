import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Machine

namespace UniformPair.Many

abbrev Tape := List (Option Bool)

/-- 只能越过完整寄存器。末尾的分隔符也作为一个符号搬运。 -/
inductive Pass : ℕ → Tape → Prop where
  | nil : Pass 0 []
  | data {i : ℕ} {w : Tape} (v : Bool) : Pass (i+1) w → Pass (i+1) (some v :: w)
  | sep {i : ℕ} {w : Tape} : Pass i w → Pass (i+1) (none :: w)

inductive Op (σ : Type) where
  | put (v : Bool) (q : σ)
  | get (j : Option Bool → σ)
  deriving Fintype

inductive Inst (σ : Type) (k : ℕ) where
  | stop (v : Bool)
  | input (j : Option Bool → σ)
  | fresh (q : σ)
  | release (q : σ)
  | access (i : Fin k) (op : Op σ)

variable {σ : Type} {k : ℕ} (P : σ → Inst σ k)

/-- 从当前配置读到停机指令所需的实际步数，包含最后一步。 -/
inductive Trace : ℕ → σ → Bits → Tape → Bool → Prop where
  | stop {s x w v} (h : P s = .stop v) : Trace 1 s x w v
  | input {t s x w v j} (h : P s = .input j)
      (next : Trace t (j x.head?) x.tail w v) : Trace (t+1) s x w v
  | fresh {t s x w v q} (h : P s = .fresh q)
      (next : Trace t q x (none :: w) v) : Trace (t+1) s x w v
  | release {t s x w v q} (h : P s = .release q)
      (next : Trace t q x w v) : Trace (t+1) s x (none :: w) v
  | put {t s x l r v i bit q} (h : P s = .access i (.put bit q)) (ok : Pass i.val l)
      (next : Trace t q x (l ++ some bit :: r) v) : Trace (t+1) s x (l ++ r) v
  | empty {t s x l r v i j} (h : P s = .access i (.get j)) (ok : Pass i.val l)
      (next : Trace t (j none) x (l ++ none :: r) v) : Trace (t+1) s x (l ++ none :: r) v
  | get {t s x l r v i bit j} (h : P s = .access i (.get j)) (ok : Pass i.val l)
      (next : Trace t (j (some bit)) x (l ++ r) v) : Trace (t+1) s x (l ++ some bit :: r) v

def encode : Tape → Bits
  | [] => []
  | none :: w => false :: encode w
  | some b :: w => true :: b :: encode w

inductive State (σ : Type) (k : ℕ) where
  | init (i : Fin (k+1))
  | main (s : σ)
  | seek (i : Fin (k+1)) (o : Op σ)
  | sep (i : Fin (k+1)) (o : Op σ)
  | read (i : Fin (k+1)) (o : Op σ)
  | save (i : Fin (k+1)) (o : Op σ) (b : Bool)
  | tag (i : Fin (k+1)) (o : Op σ)
  | act (o : Op σ)
  | lead (s : σ)
  | restore (s : σ)
  | take (j : Option Bool → σ)
  | back (s : σ)
  | unpack (s : σ)
  | write (s : σ) (b : Bool)
  | mark (s : σ)
  deriving Fintype

def pred (i : Fin (k+1)) : Fin (k+1) := ⟨i.val-1, by omega⟩

def program (start : σ) : State σ k → Cmd (State σ k)
  | .init i => if i.val = 0 then .skip (.main start) else .putA false (.init (pred i))
  | .main s =>
    match P s with
    | .stop v => .stop v
    | .input j => .read (fun v => .main (j v))
    | .fresh q => .putA false (.main q)
    | .release q => .getA (fun _ => .main q)
    | .access i o => .skip (.seek i.castSucc o)
  | .seek i o =>
    if i.val = 0 then .skip (.act o)
    else .getA (fun b => if b = some true then .read i o else .sep (pred i) o)
  | .sep i o => .putB false (.seek i o)
  | .read i o => .getA (fun b => .save i o (b.getD false))
  | .save i o b => .putB b (.tag i o)
  | .tag i o => .putB true (.seek i o)
  | .act (.put b s) => .putA b (.lead s)
  | .lead s => .putA true (.back s)
  | .act (.get j) => .getA (fun b => if b = some true then .take j else .restore (j none))
  | .take j => .getA (fun b => .back (j b))
  | .restore s => .putA false (.back s)
  | .back s => .getB fun b =>
    match b with
    | none => .main s
    | some true => .unpack s
    | some false => .restore s
  | .unpack s => .getB fun b => .write s (b.getD false)
  | .write s b => .putA b (.mark s)
  | .mark s => .putA true (.back s)

variable (start : σ)

def Enough (q : State σ k) (x a b : Bits) (v : Bool) (t : ℕ) : Prop :=
  ∀ u, t ≤ u → eval (program P start) u q x a b = some v

/-- B 的每个符号最多用四步还原，最后再读一次空栈。 -/
theorem back (s : σ) (x : Bits) (v : Bool) (l r : Tape) (t : ℕ)
    (h : Enough P start (.main s) x (encode (l ++ r)) [] v t) :
    Enough P start (.back s) x (encode r) (encode l.reverse) v (4*l.length + 1 + t) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    intro u hu
    cases u with
    | zero => omega
    | succ u =>
      rw [eval, program]
      exact h u (by omega)
  | append_singleton l z ih =>
    intro u hu
    simp only [List.length_append, List.length_cons, List.length_nil] at hu
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases z with
    | none =>
      obtain _ | _ | u := u
      · omega
      · omega
      simp only [eval, program, encode, List.head?_cons, List.tail_cons]
      exact ih _ h u (by omega)
    | some b =>
      obtain _ | _ | _ | _ | u := u
      · omega
      · omega
      · omega
      · omega
      simp only [eval, program, encode, List.head?_cons, List.tail_cons, Option.getD_some]
      exact ih _ h u (by omega)

/-- 正向移动游标时只在完整分隔符处减少计数。 -/
theorem seek (o : Op σ) (x : Bits) (v : Bool) {i : ℕ} {l : Tape} (ok : Pass i l)
    (hi : i < k+1) (r w : Tape) (t : ℕ)
    (h : Enough P start (.act o) x (encode r) (encode (l.reverse ++ w)) v t) :
    Enough P start (.seek ⟨i,hi⟩ o) x (encode (l ++ r)) (encode w) v (4*l.length + 1 + t) := by
  induction ok generalizing w with
  | nil =>
    intro u hu
    cases u with
    | zero => omega
    | succ u =>
      simp only [eval, program, ite_true, List.nil_append]
      exact h u (by omega)
  | @data i l b ok ih =>
    intro u hu
    rw [List.length_cons] at hu
    obtain _ | _ | _ | _ | u := u
    · omega
    · omega
    · omega
    · omega
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    simp only [List.cons_append, eval, program, encode, List.head?_cons, List.tail_cons,
      Option.getD_some, Nat.succ_ne_zero, ↓reduceIte]
    exact ih hi _ h u (by omega)
  | @sep i l ok ih =>
    intro u hu
    rw [List.length_cons] at hu
    obtain _ | _ | u := u
    · omega
    · omega
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    simp only [List.cons_append, eval, program, encode, List.head?_cons, List.tail_cons,
      Nat.succ_ne_zero, ↓reduceIte, Option.some.injEq, Bool.false_eq_true]
    exact ih (by omega) _ h u (by omega)

end UniformPair.Many
