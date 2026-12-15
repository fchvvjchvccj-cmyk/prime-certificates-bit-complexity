import Conjectures.PrimeCertificates.FasterUniformBitRace.ExactSimulation

/-!
任意固定宽度的列变换。每列一个标记位，串尾一个零。两栈都可以保留
任意下层数据。单次去程按给定的有限表更新列与控制，回程复位列序和位序。
-/

namespace BitRace.EF.Criterion.Sweep

open BitRace.Machines

abbrev Column (m : ℕ) := {w : Bits // w.length = m}
abbrev Buffer (m : ℕ) := {w : Bits // w.length ≤ m}

noncomputable instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
noncomputable instance (m : ℕ) : Fintype (Column m) := (List.finite_length_eq Bool m).fintype

noncomputable section

/-- d 为假时读 A 写 B，为真时读 B 写 A。 -/
inductive PC (Q : Type) (m : ℕ) where
  | enter (d : Bool) (q : Q)
  | check (d : Bool) (q : Q)
  | rd (d : Bool) (q : Q) (acc : Buffer m)
  | wr (d : Bool) (q : Q) (todo : Buffer m)
  | done (q : Q)
  deriving Fintype

end

abbrev Rule (Q : Type) (m : ℕ) := Q → Column m → Q × Column m

variable {m : ℕ} {Q : Type} {d v : Bool} {x a b : Bits} {t z : ℕ}

def push {S : Type} (d : Bool) (w : Bool) (s : S) : UniformPair.Cmd S :=
  if d then .putA w s else .putB w s

def pop {S : Type} (d : Bool) (j : Option Bool → S) : UniformPair.Cmd S :=
  if d then .getB j else .getA j

def act (f : Rule Q m) (d : Bool) : Rule Q m :=
  if d then fun q c => (q,c) else f

def sending (d : Bool) (q : Q) (l : Bits) : PC Q m :=
  if h : l.length ≤ m then .wr d q ⟨l,h⟩ else .done q

def receive (f : Bool → Rule Q m) (d : Bool) (q : Q) (l : Bits) : PC Q m :=
  if h : l.length = m then
    let y := f d q ⟨l,h⟩
    sending d y.1 y.2.val
  else if h : l.length ≤ m then .rd d q ⟨l,h⟩ else .done q

def after (d : Bool) (q : Q) : PC Q m :=
  if d then .done q else .enter true q

/-- 每个状态对应一条指令。读完最后一位时的有限表计算直接决定跳转目标。 -/
def duplex (f : Bool → Rule Q m) (exit : Q → UniformPair.Cmd (PC Q m)) :
    PC Q m → UniformPair.Cmd (PC Q m)
  | .enter d q => push d false (.check d q)
  | .check d q => pop d (fun o => if o.getD false then receive f d q [] else after d q)
  | .rd d q acc => pop d (fun o => receive f d q (acc.val ++ [o.getD false]))
  | .wr d q todo =>
    match todo.val with
    | [] => push d true (.check d q)
    | w :: rest => push d w (sending d q rest)
  | .done q => exit q

/-- 单向变换是回程恒等的特例。 -/
def program (f : Rule Q m) (exit : Q → UniformPair.Cmd (PC Q m)) :=
  duplex (act f) exit

/-- 只假定四个栈操作的接续规则。可对接确定性指令轨迹，也可接完整随机树。 -/
structure Target (f : Bool → Rule Q m) where
  holds : PC Q m → Bits → Bits → ℕ → Prop
  putA : ∀ {s w p a b t}, (∀ exit, duplex f exit s = .putA w p) →
    holds p (w::a) b t → holds s a b (t+1)
  putB : ∀ {s w p a b t}, (∀ exit, duplex f exit s = .putB w p) →
    holds p a (w::b) t → holds s a b (t+1)
  getA : ∀ {s j w a b t}, (∀ exit, duplex f exit s = .getA j) →
    holds (j (some w)) a b t → holds s (w::a) b (t+1)
  getB : ∀ {s j w a b t}, (∀ exit, duplex f exit s = .getB j) →
    holds (j (some w)) a b t → holds s a (w::b) (t+1)

def deterministic (f : Bool → Rule Q m) (exit : Q → UniformPair.Cmd (PC Q m))
    (v : Bool) (x : Bits) (z : ℕ) : Target f where
  holds s a b t := Trace (duplex f exit) v s x a b t z
  putA h r := .putA (h exit) r
  putB h r := .putB (h exit) r
  getA h r := .getA (h exit) r
  getB h r := .getB (h exit) r

variable {f : Bool → Rule Q m} {R : Target f} {q : Q}

/-- 从当前读取方向看两个栈。 -/
def At (R : Target f) (d : Bool) (s : PC Q m) (a b : Bits) (t : ℕ) :=
  R.holds s (if d then b else a) (if d then a else b) t

theorem pushed {s u : PC Q m} {w : Bool}
    (h : ∀ exit, duplex f exit s = push d w u) (r : At R d u a (w :: b) t) :
    At R d s a b (t + 1) := by
  cases d
  · exact R.putB h r
  · exact R.putA h r

theorem popped {s : PC Q m} {j : Option Bool → PC Q m} {w : Bool}
    (h : ∀ exit, duplex f exit s = pop d j) (r : At R d (j (some w)) a b t) :
    At R d s (w :: a) b (t + 1) := by
  cases d
  · exact R.getA h r
  · exact R.getB h r

theorem send_trace (l : Bits) (hl : l.length ≤ m)
    (r : At R d (.check d q) a (true :: (l.reverse ++ b)) t) :
    At R d (sending d q l) a b (t + l.length + 1) := by
  induction l generalizing b with
  | nil =>
    rw [sending, dite_eq_left hl]
    exact pushed (fun _ => rfl) r
  | cons w rest ih =>
    rw [List.reverse_cons, List.append_assoc] at r
    rw [sending, dite_eq_left hl, List.length_cons, ← Nat.add_assoc]
    exact pushed (fun _ => rfl) (ih (by simp at hl; omega) (b := w :: b) r)

theorem receive_trace (pre rest : Bits) (hl : (pre ++ rest).length = m)
    (r : At R d
      (sending d (f d q ⟨pre ++ rest,hl⟩).1 (f d q ⟨pre ++ rest,hl⟩).2.val)
      a b t) :
    At R d (receive f d q pre) (rest ++ a) b (t + rest.length) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at hl r
    rw [receive, dite_eq_left hl]
    exact r
  | cons w rest ih =>
    have he : (pre ++ [w] ++ rest).length = m := by simpa using hl
    have ha : pre.length < m := by simp at hl; omega
    rw [receive, dite_eq_right ha.ne, dite_eq_left ha.le, List.length_cons, ← Nat.add_assoc]
    have hh := ih (pre ++ [w]) he (by simpa using r)
    exact popped (fun _ => rfl) hh

/-- 每列 m+1 次读取和 m+1 次写入，含标记位。 -/
theorem cell_trace (c : Column m)
    (r : At R d (.check d (f d q c).1) a
      (true :: ((f d q c).2.val.reverse ++ b)) t) :
    At R d (.check d q) (true :: (c.val ++ a)) b
      (t + 2 * (m + 1)) := by
  have hs := send_trace _ (f d q c).2.property.le r
  have hh := receive_trace (q := q) [] c.val c.property hs
  rw [(f d q c).2.property, c.property] at hh
  rw [show t + 2 * (m + 1) = t + m + 1 + m + 1 by omega]
  exact popped (fun _ => rfl) hh

end BitRace.EF.Criterion.Sweep
