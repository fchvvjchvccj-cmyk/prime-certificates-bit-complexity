import BitRace.Replay.TowerClock

/-! 从输入直接造双倍长度的帧。在 A 上补高零列，B 暂存低列，读完搬回。 -/
namespace BitRace.Tower.Load
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open BitRace.Frame (val buf buf_val)

noncomputable section
inductive State (K : ℕ)
  | start (second : Bool)
  | read (first : Bool) (pre : Buffer K)
  | zeros (more : Bool) (col : Column (width K)) (todo : Buffer (width K))
  | data (more : Bool) (todo : Buffer (width K))
  | drain
  | copy (v : Bool)
  deriving Fintype
end

variable {K : ℕ} {S : Type} (e : Lane K ≃ Column (width K)) (x c d : ℕ)

def low (first : Bool) (x : ℕ) : ℕ := if first then x else 0

def cell (first : Bool) (ds : Bits) :=
  e (lane K (low first x) (low first (x+c)) (val ds-low first d) 0 (low first 1))

def zero := e (lane K 0 0 0 0 0)

def emitCol (more : Bool) (col : Column (width K)) : State K :=
  .zeros more col (buf (width K) (zero e).val.reverse)

def input (first : Bool) (pre : Bits) : Option Bool → State K
  | none => emitCol e false (cell e x c d first pre)
  | some v =>
    let l := pre++[v]
    if l.length=K then emitCol e true (cell e x c d first l)
    else .read first (buf K l)

def code (i : State K → S) (exit : S) : State K → Cmd S
  | .start v => .putA false (i (.read true (buf K [true,v])))
  | .read first pre => .read (fun v => i (input e x c d first pre.val v))
  | .zeros more col r => match r.val with
    | [] => .putB true (i (.data more (buf (width K) col.val)))
    | v::vs => .putA v (i (.zeros more col (buf (width K) vs)))
  | .data more r => match r.val with
    | [] => .putA true (i (if more then .read false (buf K []) else .drain))
    | v::vs => .putB v (i (.data more (buf (width K) vs)))
  | .drain => .getB (fun v => match v with
    | none => exit
    | some w => i (.copy w))
  | .copy v => .putA v (i .drain)

def Wired (P : S → Cmd S) (i : State K → S) (exit : S) :=
  ∀ q, P (i q) = code e x c d i exit q

variable {e x c d} {P : S → Cmd S} {i : State K → S} {exit : S}
  {u a b : Bits} {tree : Tree}

theorem drain (h : Wired e x c d P i exit)
    (r : Runs P exit u (b.reverse ++ a) [] tree) :
    Runs P (i .drain) u a b (timed (2*b.length+1) tree) := by
  induction b generalizing a with
  | nil =>
    rw [List.length_nil,mul_zero,timed_succ]
    exact .getB (h _) r
  | cons v b ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 2*(b.length+1)+1=2*b.length+1+1+1 by omega,timed_succ,timed_succ]
    exact .getB (h _) (.putA (h (.copy v)) (ih r))

theorem data (h : Wired e x c d P i exit) (more : Bool) (l : Bits) (hl : l.length ≤ width K)
    (r : Runs P (i (if more then .read false (buf K []) else .drain))
      u (true::a) (l.reverse++b) tree) :
    Runs P (i (.data more (buf (width K) l))) u a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putA (by rw [h,code,buf_val hl]) r
  | cons v l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putB (by rw [h,code,buf_val hl]) (ih (by simp at hl;omega) r)

theorem zeros (h : Wired e x c d P i exit) (more : Bool) (col : Column (width K))
    (l : Bits) (hl : l.length ≤ width K)
    (r : Runs P (i (.data more (buf (width K) col.val))) u (l.reverse++a) (true::b) tree) :
    Runs P (i (.zeros more col (buf (width K) l))) u a b (timed (l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putB (by rw [h,code,buf_val hl]) r
  | cons v l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putA (by rw [h,code,buf_val hl]) (ih (by simp at hl;omega) r)

theorem emit (h : Wired e x c d P i exit) (more : Bool) (col : Column (width K))
    (r : Runs P (i (if more then .read false (buf K []) else .drain)) u
      (true::((zero e).val++a)) (col.val.reverse++true::b) tree) :
    Runs P (i (emitCol e more col)) u a b (timed (2*(width K+1)) tree) := by
  have h₁ := data h more col.val col.property.le (b:=true::b) r
  have h₂ := zeros h more col (zero e).val.reverse (by simp [(zero e).property])
    (a:=a) (b:=b) (by rw [List.reverse_reverse];exact h₁)
  rw [List.length_reverse,(zero e).property,col.property] at h₂
  rwa [two_mul,timed_add]

end BitRace.Tower.Load
