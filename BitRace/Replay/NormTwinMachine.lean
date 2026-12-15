import BitRace.Replay.NormTwinWord
import BitRace.Replay.FrameWatch

/-! A 保留反向输入，B 以一元计数。长度不合时也读到 EOF 并清空 B。 -/
namespace BitRace.NormOrbit.Twin
open Replay EF.Criterion.Sweep

inductive PC
  | read (p : Phase)
  | save (p : Phase) (d : Bool)
  | push (p : Phase)
  | pop (p : Phase)
  | drain (ok : Bool)
  deriving Fintype

def after : Phase × Op → PC
  | (p,.keep) => .read p
  | (p,.push) => .push p
  | (p,.pop) => .pop p

def ticks : Op → ℕ
  | .keep => 2
  | _ => 3

def price : Phase → ℕ → Bits → ℕ
  | _,k,[] => k+2
  | p,k,d::ds =>
    let q := act k (step p d)
    price q.1 q.2 ds + ticks (step p d).2

theorem bound (p : Phase) (k : ℕ) (w : Bits) : price p k w ≤ 4*w.length+k+2 := by
  induction w generalizing p k with
  | nil => simp [price]
  | cons d w ih =>
    have h := ih (act k (step p d)).1 (act k (step p d)).2
    rw [price,List.length_cons]
    rcases st : step p d with ⟨q,o⟩
    rw [st] at h
    cases o <;> simp only [ticks,act] at h ⊢ <;> try omega
    split at h <;> rename_i e <;> simp [e] at h ⊢ <;> omega

variable {S : Type} (P : S → Cmd S) (go : Bool → S)
  {tree : Tree} {a b u : Bits}

def table : PC ⊕ S → Cmd (PC ⊕ S)
  | .inr s => Frame.Watch.lift (P s)
  | .inl (.read p) => .read fun
    | none => .inl (.drain (decide (p=.done)))
    | some d => .inl (.save p d)
  | .inl (.save p d) => .putA d (.inl (after (step p d)))
  | .inl (.push p) => .putB true (.inl (.read p))
  | .inl (.pop p) => .getB fun
    | none => .inl (.read .bad)
    | some _ => .inl (.read p)
  | .inl (.drain ok) => .getB fun
    | none => .inr (go ok)
    | some _ => .inl (.drain false)

theorem enter {s : S} (r : Runs P s u a b tree) :
    Runs (table P go) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem drain (k : ℕ) (ok : Bool)
    (r : Runs P (go (ok && decide (k=0))) [] a [] tree) :
    Runs (table P go) (.inl (.drain ok)) [] a (List.replicate k true)
      (timed (k+1) tree) := by
  induction k generalizing ok with
  | zero =>
    simp only [decide_true,Bool.and_true] at r
    exact .getB rfl (enter P go r)
  | succ k ih =>
    rw [List.replicate_succ,timed_succ]
    exact .getB rfl (ih false (by simpa using r))

theorem action (p : Phase) (k : ℕ) (d : Bool)
    (r : Runs (table P go) (.inl (.read (act k (step p d)).1))
      u (d::a) (List.replicate (act k (step p d)).2 true) tree) :
    Runs (table P go) (.inl (.read p)) (d::u) a (List.replicate k true)
      (timed (ticks (step p d).2) tree) := by
  rcases st : step p d with ⟨q,o⟩
  rw [st] at r
  have link : table P go (.inl (.save p d)) = .putA d (.inl (after (q,o))) := by rw [table,st]
  cases o with
  | keep => exact .read rfl (.putA link r)
  | push =>
    simp only [act,List.replicate_succ] at r
    exact .read rfl (.putA link (.putB rfl r))
  | pop =>
    cases k with
    | zero => exact .read rfl (.putA link (.getB rfl r))
    | succ k =>
      rw [List.replicate_succ]
      exact .read rfl (.putA link (.getB rfl r))

theorem scan (p : Phase) (k : ℕ) (w : Bits)
    (r : Runs P (go (eval p k w)) [] (w.reverse++a) [] tree) :
    Runs (table P go) (.inl (.read p)) w a (List.replicate k true)
      (timed (price p k w) tree) := by
  induction w generalizing p k a with
  | nil =>
    rw [eval,show decide (p=.done ∧ k=0) = (decide (p=.done) && decide (k=0)) by simp,
      List.reverse_nil,List.nil_append] at r
    rw [price,timed_succ]
    exact .read rfl (drain P go k _ r)
  | cons d w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,eval] at r
    rw [price,add_comm,timed_add]
    exact action P go p k d (ih _ _ r)

theorem run (n : ℕ)
    (r : Runs P (go (hit n)) [] n.bits.reverse [] tree) :
    Runs (table P go) (.inl (.read .start)) n.bits [] []
      (timed (price .start 0 n.bits) tree) ∧ price .start 0 n.bits ≤ 4*n.size+2 := by
  refine ⟨scan P go .start 0 n.bits (by simpa [hit] using r),?_⟩
  simpa [Nat.size_eq_bits_len] using bound .start 0 n.bits

end BitRace.NormOrbit.Twin
