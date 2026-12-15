import BitRace.FrameGuard

/-! A finite lookup handles the entire bounded prefix of the language.
All even large inputs are rejected before any modular arithmetic. -/
namespace BitRace.Dispatch
open BitRace.Frame Replay EF.Criterion.Sweep EF.Criterion.Mont

abbrev History (M : ℕ) := Buffer M ⊕ Bool

def classify (M : ℕ) (ds : Bits) : History M :=
  if h : ds.length < M then .inl ⟨ds,h.le⟩ else .inr (ds.head?.getD false)

def step {M : ℕ} : History M → Bool → History M
  | .inl ds,v => classify M (v::ds.val)
  | .inr _,v => .inr v

theorem step_eq (M : ℕ) (ds : Bits) (v : Bool) :
    step (classify M ds) v = classify M (v::ds) := by
  by_cases h : ds.length < M
  · rw [classify,dite_eq_left h];rfl
  · rw [classify,dite_eq_right h,step,classify,dite_eq_right (by simp;omega)]
    rfl

theorem parity (ds : Bits) : ds.head?.getD false = true ↔ Odd (val ds) := by
  cases ds with
  | nil => simp [val,StackSaving.prepend]
  | cons v ds =>
    rw [val_cons,Nat.odd_iff]
    cases v <;> simp

noncomputable section
inductive PC (M : ℕ) where
  | boot
  | pull (v : History M)
  | save (v : History M) (w : Bool)
  | mark (v : History M)
  | flag
  | take
  | write (w : Bool)
  | done (ok : Bool)
  deriving Fintype
end

variable {M : ℕ} {S : Type}

def jump : History M → PC M
  | .inl ds => .done (decide (val ds.val).Prime)
  | .inr odd => if odd then .flag else .done false

def lift : Cmd S → Cmd (PC M ⊕ S)
  | .halt v => .halt v
  | .read j => .read (fun o => .inr (j o))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .putB v q => .putB v (.inr q)
  | .getA j => .getA (fun o => .inr (j o))
  | .getB j => .getB (fun o => .inr (j o))

def table (M : ℕ) (L : S → Cmd S) (q : S) : PC M ⊕ S → Cmd (PC M ⊕ S)
  | .inl .boot => .putB false (.inl (.pull (classify M [])))
  | .inl (.pull v) => .getA (fun b => match b with
      | none => .inl (jump v)
      | some w => .inl (.save (step v w) w))
  | .inl (.save v w) => .putB w (.inl (.mark v))
  | .inl (.mark v) => .putB true (.inl (.pull v))
  | .inl .flag => .getB (fun w => if w.getD false then .inl .take else .inr q)
  | .inl .take => .getB (fun w => .inl (.write (w.getD false)))
  | .inl (.write w) => .putA w (.inl .flag)
  | .inl (.done v) => .halt v
  | .inr s => lift (L s)

variable (M : ℕ) (L : S → Cmd S) (q : S) {x a b : Bits} {t : Tree}

theorem resume {s : S} (r : Runs L s x a b t) :
    Runs (table M L q) (.inr s) x a b t := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem restore (ds : Bits) (r : Runs L q x (ds.reverse++a) b t) :
    Runs (table M L q) (.inl .flag) x a (tape ds b) (timed (3*ds.length+1) t) := by
  induction ds generalizing a with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at r
    rw [tape,List.length_nil,mul_zero,timed_succ]
    exact .getB rfl (resume M L q r)
  | cons w ds ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [tape,List.length_cons,show 3*(ds.length+1)+1 = 3*ds.length+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ]
    exact .getB rfl (.getB rfl (.putA rfl (ih r)))

theorem forward (ds pre : Bits)
    (r : Runs (table M L q) (.inl (jump (classify M (ds++pre)))) x [] (tagged ds b) t) :
    Runs (table M L q) (.inl (.pull (classify M pre))) x ds.reverse b
      (timed (3*ds.length+1) t) := by
  induction ds using List.reverseRecOn generalizing pre b with
  | nil =>
    rw [List.reverse_nil,List.length_nil,mul_zero,timed_succ]
    exact .getA rfl r
  | append_singleton ds v ih =>
    have tp (w : Bits) : tagged (w++[v]) b = tagged w (true::v::b) := by
      induction w with
      | nil => rfl
      | cons a l r => simp [tagged,r]
    rw [tp,List.append_assoc,List.singleton_append] at r
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.length_append,
      List.length_singleton,show 3*(ds.length+1)+1 = 3*ds.length+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ]
    refine .getA rfl (.putB rfl (.putB rfl ?_))
    change Runs (table M L q) (.inl (.pull (step (classify M pre) v))) x ds.reverse
      (true::v::b) (timed (3*ds.length+1) t)
    rw [step_eq]
    exact ih _ r

end BitRace.Dispatch


namespace BitRace.Dispatch
open BitRace.Frame Replay EF.Criterion.Sweep EF.Criterion.Mont

variable {M : ℕ} {S : Type} (L : S → Cmd S) (q : S) {n : ℕ} {x b : Bits} {t : Tree}

/-- On every large odd input the two original stacks are restored. -/
theorem live (big : M ≤ n.size) (odd : Odd n)
    (r : Runs L q x n.bits.reverse b t) :
    Runs (table M L q) (.inl .boot) x n.bits.reverse b (timed (6*n.size+3) t) := by
  have head : n.bits.head?.getD false = true := (parity _).mpr (by rwa [decode_bits])
  have note : jump (classify M n.bits) = .flag := by
    rw [classify,dite_eq_right (show ¬ n.bits.length < M by rw [Nat.size_eq_bits_len];omega),
      jump,head,ite_eq_left rfl]
  have pass := restore M L q n.bits (a := []) (by simpa using r)
  have after : Runs (table M L q) (.inl (jump (classify M (n.bits++[])))) x []
      (tagged n.bits (false::b)) (timed (3*n.bits.length+1) t) := by
    rw [List.append_nil,note,tagged_tape]
    exact pass
  have copied := forward M L q n.bits [] after
  rw [show 6*n.size+3 = (3*n.bits.length+1+(3*n.bits.length+1))+1 by
      rw [Nat.size_eq_bits_len];omega,timed_succ,timed_add]
  exact .putB rfl copied

theorem stop (ans : Bool) (h : jump (classify M n.bits) = .done ans) :
    Runs (table M L q) (.inl .boot) x n.bits.reverse b
      (timed (3*n.size+2) (.halt ans)) := by
  have endrun : Runs (table M L q) (.inl (jump (classify M (n.bits++[])))) x []
      (tagged n.bits (false::b)) (.halt ans) := by
    rw [List.append_nil,h]
    exact .halt rfl
  rw [show 3*n.size+2=(3*n.bits.length+1)+1 by rw [Nat.size_eq_bits_len],timed_succ]
  exact .putB rfl (forward M L q n.bits [] endrun)

theorem small (hs : n.size < M) :
    Runs (table M L q) (.inl .boot) x n.bits.reverse b
      (timed (3*n.size+2) (.halt (decide n.Prime))) := by
  apply stop L q
  rw [classify,dite_eq_left (by rwa [Nat.size_eq_bits_len] : n.bits.length < M),jump]
  simp [decode_bits]

theorem even (hs : M ≤ n.size) (he : ¬ Odd n) :
    Runs (table M L q) (.inl .boot) x n.bits.reverse b
      (timed (3*n.size+2) (.halt false)) := by
  have head : n.bits.head?.getD false ≠ true := fun h => he (by
    have hh := (parity _).mp h
    rwa [decode_bits] at hh)
  apply stop L q
  rw [classify,dite_eq_right (show ¬ n.bits.length < M by rw [Nat.size_eq_bits_len];omega),
    jump,ite_eq_right head]

end BitRace.Dispatch
