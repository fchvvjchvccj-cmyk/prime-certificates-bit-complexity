import BitRace.CompletePrefix

/-! 将任意有限列观察器接入双栈复位帧。可单独往返，也可搭载于其他前向列更新。
    每个时钟步仍只读或写一位，没有单独的控制器跳转费用。 -/

namespace BitRace.Frame.Watch

open EF.Criterion.Sweep Replay

variable {Q S T : Type} {m : ℕ} {u a b : Bits} {tree : Tree}

abbrev Observe (Q : Type) (m : ℕ) := Q → Column m → Q

def plain (f : Observe Q m) : Rule Q m := fun q c => (f q c,c)

theorem plain_walk (f : Observe Q m) (cs : List (Column m)) (q : Q) :
    walk (plain f) q cs = (cs.foldl f q,cs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp [plain,walk,ih]

def watch (g : Rule T m) (f : Observe Q m) : Rule (T × Q) m :=
  fun p c => (( (g p.1 c).1, f p.2 c), (g p.1 c).2)

theorem watched (g : Rule T m) (f : Observe Q m) (cs : List (Column m)) (t : T) (q : Q) :
    walk (watch g f) (t,q) cs = (((walk g t cs).1,cs.foldl f q),(walk g t cs).2) := by
  induction cs generalizing t q with
  | nil => rfl
  | cons c cs ih =>
    simp only [walk,List.foldl_cons,show watch g f (t,q) c = (((g t c).1,f q c),(g t c).2) from rfl,ih]

def loc (go : Q → S) : PC Q m → PC Q m ⊕ S
  | .done v => .inr (go v)
  | r => .inl r

def lift : Cmd S → Cmd (T ⊕ S)
  | .halt v => .halt v
  | .read j => .read (fun o => .inr (j o))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .putB v q => .putB v (.inr q)
  | .getA j => .getA (fun o => .inr (j o))
  | .getB j => .getB (fun o => .inr (j o))

def table (g : Bool → Rule Q m) (go : Q → S) (L : S → Cmd S) : PC Q m ⊕ S → Cmd (PC Q m ⊕ S)
  | .inl r => command g (loc go) r
  | .inr s => lift (L s)

theorem connected (g : Bool → Rule Q m) (go : Q → S) (L : S → Cmd S) :
    Connected (table g go L) g (loc go) := by
  intro r h
  cases r with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem resume (g : Bool → Rule Q m) (go : Q → S) {L : S → Cmd S} {s : S}
    (r : Runs L s u a b tree) : Runs (table g go L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem execute (g : Rule Q m) (go : Q → S) {L : S → Cmd S} (q : Q) (cs : List (Column m))
    (r : Runs L (go (walk g q cs).1) u (stack (walk g q cs).2 a) b tree) :
    Runs (table (act g) go L) (.inl (.enter false q)) u (stack cs a) b
      (timed (EF.Criterion.Sweep.cost m cs.length) tree) := by
  apply both_runs (connected (act g) go L) (q := q)
  simp only [both,walk_back,EF.Criterion.Sweep.flip_flip]
  exact resume _ _ r

theorem observe (f : Observe Q m) (go : Q → S) {L : S → Cmd S} (q : Q)
    (cs : List (Column m)) (r : Runs L (go (cs.foldl f q)) u (stack cs a) b tree) :
    Runs (table (act (plain f)) go L) (.inl (.enter false q)) u (stack cs a) b
      (timed (EF.Criterion.Sweep.cost m cs.length) tree) := by
  apply execute
  rwa [plain_walk]

theorem finite [Fintype Q] [Fintype S] : Nonempty (Fintype (PC Q m ⊕ S)) := ⟨inferInstance⟩

end BitRace.Frame.Watch
