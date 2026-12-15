import BitRace.Replay.MirrorClock

/-! 对输入位流增加一个有限自动机。只有整数读指令推进自动机。
    可以在读到末尾或进入清空状态后分派，与实际运行逐指令等时。 -/

namespace BitRace.Replay.Mirror

open PlusTrace.Route

namespace Monitor

variable {S R : Type} {M : R → S → Cmd S} {r v : R} {s : S} {x a b : Bits} {t : Tree}

def update (δ : R → Bool → R) (r : R) (bit : Option Bool) : R :=
  match bit with
  | none => r
  | some d => δ r d

def lift (δ : R → Bool → R) (r : R) : Cmd S → Cmd (R × S)
  | .halt y => .halt y
  | .read j => .read fun d => (update δ r d,j d)
  | .toss j => .toss fun d => (r,j d)
  | .putA y s => .putA y (r,s)
  | .getA j => .getA fun d => (r,j d)
  | .putB y s => .putB y (r,s)
  | .getB j => .getB fun d => (r,j d)

def watch (δ : R → Bool → R) (M : R → S → Cmd S) (p : R × S) :=
  lift δ p.1 (M p.1 p.2)

/-- 输入未尽之时，有限控制的预期终值不影响当前操作及其后继。
    只有读到整数尾部的后继地址可以不同。 -/
def Closed (P : S → Prop) (d : Option Bool) (c : Cmd S) (w : Cmd S) : Prop :=
  match c with
  | .halt _ => w = c
  | .read j => ∃ k, w = .read k ∧ k d = j d ∧ P (j d)
  | .toss j => w = c ∧ ∀ i, P (j i)
  | .putA _ y | .putB _ y => w = c ∧ P y
  | .getA j | .getB j => w = c ∧ ∀ i, P (j i)

def Valid (P : S → Prop) (M : R → S → Cmd S) :=
  ∀ s, P s → ∀ a z d, Closed P (some d) (M a s) (M z s)

theorem Closed.weaken {P Q : S → Prop} {d : Option Bool} {c w : Cmd S}
    (h : Closed P d c w) (weak : ∀ y, P y → Q y) : Closed Q d c w := by
  cases c <;> simp only [Closed] at h ⊢ <;> aesop

theorem current {P : S → Prop} {δ : R → Bool → R} (valid : Valid P M)
    (active : x = [] ∨ P s) (he : x.foldl δ r = v) :
    Closed (fun y => x = [] ∨ P y) x.head? (M v s) (M r s) := by
  cases x with
  | nil =>
    simp only [List.foldl_nil] at he
    subst v
    cases M r s <;> simp [Closed]
  | cons d xs => exact (valid s (active.resolve_left (by simp)) v r d).weaken (fun _ h => .inr h)

theorem runs {P : S → Prop} {δ : R → Bool → R} (valid : Valid P M)
    (h : Runs (M v) s x a b t) (active : x = [] ∨ P s) (he : x.foldl δ r = v) :
    Runs (watch δ M) (r,s) x a b t := by
  induction h generalizing r with
  | halt h =>
    have l := current valid active he
    rw [h] at l
    exact .halt (by simp only [watch,lift,show M _ _ = .halt _ from l])
  | @read s x a b j t h _ ih =>
    have l := current valid active he
    rw [h] at l
    obtain ⟨k,hk,eq,go⟩ := l
    have next := ih (r := update δ r x.head?) (go.imp_left (fun e => by rw [e]; rfl)) (by cases x <;> exact he)
    rw [← eq] at next
    exact .read (by simp only [watch,hk,lift];rfl) next
  | toss h _ _ left right =>
    have l := current valid active he
    rw [h] at l
    exact .toss (by simp only [watch,l.1,lift];rfl) (left (l.2 _) he) (right (l.2 _) he)
  | putA h _ ih =>
    have l := current valid active he
    rw [h] at l
    exact .putA (by simp only [watch,l.1,lift]) (ih l.2 he)
  | putB h _ ih =>
    have l := current valid active he
    rw [h] at l
    exact .putB (by simp only [watch,l.1,lift]) (ih l.2 he)
  | getA h _ ih =>
    have l := current valid active he
    rw [h] at l
    exact .getA (by simp only [watch,l.1,lift];rfl) (ih (l.2 _) he)
  | getB h _ ih =>
    have l := current valid active he
    rw [h] at l
    exact .getB (by simp only [watch,l.1,lift];rfl) (ih (l.2 _) he)

variable {K : ℕ} [NeZero K]

def inside (s : Control K S) : Prop := s ≠ .inr (.inl .drain)

theorem panel_valid (M : S → Cmd S) (q : R → Bool → S) :
    Valid (inside (K := K)) (fun r => panel M (q r)) := by
  intro s hs v r d
  rcases s with s|s|s
  · cases s <;> simp [panel,Closed,inside] <;> split <;> simp
  · cases s <;> simp [panel,table,includeCmd,Closed,inside] at hs ⊢ <;>
      first | (intro i;cases i <;> simp) | split <;> simp_all
  · simp only [panel,table]
    cases M s <;> simp [liftCmd,includeCmd,Closed,inside]

end Monitor

end BitRace.Replay.Mirror
