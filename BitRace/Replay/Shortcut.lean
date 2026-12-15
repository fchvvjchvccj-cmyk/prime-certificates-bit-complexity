import BitRace.Replay.InputCost

/-! Simulate the first work-stack instruction in finite control. A bit
pushed onto an empty stack is remembered below its physical contents until
it is popped. The input and coin/certificate tapes are unchanged. -/
namespace BitRace.StackSaving

variable {k m : ℕ}
abbrev Label (k : ℕ) := Fin (k+1) × Option (Option Bool × Option Bool)
abbrev Inst (k : ℕ) := Fin 8 × Bool × (Option Bool → Label k)

def pre (q : Fin (k+1)) : Label k := (q, none)
def post (q : Fin (k+1)) (A B : Option Bool) : Label k := (q, some (A,B))

theorem labels (k : ℕ) : ∃ e : Label k ≃ Fin (10 * k + 9 + 1), e (pre 0) = 0 := by
  classical
  let e : Label k ≃ Fin (10 * k + 9 + 1) :=
    Fintype.equivFinOfCardEq (by simp [Label]; omega)
  exact ⟨e.trans (Equiv.swap (e (pre 0)) 0), by simp⟩

/-- Logical stack = physical data followed by an optional bottom bit. -/
def after (Q : Code k) (q : Fin (k+1)) (A B : Option Bool) : Inst k :=
  let i := Q q
  let j := i.2.2
  (i.1, i.2.1, fun v =>
    if i.1.val = 4 ∧ v.isNone then post (j A) none B
    else if i.1.val = 6 ∧ v.isNone then post (j B) A none
    else post (j v) A B)

/-- Before the first stack instruction both stacks are empty. Its successor
is known statically, even for a pop. Use the successor instruction directly. -/
def before (Q : Code k) (q : Fin (k+1)) : Inst k :=
  let i := Q q
  let j := i.2.2
  match i.1.val with
  | 3 => after Q (j none) (some i.2.1) none
  | 4 => after Q (j none) none none
  | 5 => after Q (j none) none (some i.2.1)
  | 6 => after Q (j none) none none
  | _ => (i.1, i.2.1, fun v => pre (j v))

def table (Q : Code k) : Label k → Inst k
  | (q, none) => before Q q
  | (q, some (A,B)) => after Q q A B

def code (e : Label k ≃ Fin (m+1)) (Q : Code k) : Code m :=
  fun i =>
    let ins := table Q (e.symm i)
    (ins.1, ins.2.1, fun v => e (ins.2.2 v))

variable (e : Label k ≃ Fin (m+1)) (Q : Code k)

theorem at_label (q : Label k) :
    code e Q (e q) = ((table Q q).1, (table Q q).2.1, fun v => e ((table Q q).2.2 v)) := by
  simp [code]

theorem inline_step {p q : Fin (k+1)} {A B : Option Bool}
    (h : before Q p = after Q q A B) (mode : Bool) (x y a b o : Bits) (t : ℕ) :
    loop (code e Q) mode t (e (pre p)) x y a b o =
      loop (code e Q) mode t (e (post q A B)) x y a b o := by
  cases t with
  | zero => rfl
  | succ t =>
    have he : code e Q (e (pre p)) = code e Q (e (post q A B)) := by
      rw [at_label, at_label]
      simp only [pre, post, table, h]
    rw [loop_step, loop_step, he]

theorem post_exact (mode : Bool) (t : ℕ) (q : Fin (k+1)) (x y a b o : Bits)
    (A B : Option Bool) :
    loop (code e Q) mode t (e (post q A B)) x y a b o =
      loop Q mode t q x y (a ++ A.toList) (b ++ B.toList) o := by
  induction t generalizing q x y a b o A B with
  | zero => rfl
  | succ t ih =>
    obtain ⟨op, bit, j, he⟩ : ∃ op bit j, Q q = (op,bit,j) := ⟨_,_,_,rfl⟩
    rw [loop_step, loop_step, at_label, post, table, after, he]
    fin_cases op
    · rfl
    · exact ih _ _ _ _ _ _ _ _
    · by_cases h : (mode && y.isEmpty) = true
      · simp only [h, ↓reduceIte]
      · simp only [h]
        exact ih _ _ _ _ _ _ _ _
    · exact ih _ _ _ (bit :: a) _ _ _ _
    · cases a with
      | nil =>
        cases A <;> exact ih _ _ _ [] _ _ none _
      | cons v vs => exact ih _ _ _ vs _ _ _ _
    · exact ih _ _ _ _ (bit :: b) _ _ _
    · cases b with
      | nil =>
        cases B <;> exact ih _ _ _ _ [] _ _ none
      | cons v vs => exact ih _ _ _ _ vs _ _ _
    · exact ih _ _ _ _ _ _ _ _

end BitRace.StackSaving
