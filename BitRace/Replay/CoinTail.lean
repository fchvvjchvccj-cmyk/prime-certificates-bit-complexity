import BitRace.TernaryRace

/-! The sampler starts from the restored integer. It needs no
size calculation and no second read of the integer. -/
namespace BitRace.Replay.Composite.Ternary.Coin
open EF.Criterion.Sweep
variable {S : Type} {u a v : Bits} {tree : Tree} {L : S → Cmd S} {n : ℕ}

inductive Start where
  | toss
  | first (b : Bool)
  | second (b : Bool)
  | third (b : Bool)
  | fourth (b : Bool)
  | last
  deriving Fintype

def table (q : S) (L : S → Cmd S) : Start ⊕ S → Cmd (Start ⊕ S)
  | .inl .toss => .toss (fun b => .inl (.first b))
  | .inl (.first b) => .putB true (.inl (.second b))
  | .inl (.second b) => .putB true (.inl (.third b))
  | .inl (.third b) => .putB false (.inl (.fourth b))
  | .inl (.fourth b) => .putB b (.inl .last)
  | .inl .last => .putB true (.inr q)
  | .inr s => Frame.Watch.lift (L s)

theorem keeps (q : S) {s : S} (r : Runs L s u a v tree) :
    Runs (table q L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem bits (b : Bool) : (Marked.base [b]).bits.reverse=[true,b,false,true,true] := by
  cases b <;> decide +kernel

theorem word {q : S} (b : Bool)
    (r : Runs L q [] a (Marked.base [b]).bits.reverse tree) :
    Runs (table q L) (.inl (.first b)) [] a [] (timed 5 tree) := by
  rw [bits] at r
  exact .putB rfl (.putB rfl (.putB rfl (.putB rfl (.putB rfl (keeps q r)))))

def fork (work : Bits → ℕ) (answer : Bits → Bool) :=
  Tree.fork (timed 5 (TwoTests.ticks (work [false]) (answer [false])))
    (timed 5 (TwoTests.ticks (work [true]) (answer [true])))

def make {q : S} {work : ℕ → Bits → ℕ} {answer : ℕ → Bits → Bool}
    (r : ∀ n : ℕ, ∀ b : Bool, Runs L q [] n.bits.reverse (Marked.base [b]).bits.reverse
      (TwoTests.ticks (work n [b]) (answer n [b]))) : Tail (Start ⊕ S) where
  P := table q L
  q := .inl .toss
  tree n := fork (work n) (answer n)
  run n _ _ := .toss rfl (word false (r n false)) (word true (r n true))

variable {work : Bits → ℕ} {answer : Bits → Bool}

theorem right (z : Bits) :
    (fork work answer).accept z=true ↔ ∃ b : Bool, z=[b] ∧ answer [b]=true := by
  cases z with
  | nil => simp [fork,Tree.accept]
  | cons b z =>
    cases b <;> cases z <;> simp [fork,Tree.accept,accept_ticks]

theorem time (b : Bool) (z : Bits) :
    (fork work answer).time (b::z) = work [b]+7 := by
  cases b <;> simp [fork,Tree.time,timed_time]

theorem upper (r : ℕ) (bound : ∀ b : Bool, work [b] ≤ r) (z : Bits) :
    (fork work answer).time z ≤ r+7 := by
  cases z with
  | nil => simp [fork,Tree.time]
  | cons b z => rw [time];have := bound b;omega

theorem money (R : ℚ) (m : ℕ) (b : Bool) :
    Tree.credit R (TwoTests.ticks m b) = (if b then R else 0) - (m:ℚ) - 1 := by
  induction m with
  | zero => simp [Tree.credit,TwoTests.ticks]
  | succ m ih =>
    rw [TwoTests.ticks,Tree.credit,ih,Nat.cast_succ]
    ring

theorem toll (R : ℚ) :
    2*Tree.credit R (fork work answer) =
      ((if answer [false] then R else 0) - work [false])+
      ((if answer [true] then R else 0) - work [true])-16 := by
  rw [fork,Tree.credit,timed_credit,timed_credit,money,money]
  push_cast
  ring

end BitRace.Replay.Composite.Ternary.Coin


/-! Exact prime profit and fallback bounds. The raw reader
owns the whole input cost. Only the three-term case can add
base-729 scans. -/
namespace BitRace.Replay.Composite.Ternary.Coin
open Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M n p b j : ℕ} {w : Bits → ℕ} {ans : Bits → Bool}

def cap (b : ℕ) := 16*b^2/25
def base (K b : ℕ) := Engine.pack K b (Sample.width 0 b)
def allowance (K b j : ℕ) := label b j+9+base K b

theorem budget (hk : 16384 ≤ K) (hb : 8*K ≤ b) (hi : j ≤ rounds b) :
    2*allowance K b j + cap b < CM.V b := by
  have initial := (Sample.saved (by decide : 0≤32) hk hb).2
  have add := full_budget (by omega : 131072 ≤ b) hi
  have room := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  unfold Sample.generated Sample.common at initial
  unfold cap allowance base
  omega

theorem profit {L H b T : ℕ}
    (room : 2*(L+9+H)+T < CM.U b)
    (yes : ∃ d : Bool, ans [d]=true)
    (price : ∀ d : Bool, w [d] ≤ H + if ans [d] then T else 0) :
    (L+1:ℕ) < Tree.credit (CM.U b) (fork w ans) := by
  have good : (2:ℚ)*(L+9+H)+T < CM.U b := by exact_mod_cast room
  have a : (w [false]:ℚ) ≤ H + if ans [false] then (T:ℚ) else 0 := by
    have h := price false
    split <;> rename_i e
    · rw [ite_eq_left e] at h;exact_mod_cast h
    · rw [ite_eq_right e] at h;exact_mod_cast h
  have c : (w [true]:ℚ) ≤ H + if ans [true] then (T:ℚ) else 0 := by
    have h := price true
    split <;> rename_i e
    · rw [ite_eq_left e] at h;exact_mod_cast h
    · rw [ite_eq_right e] at h;exact_mod_cast h
  have amount := toll (work:=w) (answer:=ans) (CM.U b)
  push_cast
  cases u : ans [false] <;> cases v : ans [true] <;>
    simp only [u,v,Bool.false_eq_true,ite_false,ite_true] at a c amount
  · obtain ⟨d,h⟩ := yes
    cases d <;> simp [u,v] at h
  all_goals linarith [Nat.cast_nonneg (α:=ℚ) L,Nat.cast_nonneg (α:=ℚ) H]

theorem ordinary_price :
    allowance 16384 131072 0=157274050 ∧ allowance 16384 131073 2=161468380 := by
  decide +kernel

end BitRace.Replay.Composite.Ternary.Coin
