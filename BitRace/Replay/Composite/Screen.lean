import BitRace.ReplayRace

namespace BitRace.Replay.Composite.Screen

variable {m : ℕ} [NeZero m]

/-- 固定模数的余数、当前位权、截断的已读长度。 -/
abbrev Reg (m : ℕ) := ZMod m × ZMod m × Fin (m.size + 2)

def step (q : Reg m) (d : Bool) : Reg m :=
  (q.1 + (if d then q.2.1 else 0), 2*q.2.1,
    ⟨min (q.2.2.val+1) (m.size+1), by omega⟩)

def init (m : ℕ) [NeZero m] : Reg m := (1,2,⟨1, by omega⟩)

def stop (q : Reg m) : Bool :=
  decide (q.2.2.val = 1 ∨ (m.size < q.2.2.val ∧ ¬ Nat.Coprime q.1.val m))

def Block (m n : ℕ) : Prop := n = 1 ∨ (m.size < n.size ∧ ¬ Nat.Coprime n m)
instance (m n : ℕ) : Decidable (Block m n) := by unfold Block; infer_instance

theorem safe {n : ℕ} (hn : n.Prime) : ¬ Block m n := by
  rintro (rfl|⟨hl,hc⟩)
  · exact hn.ne_one rfl
  have hlt : m < n := lt_of_lt_of_le (Nat.size_le.mp (le_refl m.size)) (Nat.lt_size.mp hl)
  exact hc (hn.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hlt))

omit [NeZero m] in
theorem scan_value (n : ℕ) (q : Reg m) :
    (n.bits.foldl step q).1 = q.1+q.2.1*n ∧
    (n.bits.foldl step q).2.2.val = min (q.2.2.val+n.bits.length) (m.size+1) := by
  induction n using Nat.binaryRec' generalizing q with
  | zero =>
    simp only [Nat.zero_bits, List.foldl_nil, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨trivial, (min_eq_left (by have := q.2.2.isLt; omega)).symm⟩
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h, List.foldl_cons, List.length_cons,
      (ih (step q d)).1, (ih (step q d)).2]
    constructor
    · cases d <;> simp [step,Nat.bit] <;> ring
    · simp only [step]; omega

theorem stop_iff {n : ℕ} (ho : n % 2 = 1) :
    stop (n.bits.tail.foldl step (init m)) = true ↔ Block m n := by
  have hb := OddPlan.odd_bits ho
  have hl := Nat.size_eq_bits_len n
  rw [hb,List.length_cons] at hl
  rw [hb, List.tail_cons, stop, (scan_value _ _).1, (scan_value _ _).2]
  have he : (init m).1 + (init m).2.1 * ↑(n/2) = (n : ZMod m) := by
    have eq : 1+2*(n/2) = n := by omega
    simpa [init] using congrArg (Nat.cast : ℕ → ZMod m) eq
  have hc : Nat.Coprime (n % m) m ↔ Nat.Coprime n m := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  rw [he, ZMod.val_natCast, decide_eq_true_eq, hc]
  have h₀ : n.size ≤ 1 ↔ n < 2 := Nat.size_le
  have : 0 < m.size := Nat.lt_size.mpr (by rw [pow_zero]; exact NeZero.pos m)
  simp only [init, Block]
  omega

/-- 允许多个固定状态的筛选共享同一次读取与压栈。 -/
structure Filter (Q : Type) where
  start : Q
  update : Q → Bool → Q
  test : Q → Bool
  sound : ∀ n : ℕ, n.Prime → n % 2 = 1 → test (n.bits.tail.foldl update start) ≠ true

variable {Q S : Type} {W : Filter Q}

def Filter.blocks (W : Filter Q) (n : ℕ) : Prop :=
  W.test (n.bits.tail.foldl W.update W.start) = true

instance (W : Filter Q) (n : ℕ) : Decidable (W.blocks n) := by
  unfold Filter.blocks; infer_instance

theorem Filter.safe (W : Filter Q) {n : ℕ} (hp : n.Prime) (ho : n % 2 = 1) :
    ¬ W.blocks n := W.sound n hp ho

def wheel (m : ℕ) [NeZero m] : Filter (Reg m) :=
  ⟨init m,step,stop,fun _ hp ho h => safe hp ((stop_iff ho).mp h)⟩

theorem wheel_iff {n : ℕ} (ho : n % 2 = 1) : (wheel m).blocks n ↔ Block m n :=
  stop_iff ho

variable {R : Type}

def joinStep (U : Filter Q) (V : Filter R) (s : Q × R) (b : Bool) :=
  (U.update s.1 b,V.update s.2 b)

theorem join_fold (U : Filter Q) (V : Filter R) (xs : Bits) (a : Q) (b : R) :
    xs.foldl (joinStep U V) (a,b) = (xs.foldl U.update a, xs.foldl V.update b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons d xs ih => exact ih _ _

def join (U : Filter Q) (V : Filter R) : Filter (Q × R) where
  start := (U.start,V.start)
  update := joinStep U V
  test s := U.test s.1 || V.test s.2
  sound n hp ho := by
    rw [join_fold]
    simp [U.sound n hp ho,V.sound n hp ho]

theorem join_iff (U : Filter Q) (V : Filter R) (n : ℕ) :
    (join U V).blocks n ↔ U.blocks n ∨ V.blocks n := by
  simp [Filter.blocks,join,join_fold]


/-- 后端收到完整的高位在前的尾串，整数带已耗尽。 -/
structure Backend (W : Filter Q) (S : Type) where
  K : S → Cmd S
  start : S
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n % 2 = 1 → ¬ W.blocks n →
    Runs K start [] n.bits.tail.reverse [] (tree n)

abbrev State (Q : Type) (S : Type) := S ⊕ (Q ⊕ ((Bool × Q) ⊕ Unit))

def lift : Cmd S → Cmd (State Q S)
  | .halt ok => .halt ok
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v q => .putA v (.inl q)
  | .getA j => .getA (fun v => .inl (j v))
  | .putB v q => .putB v (.inl q)
  | .getB j => .getB (fun v => .inl (j v))

variable (B : Backend W S)

def control : State Q S → Cmd (State Q S)
  | .inl s => lift (B.K s)
  | .inr (.inl q) => .read fun
    | none => if W.test q then .inr (.inr (.inr ())) else .inl B.start
    | some d => .inr (.inr (.inl (d,W.update q d)))
  | .inr (.inr (.inl (d,q))) => .putA d (.inr (.inl q))
  | .inr (.inr (.inr _)) => .halt false

theorem lifted {s : S} {x a b : Bits} {t : Tree} (h : Runs B.K s x a b t) :
    Runs (control B) (.inl s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [control, h]; rfl)
  | read h _ ih => exact .read (by rw [control, h]; rfl) ih
  | toss h _ _ ihl ihr => exact .toss (by rw [control, h]; rfl) ihl ihr
  | putA h _ ih => exact .putA (by rw [control, h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [control, h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [control, h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [control, h]; rfl) ih

def load : Bits → Tree → Tree
  | [],t => .tick t
  | _::ds,t => .tick (.tick (load ds t))

theorem read_all (x a : Bits) (q : Q) (t : Tree)
    (h : W.test (x.foldl W.update q) ≠ true → Runs B.K B.start [] (x.reverse ++ a) [] t) :
    Runs (control B) (.inr (.inl q)) x a []
      (load x (if W.test (x.foldl W.update q) then .halt false else t)) := by
  induction x generalizing a q with
  | nil =>
    simp only [load,List.foldl_nil]
    refine .read rfl ?_
    simp only [List.head?_nil,List.tail_nil]
    by_cases hh : W.test q = true
    · simp only [hh, ↓reduceIte]
      exact .halt rfl
    · simp only [hh]
      exact lifted B (by simpa using h hh)
  | cons d x ih =>
    refine .read rfl (.putA rfl ?_)
    exact ih (d::a) (W.update q d) (fun hh => by simpa using h hh)

def plan : OddPlan (State Q S) where
  K := control B
  start := .inr (.inl (W.start))
  tree n := load n.bits.tail (if W.blocks n then .halt false else B.tree n)
  runs n ho := by
    exact read_all B _ [] _ _ (fun hh => by
      simpa using B.runs n ho hh)

theorem load_cost (x : Bits) (t : Tree) (c : Bits) (R : ℚ) :
    (load x t).time c = t.time c + 2*x.length+1 ∧
    (load x t).accept c = t.accept c ∧
    (load x t).credit R = t.credit R - (2*x.length+1 : ℚ) := by
  induction x with
  | nil => simp [load,Tree.time,Tree.accept,Tree.credit]
  | cons d x ih =>
    simp only [load,Tree.time,Tree.accept,Tree.credit,ih.1,ih.2.1,ih.2.2,List.length_cons]
    push_cast
    exact ⟨by omega,trivial,by ring⟩

variable {k : ℕ} (e : Addr (State Q S ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem clock {n : ℕ} (ho : n % 2 = 1) (c : Bits) :
    ((plan B).plan.machine e).v n c =
      2*n.size+1 + (if W.blocks n then 1 else (B.tree n).time c) := by
  change ((plan B).wrapped n).time c + 1 = _
  rw [OddPlan.wrapped, ite_eq_left ho, Tree.time]
  change (load n.bits.tail _).time c + 1 + 1 = _
  rw [(load_cost _ _ _ 0).1,List.length_tail,Nat.size_eq_bits_len]
  have hpos : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
  by_cases hh : W.blocks n <;> simp only [hh, ↓reduceIte,Tree.time] <;> omega

theorem blocked {n : ℕ} (ho : n % 2 = 1) (h : W.blocks n) (c : Bits) :
    ((plan B).plan.machine e).ans n c = (false,[]) ∧
    ((plan B).plan.machine e).v n c = 2*n.size+2 := by
  refine ⟨?_, by rw [clock B e ho, ite_eq_left h]⟩
  change (((plan B).wrapped n).accept c, []) = _
  rw [OddPlan.wrapped, ite_eq_left ho, Tree.accept]
  simp [plan,h,(load_cost _ _ _ 0).2.1,Tree.accept]

theorem prime_path {n : ℕ} (hp : n.Prime) (ho : n % 2 = 1) (c : Bits) (R : ℚ) :
    ((plan B).wrapped n).accept c = (B.tree n).accept c ∧
    ((plan B).wrapped n).credit R = (B.tree n).credit R - 2*n.size := by
  rw [OddPlan.wrapped, ite_eq_left ho, Tree.accept, Tree.credit]
  simp only [plan, ite_eq_right (W.safe hp ho), (load_cost _ _ c R).2.1, (load_cost _ _ c R).2.2,
    List.length_tail, Nat.size_eq_bits_len]
  have h : 1 ≤ n.size := Nat.lt_size.mpr (by rw [pow_zero]; exact hp.pos)
  rw [Nat.cast_sub h]
  push_cast
  exact ⟨trivial, by ring⟩

/-- 只给漏筛合数的完整叶计时，就能覆盖截断及任意追加的证书。 -/
theorem all_nonprimes {b₀ : ℕ} (hb : 65 ≤ b₀)
    (h : ∀ n : ℕ, n % 2 = 1 → b₀ ≤ n.size → ¬ n.Prime → ¬ W.blocks n →
      ∀ z ∈ (B.tree n).leaves, 2*n.size + (B.tree n).ticks z + z.length + 2 < CM.V n.size) :
    AllNonprimes ((plan B).plan.machine e) := by
  refine ⟨b₀, ?_⟩
  rintro b hl n hn rfl c
  have hs := hb.trans hl
  have large : 2*n.size+2 < CM.V n.size := by
    rw [CM.V_step (by omega)]
    have : 4 ≤ CM.q n.size - 1 := by unfold CM.q; omega
    nlinarith
  by_cases ho : n % 2 = 1
  · rw [clock B e ho]
    split
    · omega
    · obtain ⟨z,hz,hc⟩ := (B.tree n).dominated c
      have := h n ho hl hn (by assumption) z hz
      rw [Tree.time_ticks hz] at hc
      omega
  · have he := ((plan B).even_limit (n := n) (by omega)
      (fun eq => hn (eq.symm ▸ Nat.prime_two)) c).2
    change ((plan B).wrapped n).time c + 1 < _
    omega

end BitRace.Replay.Composite.Screen
