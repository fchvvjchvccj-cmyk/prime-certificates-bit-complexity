import BitRace.Replay.OctantCodec

/-! 命中时读四位并写回三个零和列标记。漏过时读二、三或四位就停机。没有额外的随机输入。 -/
namespace BitRace.Octant
open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

inductive GatePC where
  | enter | one | two | three | push3 | push2 | push1 | mark | stop
  deriving DecidableEq

instance : Fintype GatePC :=
  ⟨{.enter,.one,.two,.three,.push3,.push2,.push1,.mark,.stop}, by intro x; cases x <;> simp⟩

variable {S : Type} {K M : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} {L : S → Cmd S} {q : S}

def lift : Cmd S → Cmd (GatePC ⊕ S)
  | .halt v => .halt v
  | .read j => .read (fun o => .inr (j o))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .putB v q => .putB v (.inr q)
  | .getA j => .getA (fun o => .inr (j o))
  | .getB j => .getB (fun o => .inr (j o))

def next (s : GatePC) : Option Bool → GatePC ⊕ S
  | some false => .inl s
  | _ => .inl .stop

def table (L : S → Cmd S) (q : S) : GatePC ⊕ S → Cmd (GatePC ⊕ S)
  | .inr p => lift (L p)
  | .inl .enter => .getA (fun _ => .inl .one)
  | .inl .one => .getA (next .two)
  | .inl .two => .getA (next .three)
  | .inl .three => .getA (next .push3)
  | .inl .push3 => .putA false (.inl .push2)
  | .inl .push2 => .putA false (.inl .push1)
  | .inl .push1 => .putA false (.inl .mark)
  | .inl .mark => .putA true (.inr q)
  | .inl .stop => .halt false

theorem resume {p : S} {x a b : Bits} {tree : Tree} (r : Runs L p x a b tree) :
    Runs (table L q) (.inr p) x a b tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

def price : Bits → ℕ
  | true :: _ => 2
  | false :: true :: _ => 3
  | _ => 4

theorem price_le (v : Bits) : price v ≤ 4 := by
  unfold price
  split <;> decide

theorem yes {a : Bits} {k : ℕ} {ok : Bool}
    (r : Runs L q [] (true::false::false::false::a) [] (TwoTests.ticks k ok)) :
    Runs (table L q) (.inl .enter) [] (true::false::false::false::a) []
      (TwoTests.ticks (8+k) ok) := by
  rw [Nat.add_comm 8]
  exact .getA rfl (.getA rfl (.getA rfl (.getA rfl
    (.putA rfl (.putA rfl (.putA rfl (.putA rfl (resume r))))))))

theorem no {v a : Bits} (len : v.length = 3) (bad : v ≠ [false,false,false]) :
    Runs (table L q) (.inl .enter) [] (true::(v++a)) [] (TwoTests.ticks (price v) false) := by
  match v with
  | true :: _ => exact .getA rfl (.getA rfl (.halt rfl))
  | false :: true :: _ => exact .getA rfl (.getA rfl (.getA rfl (.halt rfl)))
  | false :: false :: true :: _ =>
      exact .getA rfl (.getA rfl (.getA rfl (.getA rfl (.halt rfl))))
  | [false,false,false] => exact (bad rfl).elim
  | false :: false :: false :: _ :: _ => simp at len
  | [] | [false] | [false,false] => simp at len

/-- 仅要求给出选中余类的执行轨迹。 -/
structure Trial (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K)
    (f : Target K) (M : ℕ) (S : Type) where
  L : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, reached K M n z → pick f n z = true →
    Runs L q [] (stack (Frame.ready e (codec e hk f) (Marked.MontGuard.limbs n.size K)
      n (Marked.base z)) []) [] (TwoTests.ticks (steps n z) (yes n z))

namespace Trial
variable (T : Trial e hk f M S)

def job (large : 16384 ≤ K) (big : 8*K ≤ M) : Job e (codec e hk f) M (GatePC ⊕ S) where
  L := table T.L T.q
  q := .inl .enter
  yes n z := if pick f n z then T.yes n z else false
  steps n z := if pick f n z then 8+T.steps n z else price (view f n z)
  run := by
    intro n z hit
    have hn := (Marked.MontGuard.layout large (big.trans hit.1)).1
    obtain ⟨a,eq⟩ := first e hk f (by omega : 0 < Marked.MontGuard.limbs n.size K) n z
    rw [eq]
    split
    next chosen =>
      have r := T.run n z hit chosen
      rw [eq,(visible f n z).mpr chosen] at r
      rw [(visible f n z).mpr chosen]
      exact Octant.yes r
    next skip =>
      exact no (view_length f n z) (fun h => skip ((visible f n z).mp h))

end Trial
end BitRace.Octant
