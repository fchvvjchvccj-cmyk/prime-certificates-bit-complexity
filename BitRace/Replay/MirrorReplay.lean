import BitRace.Replay.MirrorGate

/-! 复用后继分流的一位重放口径。工作量 W 只对过筛输入要求真实的后端轨迹。
    若以后改用短字抽样，需另换选择树，不能沿用本文件的一位公式。 -/

namespace BitRace.Replay.Mirror

open TwoTests

structure Backend (S : Type) where
  code : S → Cmd S
  entry : ℕ → Bool → S
  W : ℕ → ℕ
  trace : ∀ n : ℕ, verdict n = none →
    Runs code (entry (n%120) (long n.bits)) [] n.bits.reverse [] (ticks (W n) (both n))

namespace Backend

variable {S : Type} (B : Backend S) {K : ℕ} [NeZero K]

def spent (K n : ℕ) := clock K n.bits + work B.W n

def tree (K n : ℕ) : Tree :=
  let t := ticks (B.spent K n) (both n)
  .fork t t

def plan (hk : 5 ≤ K) : Plan (Memory × Control K (Bool ⊕ S)) where
  K := kernel K B.code B.entry
  start := (init,.inl .start)
  tree := B.tree K
  runs n := by
    have h := execute hk (B.trace n)
    exact .toss rfl h h

omit [NeZero K] in
theorem empty (n : ℕ) : (B.tree K n).time [] + 1 = 2 ∧ (B.tree K n).accept [] = false :=
  ⟨rfl,rfl⟩

omit [NeZero K] in
theorem accept (n : ℕ) (c : Bits) :
    (B.tree K n).accept c = true ↔ n.Prime ∧ c.length = 1 := by
  cases c with
  | nil => simp [tree,Tree.accept]
  | cons d z => cases d <;> simp [tree,Tree.accept,both_iff]

omit [NeZero K] in
theorem full (n : ℕ) (d : Bool) (z : Bits) :
    (B.tree K n).time (d :: z) + 1 = B.spent K n + 3 ∧
    (B.tree K n).cost [d] = B.spent K n + 3 := by
  cases d <;> simp [tree,Tree.time,Tree.cost]

omit [NeZero K] in
theorem valid : Valid (B.tree K) := by
  constructor
  · intro n hp
    exact ⟨[false], (B.accept n _).mpr ⟨hp,rfl⟩⟩
  · intro n z h
    obtain ⟨hp,hl⟩ := (B.accept n z).mp h
    exact ⟨hp,by omega,by unfold budget;omega⟩

omit [NeZero K] in
theorem mass {p : ℕ} (hp : p.Prime) :
    (B.tree K p).mass = 1 ∧ (B.tree K p).failed = 0 := by
  have he := (both_iff p).mpr hp
  unfold Tree.mass Tree.failed Tree.bad Tree.good
  rw [Finset.sum_filter,Finset.sum_filter]
  norm_num [tree,Tree.leaves,Tree.accept,he,weight]

omit [NeZero K] in
theorem verify (b : ℕ) : VerifyAll (B.tree K) b ↔
    ∀ n : ℕ, n.size = b → B.spent K n + 3 < CM.V b := by
  constructor
  · intro h n hn
    exact ((B.full (K := K) n false []).1.symm.trans_lt
      (h n hn [false] (by simp [tree,Tree.leaves])))
  · intro h n hn z hz
    cases z with
    | nil => simp [tree,Tree.leaves] at hz
    | cons d w => exact (B.full n d w).1.trans_lt (h n hn)

omit [NeZero K] in
theorem generate {p b : ℕ} (hp : p.Prime) :
    (B.tree K p).Pays b ↔ B.spent K p + 3 < CM.U b := by
  rw [Tree.Pays,(B.mass hp).1,mul_one]
  have hl : (B.tree K p).leaves = {[false],[true]} := by simp [tree,Tree.leaves]
  rw [hl]
  simp only [Finset.sum_insert (by simp : [false] ∉ ({[true]} : Finset Bits)),
    Finset.sum_singleton,(B.full (K := K) p false []).2,(B.full (K := K) p true []).2]
  have hh (a : Bool) : weight [a] = 1/2 := by norm_num [weight]
  rw [hh,hh,← add_mul,show (1:ℚ)/2+1/2=1 by norm_num,one_mul,Nat.cast_lt]

theorem frozen [Fintype S] (hk : 5 ≤ K) {m : ℕ}
    (limit : ∀ n : ℕ, m ≤ n.size → B.spent K n + 3 < CM.V n.size) : D3.Frozen := by
  apply frozen_of_replay (B.plan hk) B.valid (E := m) (F := m)
  · intro b hb
    apply (B.verify b).mpr
    intro n hn
    subst b
    exact limit n hb
  · intro b hb p hp hs
    subst b
    exact (B.generate hp).mpr ((limit p hb).trans_le (CM.V_le_U _))

omit [NeZero K] in
theorem charge (n : ℕ) (d : Bool) (z : Bits) :
    (B.tree K n).time (d::z)+1 =
      2*n.size + 2*(2*span n.bits/K) + work B.W n + 5 := by
  rw [(B.full n d z).1,spent,clock,Nat.size_eq_bits_len]
  omega

omit [NeZero K] in
theorem extra {n : ℕ} (hp : n.Prime) (d e : Bool) :
    (B.tree K n).accept [d] = true ∧ (B.tree K n).accept [d,e] = false ∧
    (B.tree K n).time [d] = (B.tree K n).time [d,e] := by
  refine ⟨(B.accept _ _).mpr ⟨hp,rfl⟩,?_,?_⟩
  · simp [Bool.eq_false_iff,B.accept]
  · exact Nat.add_right_cancel ((B.full n d []).1.trans (B.full n d [e]).1.symm)

theorem shortcut {n : ℕ} (h : verdict n ≠ none) (d : Bool) (z : Bits) :
    (B.tree 16 n).time (d::z)+1 ≤ 2*n.size + n.size/4 + 5 := by
  rw [(B.full n d z).1,spent,work,ite_eq_right h]
  have := clock_16 n
  omega

end Backend
end BitRace.Replay.Mirror
