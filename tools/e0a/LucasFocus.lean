import LucasMove
import LucasRise
import LucasHandoff
import tools.e3.BlockBank
import BitRace.Replay.FocusDeadline

/-! 可选跨工程适配器。Focus 通过前筛后，从五轨 ready 读取同一个改写字。
    去程换帧兼做 E3 结构筛，回程恢复三轨兼做正负一比较。 -/

namespace BitRace.EF.Criterion.LucasFocus

open BitRace.Replay Sweep MulDigit Mont BitRace.Replay.Composite
open BitRace.Marked.MontGuard
open LucasSweep (Full Codec bits)
open LucasWatch (Verdict Small)
open LucasMove (Cursor price)

variable {K N n X : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

def narrow (e : Full K) (d : Mont.Ext K) (c : Codec K) (v : Column (wide K)) :
    Column (bits K) :=
  c ((d.symm v).2,BitRace.Frame.Watch.digitN e d v,0,false)

theorem projected (e : Full K) (d : Mont.Ext K) (c : Codec K) (N n X : ℕ) :
    (BitRace.Frame.ready e d N n X).map (narrow e d c) = LucasSweep.ready c N X n := by
  induction N generalizing n X with
  | zero => rfl
  | succ N ih =>
    unfold BitRace.Frame.ready at *
    rw [sheet_cons,List.map_cons,LucasSweep.ready]
    simp [narrow,BitRace.Frame.Watch.digitN,lane,ih]

def see (c : Codec K) (s : Small K) (v : Column (bits K)) :=
  LucasWatch.watch c (revCol v) s

theorem seen (c : Codec K) (l : List (Column (bits K))) :
    (Sweep.flip l).foldl (see c) Small.empty = l.foldr (LucasWatch.watch c) Small.empty := by
  simp only [Sweep.flip,List.foldl_reverse,List.foldr_map,see,Mont.rev_rev]

abbrev Go := Cursor Early.Tracker (wide 16384) (bits 16384)
abbrev Back := Cursor (Small 16384) (bits 16384) (bits 16384)
abbrev Local := Go ⊕ Back ⊕ Unit
abbrev Place (S : Type) := Local ⊕ S

def inject (f : S → Place S) : Cmd S → Cmd (Place S)
  | .halt ok => .halt ok
  | .read k => .read (f ∘ k)
  | .toss k => .toss (f ∘ k)
  | .getA k => .getA (f ∘ k)
  | .getB k => .getB (f ∘ k)
  | .putA x s => .putA x (f s)
  | .putB x s => .putB x (f s)

variable (e : Full 16384) (d : Mont.Ext 16384) (c : Codec 16384)
    (exit : Verdict → S) (next : S → Cmd S)

def go (q : Go) : Place S := .inl (.inl q)
def backTo (q : Back) : Place S := .inl (.inr (.inl q))
def reject (S : Type) : Place S := .inl (.inr (.inr ()))
def turn (q : Early.Tracker) : Place S :=
  if Early.answer q then reject S else backTo (.begin .empty)
def verdict (s : Small 16384) : Place S := .inr (exit (LucasWatch.hit (LucasWatch.expand s)))

def program : Place S → Cmd (Place S)
  | .inl (.inl q) => LucasMove.code false (narrow e d c) (Early.track e d) go turn q
  | .inl (.inr (.inl q)) => LucasMove.code true id (see c) backTo (verdict exit) q
  | .inl (.inr (.inr _)) => .halt false
  | .inr s => inject Sum.inr (next s)

private theorem embedded {s : S} (h : Runs next s u a b tree) :
    Runs (program e d c exit next) (.inr s) u a b tree := by
  induction h with
  | halt eq => exact .halt (by simp [program,eq,inject])
  | read eq _ ih => exact .read (j := Sum.inr ∘ _) (by simp [program,eq,inject]) ih
  | toss eq _ _ ih ij => exact .toss (j := Sum.inr ∘ _) (by simp [program,eq,inject]) ih ij
  | getA eq _ ih => exact .getA (j := Sum.inr ∘ _) (by simp [program,eq,inject]) ih
  | getB eq _ ih => exact .getB (j := Sum.inr ∘ _) (by simp [program,eq,inject]) ih
  | putA eq _ ih => exact .putA (by simp [program,eq,inject]) ih
  | putB eq _ ih => exact .putB (by simp [program,eq,inject]) ih

def outward (N : ℕ) := price (wide 16384) (bits 16384) N
def inward (N : ℕ) := price (bits 16384) (bits 16384) N

private theorem readFrame (pn : 1 < n) (hn : n < (2^16384)^N)
    (r : Runs (program e d c exit next)
           (if Early.auto n then reject S else backTo (.begin .empty)) u a
           (stack (Sweep.flip (LucasSweep.ready c N X n)) b) tree) :
    Runs (program e d c exit next) (go (.begin none)) u
      (stack (BitRace.Frame.ready e d N n X) a) b (timed (outward N) tree) := by
  have h := LucasMove.move (dir := false) (f := narrow e d c) (observe := Early.track e d)
    (addr := go) (exit := turn) (P := program e d c exit next)
    (u := u) (a := a) (b := b) (tree := tree) (fun _ => rfl) none
    (BitRace.Frame.ready e d N n X)
  rw [projected,show (BitRace.Frame.ready e d N n X).length = N from sheet_length _ _ _ _ _ _ _ _ _] at h
  apply h
  unfold turn BitRace.Frame.ready
  rw [Early.result pn hn]
  exact r

private theorem returnFrame
    (r : Runs next (exit (LucasStop.measure c (LucasSweep.ready c N X n)))
      u (stack (LucasSweep.ready c N X n) a) b tree) :
    Runs (program e d c exit next) (backTo (.begin .empty)) u a
      (stack (Sweep.flip (LucasSweep.ready c N X n)) b) (timed (inward N) tree) := by
  have h := LucasMove.move (dir := true) (f := id) (observe := see c)
    (addr := backTo) (exit := verdict exit) (P := program e d c exit next)
    (u := u) (a := b) (b := a) (tree := tree) (fun _ => rfl) Small.empty
    (Sweep.flip (LucasSweep.ready c N X n))
  rw [List.map_id,Sweep.flip_flip,seen,flip_length,LucasCache.size] at h
  exact h (embedded e d c exit next r)

/-- 通过结构筛时保留栈底，起点比较和往返换帧一起完成。 -/
theorem passed (pn : 1 < n) (hn : n < (2^16384)^N) (miss : Early.auto n = false)
    (r : Runs next (exit (LucasStop.measure c (LucasSweep.ready c N X n)))
      u (stack (LucasSweep.ready c N X n) a) b tree) :
    Runs (program e d c exit next) (go (.begin none)) u
      (stack (BitRace.Frame.ready e d N n X) a) b (timed (outward N + inward N) tree) := by
  rw [timed_add]
  apply readFrame e d c exit next pn hn
  rw [miss,ite_eq_right (by decide : ¬false = true)]
  exact returnFrame e d c exit next r

/-- 命中后直接拒绝，B 栈仍为翻转三轨帧，不承诺恢复。 -/
theorem stopped (pn : 1 < n) (hn : n < (2^16384)^N) (hit : Early.auto n = true) :
    Runs (program e d c exit next) (go (.begin none)) u
      (stack (BitRace.Frame.ready e d N n X) a) b (timed (outward N) (.halt false)) := by
  apply readFrame e d c exit next pn hn
  rw [hit,ite_eq_left rfl]
  exact .halt rfl

theorem sound (ho : Odd n) (big : 131072 ≤ n.size) (hit : Early.auto n = true) :
    ¬ n.Prime := by
  obtain ⟨h,lo,hi,hs⟩ := (Early.auto_iff ho big).mp hit
  exact Early.sound lo ((Nat.mul_le_mul hi hi).trans_lt (by omega)) hs

theorem signs {K : ℕ} (e : Full K) (c : Codec K) (hk : 5 ≤ K) (ho : Odd n) (hx : X < 2*n) :
    let N := limbs n.size K
    LucasStop.measure c (LucasSweep.ready c N X n) =
      LucasWatch.flags n (BitRace.Marked.MontGuard.decode n ((2^K)^N) X) := by
  obtain ⟨_,hr,hu⟩ := LucasWatch.fit (by omega : 0 < K) (by omega : 0 < n)
  exact LucasStop.measure_input e c hk ho hr hu hx (LucasWatch.marked ho K X) 0

variable {M : ℕ} {F : BitRace.Focus.Rewrite 16384} {w : ℕ → ℕ}

/-- 后继承担实际的投影、装带、清带、回验和最终停机。入口没有免费控制位。 -/
structure Job (c : Codec 16384) (F : BitRace.Focus.Rewrite 16384)
    (M : ℕ) (w : ℕ → ℕ) (S : Type) where
  code : S → Cmd S
  enter : Verdict → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, BitRace.Focus.live F M w n z → Early.auto n = false →
    let y := F.word n z
    let l := LucasSweep.ready c (limbs n.size 16384) (BitRace.Marked.base y) n
    Runs code (enter (LucasStop.measure c l)) [] (stack l []) [] (TwoTests.ticks (steps n y) (yes n y))

variable (J : Job c F M w S)

/-- 直接构造协作方的 Focus.Engine，只对前筛实际到达的改写字提供运行。 -/
def engine (hm : 131072 ≤ M) : BitRace.Focus.Engine e d F M w (Place S) where
  L := program e d c J.enter J.code
  q := go (.begin none)
  yes n y := if Early.auto n then false else J.yes n y
  steps n y :=
    let N := limbs n.size 16384
    if Early.auto n then outward N else outward N + inward N + J.steps n y
  run n z live := by
    have big := hm.trans live.1
    have pn := Nat.lt_size.mp (by omega : 1 < n.size)
    have hr := fits le_rfl (by omega : 8*16384 ≤ n.size)
    have hn : n < (2^16384)^limbs n.size 16384 := by omega
    dsimp only
    cases hit : Early.auto n with
    | false =>
      simp only [Bool.false_eq_true,ite_false,← BitRace.Frame.timed_ticks]
      exact passed e d c J.enter J.code (by omega) hn hit (J.run n z live hit)
    | true =>
      simp only [ite_true]
      have h := stopped (u := []) (a := []) (b := []) (X := BitRace.Marked.base (F.word n z))
        e d c J.enter J.code (by omega) hn hit
      rw [← Nat.add_zero (outward (limbs n.size 16384)),← BitRace.Frame.timed_ticks]
      exact h

theorem deadline (hm : 131072 ≤ M) (fee : ℕ → ℕ) (offset : ℕ) :
    (engine e d c J hm).Due fee n offset ↔
      ∀ z, BitRace.Focus.live F M w n z →
      let N := limbs n.size 16384
      fee n.size + BitRace.Focus.Engine.pack 16384 n.size (w n.size) +
        (if Early.auto n then outward N else outward N + inward N + J.steps n (F.word n z)) + 1
        ≤ BitRace.CM.V n.size + offset := by
  rfl

theorem prices : outward 9 = 1179686 ∧ inward 9 = 884774 ∧
    2*131072+2*49153+6 + BitRace.Focus.Engine.pack 16384 131072 49153 + 49153 = 166318246 ∧
    BitRace.CM.V 131072 = 11453802336 := by
  decide +kernel

open LucasSweep

/-- 固定段长，另计一位结束标志和 L-1 个继续位的装载。这里只给算术段预算。 -/
theorem window (L : ℕ) :
    (166318246 + 2064460 + L + LucasCache.total 16384 4 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 2550) ∧
    (166318246 + 2064460 + L + LucasCache.total 16384 3 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 2125) := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq,LucasCache.total_eq]
  all_goals
    norm_num [LucasSweep.bill,cost,bits]
    omega

end BitRace.EF.Criterion.LucasFocus
