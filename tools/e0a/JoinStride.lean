import tools.e0a.JoinAuto

/-! 接入可变间距筛。整数带已读空，A 顶是最高位，B 上保留尚未入帧的实际抽样整数。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

open Early
open SingleLate.Wheel
variable {S : Type} {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    {P : Pattern 16384 3} {hk : 6 ≤ 16384} (hm : 131072 ≤ M) (B : Branch e d P hk M S)

namespace GapScan

noncomputable def measure (n : ℕ) : Bool × ℕ :=
  if g : Odd n ∧ 1<n then
    let a := Stride.measured g.1 g.2
    (a.choose,a.choose_spec.choose)
  else (false,0)

def follow := (earlyScout e d hm).packed (mainEngine hm B)
def before := Stride.wrap (Early.choose (Frame.reader (K:=16384) .sep)) (back (follow hm B))
def full := Dispatch.table M (before hm B) (.inl .init)

noncomputable def flag (n : ℕ) := (measure n).1
noncomputable def wait (n : ℕ) := Stride.bill n.size (measure n).2

theorem spec (ho : Odd n) (hn : 1<n) :
    (flag n = true ↔ Stride.detects n) ∧ 0 < (measure n).2 ∧ (measure n).2 ≤ Stride.rounds n.size := by
  have h := (Stride.measured ho hn).choose_spec.choose_spec
  simp only [flag,measure,dite_eq_left (And.intro ho hn)]
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem enter {A : Type} {L : A → Cmd A} {q : A} {v : Bits} {tree : Tree}
    (ho : Odd n) (hn : 1<n) (r : Runs L q [] n.bits.reverse v tree) :
    Runs (Stride.wrap (Early.choose q) (back L)) (.inl .init) [] n.bits.reverse v
      (timed (wait n) (if flag n then Tree.halt false else tree)) := by
  have h := (Stride.measured ho hn).choose_spec.choose_spec.2.2.2 (S:=Unit ⊕ A)
  simp only [wait,flag,measure,dite_eq_left (And.intro ho hn)]
  apply h
  cases (Stride.measured ho hn).choose with
  | true => exact .halt rfl
  | false => exact keep r

noncomputable def price (n : ℕ) (z : Bits) :=
  if n.size < M then 3*n.size+2
  else if Odd n then
    6*n.size+3+(wait n+if flag n then 0 else
      Frame.cost 16384 n (Marked.base z)+(earlyScout e d hm).passTime (mainEngine hm B) n z)
  else 3*n.size+2

noncomputable def accepted (n : ℕ) (z : Bits) :=
  if n.size < M then decide n.Prime
  else if Odd n then if flag n then false else
    (earlyScout e d hm).passYes (mainEngine hm B) n z
  else false

theorem large (big : M ≤ n.size) (ho : Odd n) (len : z.length=Sample.width 3 n.size) :
    Runs (full hm B) (.inl .boot) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (price hm B n z) (accepted hm B n z)) := by
  have hn : 1<n := by
    by_contra! lt
    have := (Nat.size_le_size lt).trans Nat.size_one.le
    omega
  have saved := (earlyScout e d hm).run_frame (mainEngine hm B) le_rfl hm
    (fitsWord P hk hm) big ho len
  have h := Dispatch.live (before hm B) (.inl .init) big ho (enter ho hn saved)
  simp only [price,accepted,ite_eq_right (not_lt.mpr big),ite_eq_left ho]
  cases eq : flag n with
  | false =>
    rw [eq,ite_eq_right Bool.false_ne_true,Frame.timed_ticks,Frame.timed_ticks] at h
    exact h
  | true =>
    rw [eq,ite_eq_left rfl] at h
    change Runs _ _ _ _ _ (timed _ (timed _ (TwoTests.ticks 0 false))) at h
    rw [Frame.timed_ticks,Frame.timed_ticks] at h
    exact h

theorem forward : Sample.Forward (Sample.width 3) (full hm B) (.inl .boot)
    (price hm B) (accepted hm B) := by
  intro n z len
  by_cases tiny : n.size < M
  · have h := Dispatch.small (before hm B) (.inl .init) tiny
      (x:=[]) (b:=(Marked.base z).bits.reverse)
    simpa only [full,price,accepted,ite_eq_left tiny,Dispatch.Job.halt_ticks,Frame.timed_ticks,add_zero] using h
  by_cases odd : Odd n
  · exact large hm B (le_of_not_gt tiny) odd len
  have h := Dispatch.even (before hm B) (.inl .init) (le_of_not_gt tiny) odd
    (x:=[]) (b:=(Marked.base z).bits.reverse)
  simpa only [full,price,accepted,ite_eq_right tiny,ite_eq_right odd,Dispatch.Job.halt_ticks,
    Frame.timed_ticks,add_zero] using h

noncomputable def plan := (Sample.regular 3).wire (forward hm B)

theorem clock : Ledger (plan hm B) (Sample.width 3)
    (fun n z => Sample.fee 3 n.size + price hm B n z) (accepted hm B) :=
  (Sample.regular 3).book (forward hm B)

end GapScan

end BitRace.Focus.Link
