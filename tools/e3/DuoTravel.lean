import tools.e3.DuoRounds

/-! 在真实双栈指令上取若干互不重叠的段。用栈高差估计搬运，不假定每个算术动作的单价。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {S : Type} {P : S → Cmd S} {s q : S} {u v w d : Bits} {j k : ℕ}

/-- 整数带已空，无随机分支。允许程序在末段继续执行。 -/
inductive Segment (P : S → Cmd S) : S → Bits → Bits → S → Bits → Bits → ℕ → Prop where
  | nil {s : S} {u v : Bits} : Segment P s u v s u v 0
  | read {s q : S} {u v w d : Bits} {k : ℕ} {g : Option Bool → S} (h : P s = .read g)
      (r : Segment P (g none) u v q w d k) : Segment P s u v q w d (k+1)
  | getA {s q : S} {u v w d : Bits} {k : ℕ} {g : Option Bool → S} (h : P s = .getA g)
      (r : Segment P (g u.head?) u.tail v q w d k) : Segment P s u v q w d (k+1)
  | getB {s q : S} {u v w d : Bits} {k : ℕ} {g : Option Bool → S} (h : P s = .getB g)
      (r : Segment P (g v.head?) u v.tail q w d k) : Segment P s u v q w d (k+1)
  | putA {s q : S} {u v w d : Bits} {k : ℕ} {r : S} {bit : Bool} (h : P s = .putA bit r)
      (tail : Segment P r (bit::u) v q w d k) : Segment P s u v q w d (k+1)
  | putB {s q : S} {u v w d : Bits} {k : ℕ} {r : S} {bit : Bool} (h : P s = .putB bit r)
      (tail : Segment P r u (bit::v) q w d k) : Segment P s u v q w d (k+1)

theorem Segment.height (path : Segment P s u v q w d k) :
    u.length+d.length ≤ w.length+v.length+k ∧
    w.length+v.length ≤ u.length+d.length+k := by
  induction path with
  | nil => simp
  | read _ _ ih => omega
  | getA _ _ ih | getB _ _ ih | putA _ _ ih | putB _ _ ih =>
    simp only [List.length_tail,List.length_cons] at *;omega

theorem Segment.join {t : Tree} (path : Segment P s u v q w d k) (r : Runs P q [] w d t) :
    Runs P s [] u v (timed k t) := by
  induction path with
  | nil => exact r
  | read h _ ih => rw [timed_succ];exact .read h (ih r)
  | getA h _ ih => rw [timed_succ];exact .getA h (ih r)
  | getB h _ ih => rw [timed_succ];exact .getB h (ih r)
  | putA h _ ih => rw [timed_succ];exact .putA h (ih r)
  | putB h _ ih => rw [timed_succ];exact .putB h (ih r)

def Across (b : ℕ) (u v w d : Bits) :=
  w.length+v.length+2*b ≤ u.length+d.length ∨
  u.length+d.length+2*b ≤ w.length+v.length

inductive Crossings (P : S → Cmd S) (b : ℕ) : S → Bits → Bits → ℕ → Prop where
  | done {s : S} {u v : Bits} {t : Tree} (r : Runs P s [] u v t) : Crossings P b s u v 0
  | skip {s q : S} {u v w d : Bits} {k j : ℕ} (path : Segment P s u v q w d k) (tail : Crossings P b q w d j) :
      Crossings P b s u v j
  | move {s q : S} {u v w d : Bits} {k j : ℕ} (path : Segment P s u v q w d k) (big : Across b u v w d)
      (tail : Crossings P b q w d j) : Crossings P b s u v (j+1)

theorem Crossings.cost (path : Crossings P b s u v j) :
    ∃ t, Runs P s [] u v t ∧ 2*b*j+1 ≤ t.time [] := by
  induction path with
  | @done _ _ _ t r => exact ⟨_,r,by rw [mul_zero,zero_add];exact t.time_pos []⟩
  | skip r _ ih =>
    obtain ⟨t,run,le⟩ := ih
    exact ⟨_,r.join run,by rw [timed_time];omega⟩
  | move r big _ ih =>
    obtain ⟨t,run,le⟩ := ih
    have := r.height
    unfold Across at big
    exact ⟨_,r.join run,by rw [timed_time,Nat.mul_succ];omega⟩

end BitRace.Replay.Composite.DuoStop
