import BitRace.EF.Criterion.Roundtrip
import BitRace.Replay.Credit

/-! 带标记的两向扫描可接入任意较大的重放程序。完成态直接映射到后继地址，
    不增加跳转或停机，也不限定后继读取选择的次数。 -/

namespace BitRace.EF.Criterion.Sweep

open BitRace.Replay

variable {Q S : Type} {m : ℕ} {g : Bool → Rule Q m} {P : S → Cmd S}
  {ι : PC Q m → S} {q : Q} {a b x : Bits} {tree : Tree}

def timed (t : ℕ) (tree : Tree) := (Tree.tick)^[t] tree

theorem timed_succ (t : ℕ) (tree : Tree) :
    timed (t+1) tree = .tick (timed t tree) := Function.iterate_succ_apply' _ _ _

theorem timed_add (t u : ℕ) (tree : Tree) :
    timed (t+u) tree = timed t (timed u tree) := Function.iterate_add_apply _ _ _ _

theorem timed_time (t : ℕ) (tree : Tree) (c : Bits) :
    (timed t tree).time c = tree.time c + t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [timed_succ, Tree.time, ih, Nat.add_assoc]

theorem timed_credit (r : ℚ) (t : ℕ) (tree : Tree) :
    Tree.credit r (timed t tree) = Tree.credit r tree - (t : ℚ) := by
  induction t with
  | zero => simp [timed]
  | succ t ih => rw [timed_succ, Tree.credit, ih, Nat.cast_succ]; ring

/-- 此扫描只含真实栈指令，其他构造只对不可能路径给出默认值。 -/
def translate {A : Type} (f : A → S) : UniformPair.Cmd A → Cmd S
  | .putA v s => .putA v (f s)
  | .getA j => .getA (fun v => f (j v))
  | .putB v s => .putB v (f s)
  | .getB j => .getB (fun v => f (j v))
  | .read j => .read (fun v => f (j v))
  | .stop v => .halt v
  | .skip _ => .halt false

def live (s : PC Q m) : Prop := ∀ q, s ≠ .done q

def command (g : Bool → Rule Q m) (ι : PC Q m → S) (s : PC Q m) : Cmd S :=
  translate ι (duplex g (fun _ => .stop false) s)

def Connected (P : S → Cmd S) (g : Bool → Rule Q m) (ι : PC Q m → S) : Prop :=
  ∀ s, live s → P (ι s) = command g ι s

def nested (h : Connected P g ι) (x : Bits) (tree : Tree) : Target g where
  holds s a b t := Runs P (ι s) x a b (timed t tree)
  putA := by
    intro s w p a b t he r
    have hl : live s := by intro q hs; subst s; cases he (fun _ => .stop false)
    rw [timed_succ]
    exact .putA (by rw [h s hl, command,he]; rfl) r
  putB := by
    intro s w p a b t he r
    have hl : live s := by intro q hs; subst s; cases he (fun _ => .stop false)
    rw [timed_succ]
    exact .putB (by rw [h s hl, command,he]; rfl) r
  getA := by
    intro s j w a b t he r
    have hl : live s := by intro q hs; subst s; cases he (fun _ => .stop false)
    rw [timed_succ]
    exact .getA (j := fun v => ι (j v)) (by rw [h s hl, command,he]; rfl) r
  getB := by
    intro s j w a b t he r
    have hl : live s := by intro q hs; subst s; cases he (fun _ => .stop false)
    rw [timed_succ]
    exact .getB (j := fun v => ι (j v)) (by rw [h s hl, command,he]; rfl) r

theorem both_runs (h : Connected P g ι) (cs : List (Column m))
    (r : Runs P (ι (.done (both g q cs).1)) x (stack (both g q cs).2 a) b tree) :
    Runs P (ι (.enter false q)) x (stack cs a) b (timed (cost m cs.length) tree) := by
  have hr := both_target (nested h x tree) cs (q := q) (a := a) (b := b) (t := 0) r
  rw [Nat.zero_add] at hr
  exact hr

/-- 按终止位迭代固定两向表。每轮恰好扫同样多的列，轮数不要求等于列数。 -/
theorem series {i L N : ℕ} {exit : S} {done : Q → Bool} {cs : ℕ → List (Column m)}
    (h : Connected P g ι) (next : ∀ w, ι (.done w) = if done w then exit else ι (.enter false q))
    (step : ∀ j, j < L →
      let v := both g q (cs j)
      v.2 = cs (j+1) ∧ (done v.1 = true ↔ j+1=L))
    (hl : ∀ j, j < L → (cs j).length = N)
    (r : Runs P exit x (stack (cs L) a) b tree) (hi : i < L) :
    Runs P (ι (.enter false q)) x (stack (cs i) a) b
      (timed ((L-i)*cost m N) tree) := by
  induction hi' : L-i using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    let v := both g q (cs i)
    obtain ⟨hw,hm⟩ := step i hi
    have hw' : v.2 = cs (i+1) := hw
    have hr : Runs P (ι (.done v.1)) x (stack v.2 a) b
        (timed ((L-(i+1))*cost m N) tree) := by
      rw [next,hw']
      by_cases hlast : i+1=L
      · rw [ite_eq_left (hm.mpr hlast),hlast,Nat.sub_self,Nat.zero_mul]
        exact r
      · rw [ite_eq_right (fun he => hlast (hm.mp he))]
        exact ih (L-(i+1)) (by omega) (i := i+1) (by omega) rfl
    have hrun := both_runs h (cs i) (q := q) hr
    rw [hl i hi, ← timed_add] at hrun
    rw [show d = 1+(L-(i+1)) by omega, add_mul,one_mul]
    exact hrun

end BitRace.EF.Criterion.Sweep
