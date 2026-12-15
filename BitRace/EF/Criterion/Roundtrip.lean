import BitRace.EF.Criterion.Sweep

/-! 一次往返恰用 4(m+1)n+4 条真实指令，n 为列数。支持任意栈底数据和后续程序。
    程序状态只依赖列宽与有限控制。 -/

namespace BitRace.EF.Criterion.Sweep

open BitRace.Machines

variable {m : ℕ} {Q : Type} {d v : Bool} {x a b : Bits} {t z : ℕ}
  {f : Rule Q m} {exit : Q → UniformPair.Cmd (PC Q m)} {q : Q}

def walk (g : Rule Q m) (q : Q) : List (Column m) → Q × List (Column m)
  | [] => (q, [])
  | c :: cs =>
    let y := g q c
    let h := walk g y.1 cs
    (h.1, y.2 :: h.2)

theorem length_walk (g : Rule Q m) (q : Q) (cs : List (Column m)) :
    (walk g q cs).2.length = cs.length := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp [walk, ih]

def layout : List (Column m) → Bits
  | [] => []
  | c :: cs => true :: (c.val ++ layout cs)

def stack (cs : List (Column m)) (tail : Bits) : Bits := layout cs ++ (false :: tail)

def revCol (c : Column m) : Column m := ⟨c.val.reverse, by simp [c.property]⟩

def flip (cs : List (Column m)) := (cs.map revCol).reverse

theorem flip_length (cs : List (Column m)) : (flip cs).length = cs.length := by simp [flip]

theorem flip_flip (cs : List (Column m)) : flip (flip cs) = cs := by
  have he : revCol (m := m) ∘ revCol = id := by
    funext c
    apply Subtype.ext
    exact List.reverse_reverse _
  simp [flip, List.map_reverse, List.map_map, he]

theorem layout_append (cs ds : List (Column m)) : layout (cs ++ ds) = layout cs ++ layout ds := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [layout, ih]

theorem layout_length (cs : List (Column m)) : (layout cs).length = (m + 1) * cs.length := by
  induction cs with
  | nil => simp [layout]
  | cons c cs ih =>
    simp only [layout, List.length_cons, List.length_append, c.property, ih, Nat.mul_add, Nat.mul_one]
    omega

theorem walk_back (f : Rule Q m) (q : Q) (cs : List (Column m)) : walk (act f true) q cs = (q, cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have he : act f true q c = (q, c) := rfl
    simp only [walk, he, ih]

variable {g : Bool → Rule Q m}

variable {R : Target g}

theorem line_trace (cs : List (Column m))
    (r : At R d (after d (walk (g d) q cs).1)
      a (layout (flip (walk (g d) q cs).2) ++ b) t) :
    At R d (.check d q) (stack cs a) b (t + 2 * (m + 1) * cs.length + 1) := by
  induction cs generalizing q b with
  | nil =>
    simp only [walk, flip, List.map_nil, List.reverse_nil, layout, List.nil_append] at r
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact popped (fun _ => rfl) r
  | cons c cs ih =>
    let y := g d q c
    let h := walk (g d) y.1 cs
    have ha : layout (flip (walk (g d) q (c :: cs)).2) ++ b =
        layout (flip h.2) ++ (true :: (y.2.val.reverse ++ b)) := by
      change layout (flip (y.2 :: h.2)) ++ b = _
      simp [flip, layout_append, layout, revCol]
    rw [ha] at r
    have hn := ih (q := y.1) (b := true :: (y.2.val.reverse ++ b)) r
    have hc := cell_trace (q := q) c hn
    rw [List.length_cons, Nat.mul_add, Nat.mul_one,
      show t + (2 * (m + 1) * cs.length + 2 * (m + 1)) + 1 =
        t + 2 * (m + 1) * cs.length + 1 + 2 * (m + 1) by omega]
    rw [stack, layout, List.cons_append, List.append_assoc]
    exact hc

theorem half_trace (cs : List (Column m))
    (r : At R d (after d (walk (g d) q cs).1)
      a (stack (flip (walk (g d) q cs).2) b) t) :
    At R d (.enter d q) (stack cs a) b (t + 2 * (m + 1) * cs.length + 2) :=
  pushed (fun _ => rfl) (line_trace (d := d) (q := q) (b := false :: b) cs r)

def cost (m n : ℕ) := 4 * (m + 1) * n + 4

/-- 去程和回程都可任意变换，回程接收翻转后的位串。 -/
def both (g : Bool → Rule Q m) (q : Q) (cs : List (Column m)) :=
  let y := walk (g false) q cs
  let w := walk (g true) y.1 (flip y.2)
  (w.1,flip w.2)

theorem both_target (R : Target g) (cs : List (Column m))
    (r : R.holds (.done (both g q cs).1) (stack (both g q cs).2 a) b t) :
    R.holds (.enter false q) (stack cs a) b (t + cost m cs.length) := by
  let y := walk (g false) q cs
  have hb := half_trace (R := R) (d := true) (q := y.1)
    (a := b) (b := a) (flip y.2) (t := t) r
  rw [flip_length, show y.2.length = cs.length from length_walk _ _ _] at hb
  have hf := half_trace (R := R) (d := false) (q := q) (a := a) (b := b) cs hb
  rw [show t + cost m cs.length =
    t + 2 * (m + 1) * cs.length + 2 + 2 * (m + 1) * cs.length + 2 by unfold cost; ring]
  exact hf

theorem both_trace (cs : List (Column m))
    (r : Trace (duplex g exit) v (.done (both g q cs).1) x (stack (both g q cs).2 a) b t z) :
    Trace (duplex g exit) v (.enter false q) x (stack cs a) b (t + cost m cs.length) z :=
  both_target (deterministic g exit v x z) cs (q := q) (a := a) (b := b) (t := t) r

/-- 无跳转开销，保留原输入及其他栈帧，包括空数据段。 -/
theorem roundtrip (cs : List (Column m))
    (r : Trace (program f exit) v (.done (walk f q cs).1) x (stack (walk f q cs).2 a) b t z) :
    Trace (program f exit) v (.enter false q) x (stack cs a) b (t + cost m cs.length) z := by
  apply both_trace (g := act f)
  simp only [both, walk_back, flip_flip]
  exact r

/-- 由工作表直接接停机，得到无须假设存在后续轨迹的实例。 -/
theorem standalone (f : Rule Q m) (flag : Q → Bool) (q : Q) (cs : List (Column m)) (x a b : Bits) :
    Trace (program f (fun y => .stop (flag y))) (flag (walk f q cs).1)
      (.enter false q) x (stack cs a) b (1 + cost m cs.length) 0 :=
  roundtrip cs (.stop rfl)

end BitRace.EF.Criterion.Sweep
