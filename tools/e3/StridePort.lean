import tools.e3.StrideExact

/-! 从高位在栈顶的原数出发，在另一栈展开。只缓存一位，末位 1 不写入。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

abbrev cells (w : Bits) := w.map (fun b => col b true)

inductive Load where
  | init | head | keep (v : Bool) | mark (v w : Bool) | bit (v w : Bool) | endCol (w : Bool)
  deriving Fintype

def loader (s : S) (P : S → Cmd S) : Load ⊕ S → Cmd (Load ⊕ S)
  | .inl .init => .putA false (.inl .head)
  | .inl .head => .getB (fun v => .inl (.keep (v.getD false)))
  | .inl (.keep b) => .getB (fun v => match v with
      | none => .inr s
      | some x => .inl (.mark b x))
  | .inl (.mark b x) => .putA true (.inl (.bit b x))
  | .inl (.bit b x) => .putA b (.inl (.endCol x))
  | .inl (.endCol x) => .putA true (.inl (.keep x))
  | .inr x => lift (P x)

theorem entering (s : S) {q : S}
    (r : Runs L q u a v tree) : Runs (loader s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [loader,h];rfl)
  | read h _ ih => exact .read (by rw [loader,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [loader,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [loader,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [loader,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [loader,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [loader,h];rfl) ih

theorem load_tail (s : S) (w : Bits) (d : Bool)
    (r : Runs L s u (stack (cells (((d::w).dropLast).reverse ++ v)) a) [] tree) :
    Runs (loader s L) (.inl (.keep d)) u (stack (cells v) a)
      w (timed (4*w.length+1) tree) := by
  induction w generalizing d v with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.dropLast_singleton] at r
    rw [timed_succ]
    exact .getB rfl (entering s r)
  | cons x w ih =>
    have sub := ih (v:=d::v) x
    rw [show (d::x::w).dropLast = d::(x::w).dropLast by rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 4*(w.length+1)+1=4*w.length+1+1+1+1+1 by omega]
    rw [timed_succ,timed_succ,timed_succ,timed_succ]
    exact .getB rfl (.putA rfl (.putA rfl (.putA rfl (sub r))))

theorem load (s : S) (w : Bits)
    (r : Runs L s u (stack (cells w) a) [] tree) :
    Runs (loader s L) (.inl .init) u a (true::w).reverse (timed (4*w.length+3) tree) := by
  have aux (vs : Bits) (ne : vs ≠ []) (h : vs.dropLast.reverse = w) :
      Runs (loader s L) (.inl .init) u a vs (timed (4*w.length+3) tree) := by
    cases vs with
    | nil => contradiction
    | cons d ys =>
      have len := congrArg List.length h
      simp at len
      have q := load_tail (v:=[]) s ys d (a:=a) (u:=u) (tree:=tree) (L:=L)
      rw [h,List.append_nil,len] at q
      rw [show 4*w.length+3=4*w.length+1+1+1 by omega,timed_succ,timed_succ]
      exact .putA rfl (.getB rfl (q r))
  exact aux _ (by simp) (by simp)

end BitRace.Replay.Composite.Stride
