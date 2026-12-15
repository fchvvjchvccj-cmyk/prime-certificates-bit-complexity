import BitRace.EF.Criterion.Align

/-! 可嵌入任意重放程序的平方乘电路。取操作、对齐和模乘使用不同的有限地址，
    只有两次读栈构成一次动作的额外分发成本。 -/

namespace BitRace.EF.Criterion.Mont

open Sweep MulDigit BitRace.Replay

structure Ports (K : ℕ) (S : Type) where
  fetch : S
  decode : S
  setup : Bool → Setup K → S
  step : Body K → S
  exit : S

variable {K : ℕ} {S : Type}

structure Circuit (P : S → Cmd S) (e : Lane K ≃ Column (width K)) (d : Ext K)
    (p : Ports K S) : Prop where
  fetch : P p.fetch = .getB (fun v => if v.getD false then p.decode else p.exit)
  decode : P p.decode = .getB (fun v => p.setup (v.getD false) (launch K))
  setup : ∀ op, Connected P (act (setRule e d op)) (p.setup op)
  toStep : ∀ op q, p.setup op (.done q) = p.step (body K)
  step : Connected P (extend d (Mont.rule e)) p.step
  toFetch : ∀ q : State K, p.step (.done q) = if q.mark then p.fetch else p.step (body K)

/-- 类型只依赖固定块宽，与输入、指数长度、工作栈深度无关。 -/
abbrev Chip (K : ℕ) := Bool ⊕ ((Bool × Setup K) ⊕ Body K)

def control (exit : S) : Ports K (Chip K ⊕ S) where
  fetch := .inl (.inl false)
  decode := .inl (.inl true)
  setup op s :=
    match s with
    | .done _ => .inl (.inr (.inr (body K)))
    | _ => .inl (.inr (.inl (op,s)))
  step s :=
    match s with
    | .done q =>
      if q.mark then .inl (.inl false) else .inl (.inr (.inr (body K)))
    | _ => .inl (.inr (.inr s))
  exit := .inr exit

def code (e : Lane K ≃ Column (width K)) (d : Ext K) (exit : S)
    (next : S → Cmd (Chip K ⊕ S)) : Chip K ⊕ S → Cmd (Chip K ⊕ S)
  | .inl (.inl false) =>
    .getB (fun v => if v.getD false then (control exit).decode else .inr exit)
  | .inl (.inl true) =>
    .getB (fun v => (control exit).setup (v.getD false) (launch K))
  | .inl (.inr (.inl (op,s))) =>
    command (act (setRule e d op)) ((control exit).setup op) s
  | .inl (.inr (.inr s)) => command (extend d (Mont.rule e)) (control exit).step s
  | .inr s => next s

theorem code_wired (e : Lane K ≃ Column (width K)) (d : Ext K) (exit : S)
    (next : S → Cmd (Chip K ⊕ S)) : Circuit (code e d exit next) e d (control exit) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_,fun _ => rfl⟩
  · intro op s hs
    cases s with
    | done s => exact (hs s rfl).elim
    | _ => rfl
  · intro s hs
    cases s with
    | done s => exact (hs s rfl).elim
    | _ => rfl

end BitRace.EF.Criterion.Mont
