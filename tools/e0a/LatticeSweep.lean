import BitRace.EF.Criterion.ProductTime

/-! 从同一工作区连续做自适应往返，停止分流不额外收取跳转。 -/
namespace BitRace.LatticeEnd
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Machines

variable {Q : Type} {m : ℕ}

def nextCmd (endAt : Q → Bool ⊕ Q) (q : Q) : UniformPair.Cmd (PC Q m) :=
  match endAt q with
  | .inl ok => .stop ok
  | .inr state => .putB false (.check false state)

inductive Runs (f : Rule Q m) (endAt : Q → Bool ⊕ Q) :
    Q → List (Column m) → ℕ → Bool → Prop where
  | last {q cs ok} (h : endAt (walk f q cs).1 = .inl ok) :
      Runs f endAt q cs 1 ok
  | more {q cs p t ok} (h : endAt (walk f q cs).1 = .inr p)
      (tail : Runs f endAt p (walk f q cs).2 t ok) :
      Runs f endAt q cs (t+1) ok

theorem runSweeps (f : Rule Q m) (endAt : Q → Bool ⊕ Q) (u a b : Bits)
    {q cs t ok} (h : Runs f endAt q cs t ok) :
    Trace (program f (nextCmd endAt)) ok (.enter false q) u (stack cs a) b
      (t * cost m cs.length + 1) 0 := by
  induction h with
  | @last q cs ok h =>
    rw [one_mul,Nat.add_comm]
    exact roundtrip cs (.stop (by simp [program,duplex,nextCmd,h]))
  | @more q cs p t ok h _ ih =>
    rw [add_mul,one_mul,add_right_comm]
    apply roundtrip
    rw [length_walk] at ih
    exact MulDigit.same_instruction (by simp [program,duplex,nextCmd,h,push]) ih

theorem compiledSweeps [Fintype Q] (f : Rule Q m) (endAt : Q → Bool ⊕ Q) (q : Q) :
    ∃ (k : ℕ) (P : Code k) (pc : Fin (k+1)), ∀ cs t ok, Runs f endAt q cs t ok →
      ∀ (u a b o : Bits) (s : ℕ),
        BitRace.loop P false s pc u [] (stack cs a) b o =
        if t * cost m cs.length + 1 ≤ s then some (ok,o.reverse) else none := by
  obtain ⟨k,addr,_⟩ := addresses (PC Q m)
  let start : PC Q m := .enter false q
  refine ⟨k, UniformPair.compile addr (program f (nextCmd endAt)) start false,
    addr (UniformPair.active start), ?_⟩
  intro cs t ok h u a b o s
  simpa only [Nat.add_zero] using
    (runSweeps f endAt u a b h).simulation addr start false o s

theorem amortize {m b A L K t N : ℕ} (hb : 1 ≤ b)
    (rows : N ≤ A*b) (count : K*t ≤ 2*(L*b+K)) :
    K*(t*cost m N + 1) ≤ 8*(m+1)*A*L*b^2 + (8*L+8*(m+1)*A*K+9*K)*b := by
  have r := Nat.mul_le_mul_left (4*(m+1)) rows
  have h := Nat.mul_le_mul count (Nat.add_le_add_right r 4)
  unfold cost
  nlinarith only [h,Nat.mul_le_mul_left (9*K) hb]

end BitRace.LatticeEnd
