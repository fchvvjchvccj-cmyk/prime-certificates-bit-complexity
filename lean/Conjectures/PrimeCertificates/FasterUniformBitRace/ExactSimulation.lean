import Conjectures.PrimeCertificates.FasterUniformBitRace.OneBitMachines

namespace BitRace.Machines

open UniformPair

variable {σ : Type} {P : σ → Cmd σ} {s : σ} {x a b : BitRace.Bits}
  {v : Bool} {t z u : ℕ}

/-- 从指定配置到停机。末两项是含停机的步数和其中的空跳转数。 -/
inductive Trace (P : σ → Cmd σ) (v : Bool) :
    σ → BitRace.Bits → BitRace.Bits → BitRace.Bits → ℕ → ℕ → Prop where
  | stop {s : σ} {x a b : BitRace.Bits} (h : P s = .stop v) : Trace P v s x a b 1 0
  | read {s : σ} {x a b : BitRace.Bits} {j : Option Bool → σ} {t z : ℕ} (h : P s = .read j)
      (r : Trace P v (j x.head?) x.tail a b t z) : Trace P v s x a b (t+1) z
  | putA {s : σ} {x a b : BitRace.Bits} {w : Bool} {q : σ} {t z : ℕ} (h : P s = .putA w q)
      (r : Trace P v q x (w::a) b t z) : Trace P v s x a b (t+1) z
  | getA {s : σ} {x a b : BitRace.Bits} {j : Option Bool → σ} {t z : ℕ} (h : P s = .getA j)
      (r : Trace P v (j a.head?) x a.tail b t z) : Trace P v s x a b (t+1) z
  | putB {s : σ} {x a b : BitRace.Bits} {w : Bool} {q : σ} {t z : ℕ} (h : P s = .putB w q)
      (r : Trace P v q x a (w::b) t z) : Trace P v s x a b (t+1) z
  | getB {s : σ} {x a b : BitRace.Bits} {j : Option Bool → σ} {t z : ℕ} (h : P s = .getB j)
      (r : Trace P v (j b.head?) x a b.tail t z) : Trace P v s x a b (t+1) z
  | skip {s : σ} {x a b : BitRace.Bits} {q : σ} {t z : ℕ} (h : P s = .skip q)
      (r : Trace P v q x a b t z) : Trace P v s x a b (t+1) (z+1)

theorem trace_of_eval (h : eval P u s x a b = some v) :
    ∃ t z, t ≤ u ∧ Trace P v s x a b t z := by
  induction u generalizing s x a b with
  | zero => simp [eval] at h
  | succ u ih =>
    rw [eval] at h
    cases he : P s <;> rw [he] at h
    · have hv := Option.some.inj h
      subst v
      exact ⟨1, 0, by omega, .stop he⟩
    all_goals obtain ⟨t, z, ht, r⟩ := ih h
    · exact ⟨_, _, Nat.succ_le_succ ht, .read he r⟩
    · exact ⟨_, _, Nat.succ_le_succ ht, .putA he r⟩
    · exact ⟨_, _, Nat.succ_le_succ ht, .getA he r⟩
    · exact ⟨_, _, Nat.succ_le_succ ht, .putB he r⟩
    · exact ⟨_, _, Nat.succ_le_succ ht, .getB he r⟩
    · exact ⟨_, _, Nat.succ_le_succ ht, .skip he r⟩

theorem Trace.lt (r : Trace P v s x a b t z) : z < t := by
  induction r <;> omega

/-- 原机在每一个步数上的结果，排除提前返回其他标志。 -/
theorem Trace.source (r : Trace P v s x a b t z) (u : ℕ) :
    eval P u s x a b = if t ≤ u then some v else none := by
  induction r generalizing u with
  | stop h => cases u <;> simp [eval, h]
  | read h _ ih | putA h _ ih | getA h _ ih | putB h _ ih | getB h _ ih | skip h _ ih =>
    cases u <;> simp [eval, h, ih]

variable {k : ℕ} (e : Addr σ ≃ Fin (k+1)) (q : σ)

/-- 空跳转的第一个目标步压入零，第二步弹出该位。步数只够压栈时仍未停机。 -/
theorem Trace.simulation (r : Trace P v s x a b t z) (gen : Bool) (o : BitRace.Bits) (u : ℕ) :
    BitRace.loop (compile e P q gen) gen u (e (active s)) x [] a b o =
      if t + z ≤ u then some (v, o.reverse) else none := by
  induction r generalizing u with
  | stop h =>
    cases u with
    | zero => rfl
    | succ u =>
      rw [BitRace.loop_step, compile_at, active, instruction, h, ite_eq_left (by omega)]
      cases gen <;> rfl
  | read h _ ih | putA h _ ih | getA h _ ih | putB h _ ih | getB h _ ih =>
    cases u with
    | zero => simp
    | succ u =>
      rw [BitRace.loop_step, compile_at, active, instruction, h]
      simp only [Nat.succ_add, Nat.succ_le_succ_iff]
      exact ih u
  | @skip s x a b p t z h _ ih =>
    cases u with
    | zero => simp
    | succ u =>
      rw [BitRace.loop_step, compile_at, active, instruction, h]
      change BitRace.loop _ gen u (e (bounce p)) x [] (false :: a) b o = _
      cases u with
      | zero => simp; omega
      | succ u =>
        rw [BitRace.loop_step, compile_at, bounce, instruction,
          show t+1+(z+1) = t+z+2 by omega]
        simp only [Nat.succ_le_succ_iff]
        exact ih u

/-- 同时记录冻结命题的两条等式。 -/
def First (M : BitRace.Code k) (mode : Bool) (n : ℕ) (c : BitRace.Bits) (cost : ℕ)
    (result : Bool × BitRace.Bits) : Prop :=
  BitRace.run k M mode n c cost = some result ∧
  BitRace.run k M mode n c (cost-1) = none

theorem First.time {M : BitRace.Code k} {mode : Bool} {n cost : ℕ} {c : BitRace.Bits}
    {result : Bool × BitRace.Bits} (h : First M mode n c cost result) :
    firstTime M mode n c = cost := by
  have hf := firstTime_spec h.1
  exact (first_halt_unique hf.2.2.1 hf.2.2.2.1 h.1 h.2).1

/-- 给封装后的判定部分分配恰好所需的步数。 -/
theorem Trace.wrappers (h0 : e none = 0) {n : ℕ} (r : Trace P v q n.bits [] [] t z) :
    First (compile e P q true) true n [] (t+z+1) (v, [false]) ∧
    First (compile e P q false) false n [false] (t+z+2) (v, []) := by
  have pos := r.lt
  have less : ¬ t+z ≤ t+z-1 := by omega
  constructor
  · constructor
    · rw [generate_step e P q h0, r.simulation e q, ite_eq_left le_rfl]
      rfl
    · rw [show t+z+1-1 = (t+z-1)+1 by omega, generate_step e P q h0,
        r.simulation e q, ite_eq_right less]
  · constructor
    · rw [verify_step e P q h0, r.simulation e q, ite_eq_left le_rfl]
      rfl
    · rw [show t+z+2-1 = (t+z-1)+2 by omega, verify_step e P q h0,
        r.simulation e q, ite_eq_right less]

/-- 这只是步数函数，核验器本身只按两次读取分支。 -/
def verifyTime (cost : ℕ) (c : BitRace.Bits) : ℕ :=
  if c = [false] then cost+2 else rejectTime c

def PairAt (gen ver : BitRace.Code k) (n cost : ℕ) : Prop :=
  First gen true n [] (cost+1) (decide n.Prime, [false]) ∧
  ∀ c, First ver false n c (verifyTime cost c)
    ((if c = [false] then decide n.Prime else false), [])

theorem Trace.pair (h0 : e none = 0) {n : ℕ}
    (r : Trace P (decide n.Prime) q n.bits [] [] t z) :
    PairAt (compile e P q true) (compile e P q false) n (t+z) := by
  obtain ⟨gen, ver⟩ := r.wrappers e q h0
  refine ⟨gen, fun c => ?_⟩
  by_cases hc : c = [false]
  · subst c
    simpa only [verifyTime, ite_true] using ver
  · simp only [verifyTime, hc, ite_false]
    exact reject_exact e P q h0 n c hc

theorem verifyTime_le (cost : ℕ) (c : BitRace.Bits) (hc : c ≠ [false]) :
    verifyTime cost c ≤ 3 := by
  rw [verifyTime, ite_eq_right hc]
  exact rejectTime_le c

/-- 固定程序及逐输入的真实轨迹。上界参数沿用旧判定机，允许换入另一份实现。 -/
theorem timed_decider (h : Decides primeFlag) :
    ∃ (S : Type) (_ : Fintype S) (M : S → Cmd S) (start : S)
      (C d : ℕ) (time skips : ℕ → ℕ), 0 < C ∧ ∀ n,
        time n ≤ C * (n.size+1)^d ∧
        Trace M (decide n.Prime) start n.bits [] [] (time n) (skips n) := by
  obtain ⟨S, inst, M, start, C, d, pos, ok⟩ := h
  choose time skips spec using fun n => trace_of_eval (ok n)
  exact ⟨S, inst, M, start, C, d, time, skips, pos, spec⟩

theorem exact_machines :
    ∃ (S : Type) (_ : Fintype S) (M : S → Cmd S) (start : S)
      (k : ℕ) (e : Addr S ≃ Fin (k+1)) (C d : ℕ) (time skips : ℕ → ℕ),
      e none = 0 ∧ 0 < C ∧ ∀ n,
        Trace M (decide n.Prime) start n.bits [] [] (time n) (skips n) ∧
        skips n < time n ∧ time n ≤ C * (n.size+1)^d ∧
        PairAt (compile e M start true) (compile e M start false) n (time n + skips n) := by
  obtain ⟨S, inst, M, start, C, d, time, skips, pos, spec⟩ := timed_decider prime_decider
  obtain ⟨l, g, hg⟩ := addresses S
  refine ⟨S, inst, M, start, l, g, C, d, time, skips, hg, pos, fun n => ?_⟩
  obtain ⟨bound, r⟩ := spec n
  exact ⟨r, r.lt, bound, r.pair g start hg⟩

end BitRace.Machines
