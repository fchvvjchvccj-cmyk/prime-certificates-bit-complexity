import Conjectures.PrimeCertificates.FasterUniformBitRace.ExactSimulation

namespace BitRace.Machines

open UniformPair

variable {σ : Type} {P : σ → Cmd σ} {s q d : σ}
  {x a b : BitRace.Bits} {v : Bool} {t z : ℕ}

/-- 沿空跳转到达第一条有效指令。纯跳转环及其前驱没有出口。 -/
inductive Exit (P : σ → Cmd σ) : σ → σ → Prop where
  | done {s : σ} (h : ∀ q, P s ≠ .skip q) : Exit P s s
  | step {s q d : σ} (h : P s = .skip q) (r : Exit P q d) : Exit P s d

/-- 只在编译时选取控制地址，既不依赖输入，也不查询栈。 -/
noncomputable def destination (P : σ → Cmd σ) (s : σ) : Option σ := by
  classical
  exact if h : ∃ d, Exit P s d then some h.choose else none

theorem destination_some (h : destination P s = some d) : Exit P s d := by
  unfold destination at h
  split at h
  · rename_i ex
    exact Option.some.inj h ▸ ex.choose_spec
  · contradiction

theorem destination_live (h : ∀ q, P s ≠ .skip q) : destination P s = some s := by
  have ex : ∃ d, Exit P s d := ⟨s, .done h⟩
  unfold destination
  rw [dite_eq_left ex]
  have uniq : ∀ d, Exit P s d → d = s := by
    intro d r
    cases r with
    | done => rfl
    | step e _ => exact (h _ e).elim
  rw [uniq _ ex.choose_spec]

theorem destination_skip (h : P s = .skip q) : destination P s = destination P q := by
  have same : Exit P s = Exit P q := by
    funext d
    apply propext
    refine ⟨fun r => ?_, .step h⟩
    cases r with
    | done e => exact (e _ h).elim
    | step e r =>
      rw [h] at e
      cases e
      exact r
  classical
  exact congrArg (fun R : σ → Prop =>
    if ex : ∃ d, R d then some ex.choose else none) same

theorem Exit.live (r : Exit P s d) : ∀ q, P d ≠ .skip q := by
  induction r with
  | done h => exact h
  | step _ _ ih => exact ih

/-- 额外两地址只供无出口的纯跳转环使用，每两步复原栈。 -/
def redirect : Cmd σ → Cmd (σ ⊕ Bool)
  | .stop w => .stop w
  | .read j => .read (fun y => .inl (j y))
  | .putA w p => .putA w (.inl p)
  | .getA j => .getA (fun y => .inl (j y))
  | .putB w p => .putB w (.inl p)
  | .getB j => .getB (fun y => .inl (j y))
  | .skip _ => .putA false (.inr true)

noncomputable def compress (P : σ → Cmd σ) : σ ⊕ Bool → Cmd (σ ⊕ Bool)
  | .inl p => match destination P p with
    | some d => redirect (P d)
    | none => .putA false (.inr true)
  | .inr false => .putA false (.inr true)
  | .inr true => .getA (fun _ => .inr false)

theorem skip_free (P : σ → Cmd σ) (p q : σ ⊕ Bool) : compress P p ≠ .skip q := by
  cases p with
  | inl s =>
    simp only [compress]
    split
    · rename_i d _
      cases P d <;> simp [redirect]
    · simp
  | inr bit => cases bit <;> simp [compress]

theorem compress_live (h : ∀ q, P s ≠ .skip q) :
    compress P (.inl s) = redirect (P s) := by
  simp [compress, destination_live h]

theorem compress_skip (h : P s = .skip q) :
    compress P (.inl s) = compress P (.inl q) := by
  simp [compress, destination_skip h]

theorem Trace.retarget (r : Trace P v s x a b t z) (h : P q = P s) :
    Trace P v q x a b t z := by
  cases r with
  | stop e => exact .stop (h.trans e)
  | read e tail => exact .read (h.trans e) tail
  | putA e tail => exact .putA (h.trans e) tail
  | getA e tail => exact .getA (h.trans e) tail
  | putB e tail => exact .putB (h.trans e) tail
  | getB e tail => exact .getB (h.trans e) tail
  | skip e tail => exact .skip (h.trans e) tail

/-- 逐条保留读入和栈操作，只删除空跳转。 -/
theorem Trace.compressed (r : Trace P v s x a b t z) :
    Trace (compress P) v (.inl s) x a b (t-z) 0 := by
  induction r with
  | stop h =>
    exact .stop (by rw [compress_live (by simp [h]), h]; rfl)
  | skip h _ ih =>
    rw [Nat.succ_sub_succ_eq_sub]
    exact ih.retarget (compress_skip h)
  | read h tail ih | putA h tail ih | getA h tail ih | putB h tail ih | getB h tail ih =>
    rw [Nat.succ_sub (Nat.le_of_lt tail.lt)]
    first
    | exact .read (by rw [compress_live (by simp [h]), h]; rfl) ih
    | exact .putA (by rw [compress_live (by simp [h]), h]; rfl) ih
    | exact .getA (by rw [compress_live (by simp [h]), h]; rfl) ih
    | exact .putB (by rw [compress_live (by simp [h]), h]; rfl) ih
    | exact .getB (by rw [compress_live (by simp [h]), h]; rfl) ih

/-- 两个环地址的所有步数都不返回，压入的位在下一步原样弹出。 -/
theorem trap (P : σ → Cmd σ) (x a b : BitRace.Bits) (u : ℕ) :
    eval (compress P) u (.inr false) x a b = none ∧
    eval (compress P) u (.inr true) x (false :: a) b = none := by
  induction u with
  | zero => simp [eval]
  | succ u ih =>
    constructor
    · rw [eval, compress]
      exact ih.2
    · rw [eval, compress]
      exact ih.1

theorem no_exit (h : destination P s = none) (x a b : BitRace.Bits) (u : ℕ) :
    eval (compress P) u (.inl s) x a b = none := by
  cases u with
  | zero => rfl
  | succ u =>
    rw [eval, compress, h]
    exact (trap P x a b u).2

theorem Exit.restore (r : Exit P s d) (ok : ∃ u, eval P u d x a b = some v) :
    ∃ u, eval P u s x a b = some v := by
  induction r with
  | done => exact ok
  | step h _ ih =>
    obtain ⟨u, hu⟩ := ih ok
    exact ⟨u+1, by rw [eval, h]; exact hu⟩

/-- 反向恢复原机的有限运行，排除把发散误改成停机。 -/
theorem reflect_eval {u : ℕ} (h : eval (compress P) u (.inl s) x a b = some v) :
    ∃ w, eval P w s x a b = some v := by
  induction u generalizing s x a b with
  | zero => contradiction
  | succ u ih =>
    cases e : destination P s with
    | none => rw [no_exit e] at h; contradiction
    | some d =>
      have r := destination_some e
      apply r.restore
      rw [eval] at h
      simp only [compress, e] at h
      cases he : P d with
      | skip q => exact (r.live q he).elim
      | stop w =>
        simp only [he, redirect] at h
        exact ⟨1, by rw [eval, he]; exact h⟩
      | read | putA | getA | putB | getB =>
        simp only [he, redirect] at h
        obtain ⟨w, hw⟩ := ih h
        exact ⟨w+1, by rw [eval, he]; exact hw⟩

theorem halts_iff :
    (∃ u, eval (compress P) u (.inl s) x a b = some v) ↔
    (∃ u, eval P u s x a b = some v) := by
  constructor
  · rintro ⟨_, h⟩
    exact reflect_eval h
  · rintro ⟨_, h⟩
    obtain ⟨t, z, _, r⟩ := trace_of_eval h
    exact ⟨t-z, by rw [r.compressed.source, ite_eq_left le_rfl]⟩

/-- 同一个原机见证同时给出压缩后的两台固定机器及其首次时间。 -/
theorem compressed_machines :
    ∃ (S : Type) (_ : Fintype S) (M : S → Cmd S) (start : S)
      (k : ℕ) (e : Addr (S ⊕ Bool) ≃ Fin (k+1)) (C d : ℕ) (time skips : ℕ → ℕ),
      e none = 0 ∧ 0 < C ∧ ∀ n,
        Trace M (decide n.Prime) start n.bits [] [] (time n) (skips n) ∧
        skips n < time n ∧ time n ≤ C * (n.size+1)^d ∧
        PairAt (compile e (compress M) (.inl start) true)
          (compile e (compress M) (.inl start) false) n (time n - skips n) := by
  obtain ⟨S, inst, M, start, C, d, time, skips, pos, spec⟩ := timed_decider prime_decider
  obtain ⟨l, g, hg⟩ := addresses (S ⊕ Bool)
  refine ⟨S, inst, M, start, l, g, C, d, time, skips, hg, pos, fun n => ?_⟩
  obtain ⟨bound, r⟩ := spec n
  exact ⟨r, r.lt, bound, r.compressed.pair g (.inl start) hg⟩

end BitRace.Machines
