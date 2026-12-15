import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Stacks

namespace UniformPair.Many

variable {σ : Type} {k : ℕ} {P : σ → Inst σ k} {start s : σ} {x : Bits} {v : Bool}
  {l r : Tape} {i : Fin k} {o : Op σ} {t u : ℕ}

theorem Enough.weaken {q : State σ k} {a b : Bits}
    (h : Enough P start q x a b v t) (hu : t ≤ u) : Enough P start q x a b v u :=
  fun j hj => h j (hu.trans hj)

theorem at_register (h : P s = .access i o) (ok : Pass i.val l)
    (go : Enough P start (.act o) x (encode r) (encode l.reverse) v t)
    (hu : 4*l.length + 2 + t ≤ u) :
    Enough P start (.main s) x (encode (l ++ r)) [] v u := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [eval, program, h]
    have g := seek P start o x v ok i.castSucc.isLt r [] t (by simpa using go)
    exact g m (by omega)

/-- 总步数为 t，初始符号数加 t 不超过 L 时，搬运的代价至多是线性因子。 -/
theorem simulate {w : Tape} (start : σ) (h : Trace P t s x w v)
    (L : ℕ) (hl : w.length + t ≤ L) :
    Enough P start (.main s) x (encode w) [] v (t * (8*L+5)) := by
  induction h with
  | stop h =>
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [eval, program, h]
  | input h next ih =>
    intro m hm
    cases m with
    | zero => rw [Nat.succ_mul] at hm; omega
    | succ m =>
      rw [eval, program, h]
      rw [Nat.succ_mul] at hm
      exact ih (by omega) m (by omega)
  | fresh h next ih =>
    intro m hm
    rw [List.length_cons] at ih
    rw [Nat.succ_mul] at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [eval, program, h]
      exact ih (by omega) m (by omega)
  | release h next ih =>
    intro m hm
    rw [List.length_cons] at hl
    rw [Nat.succ_mul] at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [eval, program, h]
      exact ih (by omega) m (by omega)
  | @put t s x l r v i b q h ok next ih =>
    simp only [List.length_append, List.length_cons] at hl ih
    have hb := back P start q x v l (some b :: r) _ (ih (by omega))
    apply at_register h ok (t := 2 + (4*l.length+1+t*(8*L+5)))
    · intro m hm
      obtain _ | _ | m := m
      · omega
      · omega
      rw [eval, program]
      exact (show eval (program P start) (m+1) (.lead q) x (b :: encode r) (encode l.reverse) = some v from by
        rw [eval, program]
        exact hb m (by omega))
    · rw [Nat.succ_mul t (8*L+5)]; omega
  | @empty t s x l r v i j h ok next ih =>
    simp only [List.length_append, List.length_cons] at hl ih
    have hb := back P start (j none) x v l (none :: r) _ (ih (by omega))
    apply at_register h ok (t := 2 + (4*l.length+1+t*(8*L+5)))
    · intro m hm
      obtain _ | _ | m := m
      · omega
      · omega
      simp only [eval, program, encode, List.head?_cons, List.tail_cons, Option.some.injEq,
        Bool.false_eq_true, ↓reduceIte]
      exact hb m (by omega)
    · rw [Nat.succ_mul t (8*L+5)]; omega
  | @get t s x l r v i b j h ok next ih =>
    simp only [List.length_append, List.length_cons] at hl ih
    have hb := back P start (j (some b)) x v l r _ (ih (by omega))
    apply at_register h ok (t := 2 + (4*l.length+1+t*(8*L+5)))
    · intro m hm
      obtain _ | _ | m := m
      · omega
      · omega
      simp only [eval, program, encode, List.head?_cons, List.tail_cons, ↓reduceIte]
      exact hb m (by omega)
    · rw [Nat.succ_mul t (8*L+5)]; omega

theorem init (j : ℕ) (hj : j ≤ k) (a : Bits)
    (h : Enough P start (.main start) x (List.replicate j false ++ a) [] v t) :
    Enough P start (.init ⟨j,by omega⟩) x a [] v (j+1+t) := by
  induction j generalizing a with
  | zero =>
    intro u hu
    cases u with
    | zero => omega
    | succ u =>
      simp only [eval, program, ↓reduceIte]
      exact h u (by omega)
  | succ j ih =>
    intro u hu
    cases u with
    | zero => omega
    | succ u =>
      simp only [eval, program, Nat.succ_ne_zero, ↓reduceIte]
      rw [List.replicate_succ', List.append_assoc, List.singleton_append] at h
      exact ih (by omega) _ h u (by omega)

theorem init_empty (j : ℕ) :
    encode (List.replicate j none) = List.replicate j false := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, encode, ih, List.replicate_succ]

theorem simulate_empty (start : σ) (h : Trace P t start x (List.replicate k none) v)
    (hu : t ≤ u) :
    Enough P start (.init (Fin.last k)) x [] [] v (k+1+u*(8*(k+u)+5)) := by
  have g := simulate start h (k+u) (by simp; omega)
  rw [init_empty] at g
  apply init k le_rfl
  rw [List.append_nil]
  exact g.weaken (Nat.mul_le_mul_right _ hu)

/-- 所需的最后一个接口只涉及有限控制和任意固定个数的位栈。 -/
def Realizes (f : ℕ → Bool) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (K : ℕ) (M : S → Inst S K) (q : S) (C d : ℕ), 0 < C ∧
    ∀ n : ℕ, ∃ j ≤ C*(n.size+1)^d, Trace M j q n.bits (List.replicate K none) (f n)

theorem polynomial {f : ℕ → Bool} (h : Realizes f) : Decides f := by
  classical
  obtain ⟨S, inst, K, M, q, C, d, hc, hm⟩ := h
  refine ⟨State S K, inferInstance, program M q, .init (Fin.last K),
    K+1+C*(8*(K+C)+5), d+d, by omega, ?_⟩
  intro n
  obtain ⟨j,hj,tr⟩ := hm n
  apply simulate_empty q tr hj
  rw [pow_add]
  have ha : 0 < (n.size + 1)^d := by positivity
  generalize (n.size + 1)^d = a at *
  calc
    _ ≤ (K+1)*(a*a) + C*a*((8*(K+C)+5)*a) := by
      apply Nat.add_le_add
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · apply Nat.mul_le_mul_left
        have := Nat.le_mul_of_pos_right K ha
        nlinarith
    _ = _ := by ring

end UniformPair.Many
