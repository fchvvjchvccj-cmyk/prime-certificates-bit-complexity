import LatticeFinish

/-! 回程可以消费高位缓存，逐列给出整除二幂后的结果。 -/
namespace BitRace.LatticeEnd
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Machines

variable {Q : Type} {m : ℕ}

inductive Trips (f : Bool → Rule Q m) (endAt : Q → Bool ⊕ Q) :
    Q → List (Column m) → ℕ → Bool → Prop where
  | last {q cs ok} (h : endAt (both f q cs).1 = .inl ok) :
      Trips f endAt q cs 1 ok
  | more {q cs p t ok} (h : endAt (both f q cs).1 = .inr p)
      (tail : Trips f endAt p (both f q cs).2 t ok) :
      Trips f endAt q cs (t+1) ok

theorem traceTrips (f : Bool → Rule Q m) (endAt : Q → Bool ⊕ Q) (u a b : Bits)
    {q cs t ok} (h : Trips f endAt q cs t ok) :
    Trace (duplex f (nextCmd endAt)) ok (.enter false q) u (stack cs a) b
      (t * cost m cs.length + 1) 0 := by
  induction h with
  | @last q cs ok h =>
    rw [one_mul,Nat.add_comm]
    exact both_trace cs (.stop (by simp [duplex,nextCmd,h]))
  | @more q cs p t ok h _ ih =>
    rw [add_mul,one_mul,add_right_comm]
    apply both_trace
    have len : (both f q cs).2.length = cs.length := by simp [both,flip_length,length_walk]
    rw [len] at ih
    exact MulDigit.same_instruction (by simp [duplex,nextCmd,h,push]) ih

theorem compileTrips [Fintype Q] (f : Bool → Rule Q m) (endAt : Q → Bool ⊕ Q) (q : Q) :
    ∃ (k : ℕ) (P : Code k) (pc : Fin (k+1)), ∀ cs t ok, Trips f endAt q cs t ok →
      ∀ (u a b o : Bits) (s : ℕ),
        BitRace.loop P false s pc u [] (stack cs a) b o =
        if t * cost m cs.length + 1 ≤ s then some (ok,o.reverse) else none := by
  obtain ⟨k,addr,_⟩ := addresses (PC Q m)
  let start : PC Q m := .enter false q
  refine ⟨k, UniformPair.compile addr (duplex f (nextCmd endAt)) start false,
    addr (UniformPair.active start), ?_⟩
  intro cs t ok h u a b o s
  simpa only [Nat.add_zero] using
    (traceTrips f endAt u a b h).simulation addr start false o s

theorem tiny (m A L M : ℕ) :
    ∃ K C : ℕ, 0 < K ∧ ∀ b N t : ℕ, 1 ≤ b → N ≤ A*b → K*t ≤ 2*(L*b+K) →
      M*(t*cost m N + 1) ≤ b^2+C*b := by
  let K := M*(8*(m+1)*A*L)+1
  let R := 8*L+8*(m+1)*A*K+9*K
  refine ⟨K,M*R,by unfold K; omega,?_⟩
  intro b N t hb n h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by unfold K; omega)
  calc
    _ = M*(K*(t*cost m N + 1)) := by ring
    _ ≤ M*(8*(m+1)*A*L*b^2+R*b) := Nat.mul_le_mul_left _ (amortize hb n h)
    _ = (M*(8*(m+1)*A*L))*b^2+M*R*b := by ring
    _ ≤ K*b^2+K*(M*R*b) := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    _ = _ := by ring

theorem rootDrop {j m v : ℕ} {w t : ℤ} (mult : v ≤ m) (odd : ¬ (2:ℤ) ∣ w)
    (coef : 2^v*w = 2^j*t) : j ≤ m := by
  by_contra! h
  have hj : j = v+(j-v-1+1) := by omega
  have e : 2^v*w = (2:ℤ)^v*(2*(2^(j-v-1)*t)) := by
    rw [coef,← mul_assoc (2:ℤ),← pow_succ',← mul_assoc,← pow_add,← hj]
  exact odd ⟨_,mul_left_cancel₀ (by positivity : (2:ℤ)^v ≠ 0) e⟩

end BitRace.LatticeEnd
