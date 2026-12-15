import BitRace.Replay.Composite.Late

namespace BitRace.Replay.Composite.Sparse

/-- 三个计数状态、一个待查末尾的状态和一个失配状态。 -/
abbrev Phase := Fin 3 ⊕ Bool

def step : Phase → Bool → Phase
  | .inr _, _ => .inr false
  | .inl j, true => .inr (decide (j.val = 2))
  | .inl j, false => .inl ⟨(j.val+1)%3,by omega⟩

theorem done (x : Bits) (d : Bool) :
    x.foldl step (.inr d) = .inr true ↔ d = true ∧ x = [] := by
  induction x generalizing d with
  | nil => simp
  | cons b x ih => simp [step,ih]

theorem spec (x : Bits) (j : Fin 3) :
    x.foldl step (.inl j) = .inr true ↔
      ∃ i, x = List.replicate i false ++ [true] ∧ (j.val+i+1)%3 = 0 := by
  induction x generalizing j with
  | nil =>
    simp
  | cons b x ih =>
    cases b
    · rw [List.foldl_cons,step,ih]
      constructor
      · rintro ⟨i,rfl,hi⟩
        exact ⟨i+1,by simp [List.replicate_succ],by dsimp at hi; omega⟩
      · rintro ⟨_|i,h,hi⟩
        · simp at h
        simp [List.replicate_succ] at h
        exact ⟨i,h,by dsimp; omega⟩
    · rw [List.foldl_cons, step, done, decide_eq_true_eq]
      constructor
      · rintro ⟨hj,rfl⟩
        exact ⟨0,rfl,by omega⟩
      · rintro ⟨_|i,h,hi⟩
        · simp at h
          have := j.isLt
          exact ⟨by omega,h⟩
        simp [List.replicate_succ] at h

theorem pow_bits (i : ℕ) : (2^i : ℕ).bits = List.replicate i false ++ [true] := by
  induction i with
  | zero => simp [Nat.one_bits]
  | succ i ih =>
    rw [pow_succ',Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]
    rfl

private def decode (x : Bits) :=
  x.foldr (fun d v => Nat.bit d v) 0

private theorem decode_bits (n : ℕ) : decode n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h]
    exact congrArg (Nat.bit d) ih

theorem recognize {n : ℕ} (ho : n%2 = 1) :
    n.bits.tail.foldl step (.inl 0) = .inr true ↔ ∃ a, 0 < a ∧ n = Late.N a := by
  rw [spec,OddPlan.odd_bits ho,List.tail_cons]
  constructor
  · rintro ⟨i,h,hi⟩
    simp only [Fin.val_zero,zero_add] at hi
    rw [← pow_bits i] at h
    have he : n/2 = 2^i := by simpa only [decode_bits] using congrArg decode h
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hi
    refine ⟨a,by omega,?_⟩
    unfold Late.N
    rw [← ha,pow_succ']
    omega
  · rintro ⟨a,ha,h⟩
    unfold Late.N at h
    rw [show 3*a = 3*a-1+1 by omega,pow_succ'] at h
    exact ⟨3*a-1,by rw [show n/2 = 2^(3*a-1) by omega,pow_bits],by simp only [Fin.val_zero]; omega⟩

def guard : Screen.Filter Phase where
  start := .inl 0
  update := step
  test s := decide (s = .inr true)
  sound n hp ho h := by
    obtain ⟨a,ha,rfl⟩ := (recognize ho).mp (of_decide_eq_true h)
    exact Late.composite ha hp

theorem catches (a : ℕ) (ha : 0 < a) : guard.blocks (Late.N a) :=
  decide_eq_true ((recognize (Late.odd_N ha)).mpr ⟨a,ha,rfl⟩)

theorem miss_cube {p : ℕ} (hp : 1 < p) (ho : p^3 % 2 = 1) : ¬ guard.blocks (p^3) := by
  intro h
  obtain ⟨a,_,he⟩ := (recognize ho).mp (of_decide_eq_true h)
  have hd : p^2+p+1 ∣ 2^(3*a) := by
    refine ⟨p-1,?_⟩
    rw [Nat.mul_sub, mul_one]
    unfold Late.N at he
    have eq : (p^2+p+1)*p = p^3+p^2+p := by ring
    omega
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have h₁ : i ≠ 0 := by rintro rfl; rw [pow_zero] at hi; omega
  have h₂ : (p^2+p+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.add_mod (p^2),Nat.pow_mod]
    rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with h|h <;> rw [h]
  rw [hi,show i = i-1+1 by omega,pow_succ] at h₂
  omega

/-- 联合筛选不增加任何指令，也不要求后端能处理被命中的输入。 -/
theorem cost {m k : ℕ} [NeZero m] {S : Type}
    (B : Screen.Backend (Screen.join (Screen.wheel m) guard) S)
    (e : Addr (Screen.State (Screen.Reg m × Phase) S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (a : ℕ) (ha : 0 < a) (c : Bits) :
    ((Screen.plan B).plan.machine e).ans (Late.N a) c = (false,[]) ∧
    ((Screen.plan B).plan.machine e).v (Late.N a) c = 2*(Late.N a).size+2 :=
  Screen.blocked B e (Late.odd_N ha) ((Screen.join_iff _ _ _).mpr (.inr (catches a ha))) c

end BitRace.Replay.Composite.Sparse
