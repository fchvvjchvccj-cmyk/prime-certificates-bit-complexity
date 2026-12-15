import BitRace.Replay.Composite.ShortWord

/-! 奇数低位起交替为 1、0 的形状。只接收至少三组 1，排除素数 5。 -/
namespace BitRace.Replay.Composite.Alternating

def R : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*R j+1

theorem geom (j : ℕ) : 3*R j+1 = 4^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [R,pow_succ]; omega

theorem composite {j : ℕ} (hj : 3 ≤ j) : ¬ (R j).Prime := by
  have he : (2^j)^2 = 3*R j+1 := by rw [geom,← pow_mul,mul_comm j,pow_mul]; rfl
  have hl : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have ht : 2^j+1 < R j := by nlinarith
  have hd : R j ∣ (2^j+1)*(2^j-1) := by
    rw [Nat.mul_sub,mul_one,show (2^j+1)*2^j=(2^j)^2+2^j by ring,
      show (2^j)^2+2^j-(2^j+1) = 3*R j by omega]
    exact dvd_mul_left _ _
  intro hp
  rcases hp.dvd_mul.mp hd with h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega

def pairs : ℕ → Bits
  | 0 => []
  | k+1 => false::true::pairs k

theorem bits (k : ℕ) : (R (k+1)).bits = true::pairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [R,show 4*R (k+1)+1 = 2*(2*R (k+1))+1 by ring,Nat.bit1_bits,
      Nat.bit0_bits _ (by rw [R]; omega),ih,pairs]

abbrev Q := Option (Bool × Fin 3)

def step : Q → Bool → Q
  | some (false,i),false => some (true,i)
  | some (true,i),true => some (false,⟨min (i.val+1) 2,by omega⟩)
  | _,_ => none

theorem dead (x : Bits) : x.foldl step none = none := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> exact ih

theorem shape (x : Bits) (i : Fin 3) :
    x.foldl step (some (false,i)) = some (false,2) ↔
      ∃ k, x = pairs k ∧ 2 ≤ i.val+k := by
  induction x using List.twoStepInduction generalizing i with
  | nil =>
    constructor
    · intro h
      simp at h
      exact ⟨0,rfl,by subst i; decide⟩
    · rintro ⟨_|k,h,hk⟩
      · rw [show i=2 by ext; change i.val = 2; omega]; rfl
      · simp [pairs] at h
  | singleton b =>
    cases b <;> constructor
    all_goals first | intro h; contradiction | rintro ⟨_|k,h,_⟩ <;> simp [pairs] at h
  | cons_cons a b xs ih =>
    cases a <;> cases b
    · simp only [List.foldl_cons,step,dead]
      constructor
      · intro h; contradiction
      · rintro ⟨_|k,h,_⟩ <;> simp [pairs] at h
    · rw [List.foldl_cons,List.foldl_cons,step,step,ih]
      constructor
      · rintro ⟨k,rfl,h⟩
        exact ⟨k+1,rfl,by dsimp at h; omega⟩
      · rintro ⟨_|k,h,hk⟩
        · simp [pairs] at h
        · simp [pairs] at h
          exact ⟨k,h,by dsimp; omega⟩
    all_goals
      simp only [List.foldl_cons,step,dead]
      constructor
      · intro h; contradiction
      · rintro ⟨_|k,h,_⟩ <;> simp [pairs] at h

private def decode (x : Bits) := x.foldr (fun d v => Nat.bit d v) 0

private theorem decode_bits (n : ℕ) : decode n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h]
    exact congrArg (Nat.bit d) ih

def filter : Screen.Filter Q where
  start := some (false,0)
  update := step
  test q := decide (q = some (false,2))
  sound n hp ho := by
    intro h
    obtain ⟨k,hk,hl⟩ := (shape n.bits.tail 0).mp (of_decide_eq_true h)
    have he : n.bits = (R (k+1)).bits := by
      rw [OddPlan.odd_bits ho,List.tail_cons] at hk
      rw [OddPlan.odd_bits ho,bits,hk]
    have hn : n = R (k+1) := by simpa only [decode_bits] using congrArg decode he
    exact composite (by simp at hl; omega : 3 ≤ k+1) (hn ▸ hp)

theorem catches {j : ℕ} (hj : 3 ≤ j) : filter.blocks (R j) := by
  cases j with
  | zero => omega
  | succ j =>
    apply decide_eq_true
    exact (shape _ 0).mpr ⟨j,by rw [bits]; rfl,by simp; omega⟩

end BitRace.Replay.Composite.Alternating
