import BitRace.Replay.LogTable

/-! 低位在栈顶的二进制自增。进位期间用另一栈暂存连续的一，无须保存另一个长度。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

def bump : Bits → Bits
  | [] => [true]
  | false::ds => true::ds
  | true::ds => false::bump ds

def trails : Bits → ℕ
  | true::ds => trails ds + 1
  | _ => 0

theorem bump_bits (j : ℕ) : bump j.bits = (j+1).bits := by
  induction j using Nat.binaryRec' with
  | zero => rfl
  | bit v j h ih =>
    rw [Nat.bits_append_bit j v h]
    cases v
    · rw [show Nat.bit false j+1 = Nat.bit true j by simp [Nat.bit],
        Nat.bits_append_bit _ _ (by simp)]
      rfl
    · rw [show Nat.bit true j+1 = Nat.bit false (j+1) by simp [Nat.bit]; omega,
        Nat.bits_append_bit _ _ (by omega),bump,ih]

theorem trails_count (b : Bits) :
    (bump b).count true + trails b = b.count true + 1 := by
  induction b with
  | nil => rfl
  | cons v b ih => cases v <;> simp [bump,trails]; omega

def passes : ℕ → ℕ
  | 0 => 0
  | j+1 => passes j + 6 + 4*trails j.bits

theorem passes_exact (j : ℕ) : passes j + 4*j.bits.count true = 10*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := trails_count j.bits
    rw [bump_bits] at h
    rw [passes]
    omega

variable {C : ℕ} {S : Type} {L : S → Cmd S} {q : S}
  {a b u : Bits} {tree : Tree}

theorem carry (u a b : Bits) :
    Skip C L q .carry u a b .undo u a (bump b) (2+4*trails b) := by
  induction b generalizing a with
  | nil =>
    intro t r
    exact .getB rfl (.putB rfl r)
  | cons v b ih =>
    cases v
    · intro t r
      exact .getB rfl (.putB rfl r)
    · rw [bump,trails,show 2+4*(trails b+1)=2+(2+4*trails b)+2 by omega]
      have f : Skip C L q .carry u a (true::b) .carry u (true::a) b 2 := by
        intro t r
        exact .getB rfl (.putA rfl r)
      refine Step.trans (f.trans (ih _)) ?_
      intro t r
      exact .getA rfl (.putB rfl r)

theorem intake (u a : Bits) (i : ℕ) :
    Skip C L q .input u a i.bits .input [] (u.reverse++a) (i+u.length).bits
      (passes (i+u.length)-passes i) := by
  induction u generalizing a i with
  | nil =>
    simp only [List.length_nil,add_zero,tsub_self,List.reverse_nil,List.nil_append]
    intro t r
    exact r
  | cons v u ih =>
    have front : Skip C L q .input (v::u) a i.bits .input u (v::a) (i+1).bits
        (6+4*trails i.bits) := by
      rw [← bump_bits,show 6+4*trails i.bits=3+(2+4*trails i.bits)+1 by omega]
      have f : Skip C L q .input (v::u) a i.bits .carry u (false::v::a) i.bits 3 := by
        intro t r
        exact .read rfl (.putA rfl (.putA rfl r))
      refine Step.trans (f.trans (carry u _ _)) ?_
      intro t r
      exact .getA rfl r
    have m : Monotone passes := monotone_nat_of_le_succ (by intro j;rw [passes];omega)
    have he := m (show i+1 ≤ i+1+u.length by omega)
    rw [List.length_cons,show i+(u.length+1)=i+1+u.length by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show passes (i+1+u.length)-passes i =
      6+4*trails i.bits+(passes (i+1+u.length)-passes (i+1)) by
        have eq : passes (i+1)=passes i+6+4*trails i.bits := rfl
        omega]
    exact front.trans (ih _ _)

end BitRace.Focus.Sample
