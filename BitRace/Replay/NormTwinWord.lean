import BitRace.Replay.NormTwinParse
import BitRace.Replay.Pumping

/-! 等长间隙对应同一幂的两次使用，位串不带高位填充。 -/
namespace BitRace.NormOrbit.Twin
open StackSaving

theorem shift (r n : ℕ) : prepend (List.replicate r false) n = 2^r*n := by
  induction r with
  | zero => simp [prepend]
  | succ r ih => rw [List.replicate_succ,prepend,ih,pow_succ];simp [Nat.bit_val];ring

def bodyBits (r : ℕ) : Bits := [true,false,false,false] ++
  (List.replicate r false ++ ([true,false,true,true] ++ List.replicate r false))

theorem encode (r : ℕ) : (value (4+r)).bits=word r := by
  have eq : value (4+r) = prepend (bodyBits r) 9 := by
    unfold bodyBits
    rw [prepend_append,prepend_append,prepend_append,shift,shift,value,pow_add]
    simp only [prepend,Nat.bit_val,Bool.toNat_true,Bool.toNat_false]
    ring
  have h : (9:ℕ).bits=last := by decide
  rw [eq,prepend_bits _ (by decide),h]
  simp [bodyBits,word,tail,List.append_assoc]

theorem decode (n : ℕ) : prepend n.bits 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h,prepend,ih]

def hit (n : ℕ) := eval .start 0 n.bits

theorem recognize (n : ℕ) :
    hit n=true ↔ ∃ j, 4≤j ∧ GoodGap j ∧ n=value j := by
  rw [hit,parses]
  constructor
  · rintro ⟨r,h,g⟩
    rw [← encode] at h
    exact ⟨_,by omega,g,by simpa only [decode] using congrArg (fun w => prepend w 0) h⟩
  · rintro ⟨j,hj,g,rfl⟩
    refine ⟨j-4,?_,?_⟩
    · rw [← encode,show 4+(j-4)=j by omega]
    · rwa [show 4+(j-4)=j by omega]

theorem success {n : ℕ} (h : hit n=true) : Orbit n 7 ∧ Orbit n 19 := by
  obtain ⟨_,lo,g,rfl⟩ := (recognize n).mp h
  exact result g lo

theorem infinite (b : ℕ) : ∃ n : ℕ, b<n.size ∧ hit n=true := by
  let j := 18*b+12
  have g : GoodGap j := by unfold GoodGap j;omega
  refine ⟨value j,Nat.lt_size.mpr ?_,(recognize _).mpr ⟨j,by unfold j;omega,g,rfl⟩⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show b≤j by unfold j;omega)
  unfold value
  omega

end BitRace.NormOrbit.Twin
