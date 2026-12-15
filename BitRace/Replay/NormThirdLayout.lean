import BitRace.Replay.NormThirdFamily
import BitRace.Replay.FrameReader

/-! 低位在前的四段布局。每段有固定的三十二位头和等长的同位串，最后接七位。 -/
namespace BitRace.NormOrbit.Third
open StackSaving
open BitRace.Frame (val val_append decode_bits val_cons)

def head32 (c : ℕ) : Bits := c.bits ++ List.replicate (32-c.size) false
def segment (c : ℕ) (u : Bool) (r : ℕ) := head32 c ++ List.replicate r u
def body (r : ℕ) : Bits :=
  segment 163916809 false r ++ (segment 4278226894 true r ++
    (segment 656862 false r ++ segment 4294955542 true r))

theorem zeros (r : ℕ) : val (List.replicate r false)=0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ,val_cons,ih];rfl

theorem ones (r : ℕ) : val (List.replicate r true)+1=2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,val_cons,pow_succ,Bool.toNat_true]
    omega

theorem digit (c r : ℕ) (u : Bool) (hc : c.size≤32) :
    (segment c u r).length=32+r ∧ val (segment c u r)=c+2^32*val (List.replicate r u) := by
  have len : (head32 c).length=32 := by
    rw [head32,List.length_append,Nat.size_eq_bits_len,List.length_replicate];omega
  rw [segment,List.length_append,len,List.length_replicate,val_append,len,head32,val_append,
    zeros,mul_zero,add_zero,decode_bits]
  exact ⟨rfl,rfl⟩

theorem limbs (t : ℕ) : value t = val (body (36*t) ++ (80:ℕ).bits) := by
  let r := 36*t
  obtain ⟨l₀,e₀⟩ := digit 163916809 r false (by decide)
  obtain ⟨l₁,e₁⟩ := digit 4278226894 r true (by decide)
  obtain ⟨l₂,e₂⟩ := digit 656862 r false (by decide)
  obtain ⟨l₃,e₃⟩ := digit 4294955542 r true (by decide)
  have pw : base t ^ 2=2^(32+r) := by
    rw [base,←pow_mul,show depth t*2=32+r by unfold depth r;omega]
  have eq : evenPart (base t)^2 =
      val (body (36*t) ++ (80:ℕ).bits)+37*oddPart (base t)^2 := by
    change _ = val (body r ++ (80:ℕ).bits)+_
    rw [body,List.append_assoc,List.append_assoc,List.append_assoc,
      val_append,val_append,val_append,val_append,l₀,l₁,l₂,l₃,e₀,e₁,e₂,e₃,zeros,decode_bits,
      evenPart,oddPart,show base t^4=(base t^2)^2 by ring,mul_pow,mul_pow,pw,pow_add,←ones r]
    ring
  rw [value,candidate,eq,Nat.add_sub_cancel]

theorem encode (t : ℕ) : (value t).bits=body (36*t) ++ (80:ℕ).bits := by
  have v : val (body (36*t) ++ (80:ℕ).bits)=prepend (body (36*t)) 80 := by
    unfold val
    rw [prepend_append,show prepend (80:ℕ).bits 0=80 from decode_bits 80]
  rw [limbs t,v,prepend_bits _ (by decide)]

theorem recognize (n t : ℕ) :
    n.bits=body (36*t) ++ (80:ℕ).bits ↔ n=value t := by
  rw [←encode t]
  exact ⟨fun e => by simpa only [decode_bits] using congrArg val e,fun e => congrArg Nat.bits e⟩

theorem composites (b : ℕ) :
    ∃ t, b < (value t).size ∧ 11 ∣ value t ∧ ¬(value t).Prime := by
  let t := 5*b+1
  have h : 11 ∣ value t := by
    have z : 11 ∣ value 1 := by decide +kernel
    have e : (base t:ZMod 11)=(base 1:ZMod 11) := by
      rw [base,base,show depth t=depth 1+90*b by unfold depth t;omega,
        Nat.cast_pow,Nat.cast_pow,pow_add,pow_mul,Nat.cast_ofNat,
        show (2:ZMod 11)^90=1 by decide,one_pow,mul_one]
    rw [←ZMod.natCast_eq_zero_iff,value,candidate,Nat.cast_sub (estimates t).1,
      evenPart,oddPart]
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,e]
    rw [←ZMod.natCast_eq_zero_iff,value,candidate,Nat.cast_sub (estimates 1).1,
      evenPart,oddPart] at z
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul] using z
  have big : 16≤value t := Nat.lt_size.mp (by rw [size];omega : 4 < (value t).size)
  refine ⟨t,by rw [size];unfold depth t;omega,h,?_⟩
  intro p
  have := (Nat.dvd_prime p).mp h
  omega

end BitRace.NormOrbit.Third
