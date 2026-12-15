import BitRace.Replay.NormNineteen
import BitRace.Replay.Composite.Sparse
import BitRace.Replay.Pumping

/-! 低位在前识别 4^t+475 且 3 不整除 t，直接交付模十九的素因子轨道。 -/

namespace BitRace.NormOrbit.Nineteen
open Replay.Composite StackSaving

inductive Phase where
  | start | second | third | fourth | fifth | sixth | seventh | eighth | ninth
  | high (j : Fin 6)
  | done (ok : Bool)
  deriving Fintype, DecidableEq

open Phase

def step : Phase → Bool → Phase
  | start, true => second
  | second, true => third
  | third, false => fourth
  | fourth, true => fifth
  | fifth, true => sixth
  | sixth, false => seventh
  | seventh, true => eighth
  | eighth, true => ninth
  | ninth, true => high 3
  | high j, false => high ⟨(j.val+1)%6,by omega⟩
  | high j, true => done (decide (j.val=2 ∨ j.val=4))
  | _, _ => done false

def hit (w : Bits) := decide (w.foldl step start = done true)

theorem final_state (w : Bits) (b : Bool) :
    w.foldl step (done b) = done true ↔ b=true ∧ w=[] := by
  cases w with
  | nil => simp
  | cons d w =>
    have bad : w.foldl step (done false)=done false := by
      induction w <;> simp_all [step]
    simp [step,bad]

theorem last_bits (w : Bits) (j : Fin 6) :
    w.foldl step (high j)=done true ↔
      ∃ i, w=List.replicate i false ++ [true] ∧ ((j.val+i)%6=2 ∨ (j.val+i)%6=4) := by
  induction w generalizing j with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [List.foldl_cons,step,ih]
      constructor
      · rintro ⟨i,rfl,hi⟩
        exact ⟨i+1,by simp [List.replicate_succ],by dsimp at hi;omega⟩
      · rintro ⟨_|i,h,hi⟩
        · simp at h
        simp [List.replicate_succ] at h
        exact ⟨i,h,by dsimp;omega⟩
    · rw [List.foldl_cons,step,final_state,decide_eq_true_eq]
      constructor
      · rintro ⟨hj,rfl⟩
        exact ⟨0,rfl,by omega⟩
      · rintro ⟨_|i,h,hi⟩
        · simp at h
          have := j.isLt
          exact ⟨by omega,h⟩
        simp [List.replicate_succ] at h

def initial : Bits := [true,true,false,true,true,false,true,true,true]

theorem initial_iff (w : Bits) :
    hit w=true ↔ ∃ z, w=initial++z ∧ z.foldl step (high 3)=done true := by
  rw [hit,decide_eq_true_eq]
  unfold initial
  iterate 9
    cases w
    · simp
    rename_i b w
    cases b <;> simp [step,final_state]

theorem value (i : ℕ) :
    (2^(9+i)+475 : ℕ).bits=initial ++ (List.replicate i false ++ [true]) := by
  have eq : 2^(9+i)+475=prepend initial (2^i) := by
    rw [pow_add]
    simp only [initial,prepend,Nat.bit_val]
    norm_num
    ring
  rw [eq,prepend_bits _ (by positivity),Sparse.pow_bits]

theorem decode (n : ℕ) : prepend n.bits 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h,prepend,ih]

theorem recognize (n : ℕ) :
    hit n.bits=true ↔ ∃ t : ℕ, 5 ≤ t ∧ ¬3 ∣ t ∧ n=4^t+475 := by
  rw [initial_iff]
  constructor
  · rintro ⟨z,h,hz⟩
    obtain ⟨i,rfl,e⟩ := (last_bits z 3).mp hz
    change (3+i)%6=2 ∨ (3+i)%6=4 at e
    have a : n=2^(9+i)+475 := by
      rw [← value] at h
      simpa only [decode] using congrArg (fun w => prepend w 0) h
    refine ⟨(9+i)/2,by omega,by omega,?_⟩
    rw [a,show (4:ℕ)=2^2 from rfl,← pow_mul,show 2*((9+i)/2)=9+i by omega]
  · rintro ⟨t,ht,ne,rfl⟩
    have eq : 4^t=2^(9+(2*t-9)) := by
      rw [show 9+(2*t-9)=2*t by omega,pow_mul];rfl
    rw [eq,value]
    refine ⟨_,rfl,(last_bits _ _).mpr ⟨_,rfl,?_⟩⟩
    change (3+(2*t-9))%6=2 ∨ (3+(2*t-9))%6=4
    omega

end BitRace.NormOrbit.Nineteen
