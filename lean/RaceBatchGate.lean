import RaceBatchTest

/-! 复用上一轮模 24 的仿射扫描。末尾的权值区分一、二位输入，
    以免把 2 和 3 本身作为合数拒绝。 -/
namespace BitRace.PlusTrace.Batch.Gate
open Cross.Read

abbrev State := Tag 1

def answer (r : State) : Option Bool :=
  if r.2.val%8 ≠ 0 then some (decide r.1.val.Prime)
  else if r.1.val%2=0 ∨ r.1.val%3=0 then some false
  else none

def direct (n : ℕ) : Option Bool :=
  if n<4 then some (decide n.Prime)
  else if n%2=0 ∨ n%3=0 then some false
  else none

theorem weight (x : Bits) (r : State) :
    (x.foldl advance r).2 = cut 1 (r.2.val*2^x.length) := by
  induction x generalizing r with
  | nil =>
    apply Fin.ext
    simp [cut,Nat.mod_eq_of_lt r.2.isLt]
  | cons b x ih =>
    rw [List.foldl_cons,ih,List.length_cons,pow_succ']
    apply Fin.ext
    simp only [advance,cut,Nat.mod_mul_mod,mul_assoc]

theorem readout (n : ℕ) :
    answer (n.bits.foldl advance (init 1)) = direct n := by
  rw [answer,head,weight,Nat.size_eq_bits_len]
  have he : (init 1).2.val=1 := rfl
  rw [he,one_mul]
  have h₁ : (cut 1 n).val=n%24 := rfl
  have h₂ : (cut 1 (2^n.size)).val=2^n.size%24 := rfl
  rw [h₁,h₂]
  by_cases h : n<4
  · interval_cases n <;> decide
  · have hb : 2<n.size := Nat.lt_size.mpr (by omega)
    have hd : 8 ∣ (2:ℕ)^n.size := pow_dvd_pow (2:ℕ) (by omega : 3 ≤ n.size)
    simp [direct,h,show 2^n.size%24%8=0 by omega,show n%24%2=n%2 by omega,
      show n%24%3=n%3 by omega]

theorem correct {n : ℕ} {v : Bool} (h : direct n=some v) : test n=v := by
  apply Bool.eq_iff_iff.mpr
  rw [Batch.all]
  unfold direct at h
  split at h
  · cases h;simp
  split at h
  next hv ht =>
    cases h
    simp only [Bool.false_eq_true,iff_false]
    intro pr
    rcases ht with hl|hr
    · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero hl) with h|h <;> omega
    · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero hr) with h|h <;> omega
  · contradiction

end BitRace.PlusTrace.Batch.Gate
