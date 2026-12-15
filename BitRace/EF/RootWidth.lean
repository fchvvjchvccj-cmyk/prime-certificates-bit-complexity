import BitRace.Replay.RootList

/-! Stop at the first modulus above the bound. Sum the bit lengths
of every modulus in a chain, instead of charging full precision at
each round. This is a width bound, not a bound on machine steps. -/
namespace BitRace.DigitClass.Lifting.Poly3
open Finset
variable {f : Poly3} {q t b n F : ℕ}

def Level (q b t : ℕ) :=
  (b:ℤ) < modulus q t ∧ (t = 0 ∨ modulus q (t-1) ≤ b)

theorem earliest (hq : 2 ≤ q) (b : ℕ) : ∃ t ≤ b.size.size, Level q b t := by
  have e : ∃ j : ℕ, (b:ℤ) < modulus q j := ⟨_,enough hq b⟩
  refine ⟨Nat.find e,Nat.find_min' e (enough hq b),Nat.find_spec e,?_⟩
  by_cases z : Nat.find e = 0
  · exact Or.inl z
  · exact Or.inr (not_lt.mp (Nat.find_min e (show Nat.find e-1 < Nat.find e by omega)))

def widthSum (q t : ℕ) :=
  ∑ i ∈ range (t+1), (modulus q i).toNat.size

theorem each (q i : ℕ) : (modulus q i).toNat.size ≤ q.size*2^i := by
  rw [power,← Nat.cast_pow,Int.toNat_natCast,Nat.size_le,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self q) (by positivity)

theorem add_width (q t : ℕ) :
    widthSum q t + q.size ≤ 2*(q.size*2^t) := by
  induction t with
  | zero =>
    have h := each q 0
    rw [widthSum,zero_add,sum_range_one,pow_zero]
    rw [pow_zero] at h
    omega
  | succ t ih =>
    have h := each q (t+1)
    unfold widthSum at *
    rw [sum_range_succ]
    rw [pow_succ] at h ⊢
    nlinarith

theorem Level.amount (h : Level q b t) (hq : 2 ≤ q) :
    widthSum q t ≤ 8*b.size+q.size := by
  have w := add_width q t
  rcases t with _|t
  · rw [pow_zero] at w
    omega
  have lim := h.2.resolve_left (by omega)
  rw [Nat.add_sub_cancel,power,← Nat.cast_pow,Int.ofNat_le] at lim
  have bits : 2 ≤ q.size := Nat.lt_size.mpr (show 2^1 ≤ q from hq)
  have low := Nat.lt_size.mp (show q.size-1 < q.size by omega)
  have t' := (Nat.pow_le_pow_left low (2^t)).trans lim
  rw [← pow_mul] at t'
  have lo := Nat.lt_size.mpr t'
  have double := Nat.mul_le_mul_right (2^t) (show q.size ≤ 2*(q.size-1) by omega)
  rw [pow_succ] at w
  nlinarith

def Fast (f : Poly3) (n F b : ℕ) :=
  (f.disc = 0 ∧ f.Flat n F b) ∨
  ∃ q t : ℕ, q.size ≤ bits f.disc ∧ t ≤ b.size.size ∧
    (f.hits q).card ≤ 3 ∧ Level q b t ∧ f.Sift n F b q t

theorem Fast.passes (h : Fast f n F b) : Accept f n F b := by
  rcases h with a|⟨q,t,c,i,k,_,ok⟩
  · exact Or.inl a
  exact Or.inr ⟨q,t,c,i,k,ok⟩

theorem fast_prime (hp : n.Prime) (fp : 0 < F) (f : Poly3) (b : ℕ) : f.Fast n F b := by
  by_cases eq : f.disc = 0
  · refine Or.inl ⟨eq,?_⟩
    unfold Flat
    split
    · exact clear_prime hp fp _ _ _
    · exact ⟨clear_prime hp fp _ _ _,clear_prime hp fp _ _ _⟩
  obtain ⟨q,pr,size,nd⟩ := prime_modulus eq
  obtain ⟨t,cap,r⟩ := earliest pr.two_le b
  refine Or.inr ⟨q,t,size.le,cap,short_list pr nd,r,pr.two_le,r.1,?_⟩
  intro i _ hit
  obtain ⟨z,hz,pass⟩ := inverse pr nd i hit
  exact ⟨z,hz,pass,clear_prime hp fp _ _ _⟩

theorem fast_empty (f : Poly3) (n F b : ℕ) (hq : 2 ≤ q)
    (low : q.size ≤ bits f.disc) (none : f.hits q = ∅) : Fast f n F b := by
  obtain ⟨t,cap,r⟩ := earliest hq b
  refine Or.inr ⟨q,t,low,cap,by rw [none];simp,r,hq,r.1,?_⟩
  intro i hi hit
  have mem : i ∈ f.hits q := mem_filter.mpr ⟨mem_range.mpr hi,hit⟩
  rw [none] at mem
  exact (notMem_empty i mem).elim

end BitRace.DigitClass.Lifting.Poly3
