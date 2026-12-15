import RaceBatchCover

/-! 取模六的正负两类，直接由位长给出两棵树的高度。 -/
namespace BitRace.PlusTrace.Batch
variable {n : ℕ}

def height (b : ℕ) := (b-4)/4
def width (b : ℕ) := 2^height b

theorem window (hn : 12 ≤ n) :
    span 6 (width n.size) ≤ n ∧ n < span 6 (width n.size)^2 := by
  have hb : 3 < n.size := Nat.lt_size.mpr (by omega)
  have hs : span 6 (width n.size) = 12*2^(2*height n.size) := by
    rw [span,width,mul_comm 2 (height _),pow_mul]
    ring
  rw [hs]
  constructor
  · by_cases he : height n.size=0
    · simpa [he] using hn
    have ht : 2^(4+2*height n.size) ≤ n := Nat.lt_size.mp (by unfold height at *;omega)
    rw [pow_add] at ht
    omega
  · have ht := Nat.lt_size_self n
    have hu : 2^n.size ≤ (2:ℕ)^(7+2*height n.size*2) :=
      Nat.pow_le_pow_right (by decide) (by unfold height;omega)
    rw [pow_add,pow_mul] at hu
    rw [mul_pow]
    omega

def test (n : ℕ) :=
  if n<12 then decide n.Prime else
  if n%2=0 ∨ n%3=0 then false else check n 6 (height n.size)

theorem all (n : ℕ) : test n = true ↔ n.Prime := by
  unfold test
  split
  · simp
  next h =>
    split
    next ht =>
      have hc : ¬ n.Prime := by
        intro hp
        rcases ht with hl|hr
        · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hl) with h|h <;> omega
        · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h|h <;> omega
      simp [hc]
    next ht =>
      obtain ⟨hs,hw⟩ := window (by omega : 12 ≤ n)
      apply criterion (by omega) (by decide) hs hw
      intro d _ hv
      have hd : ¬ 2 ∣ d := fun hd => ht (.inl (Nat.mod_eq_zero_of_dvd (hd.trans hv)))
      have hd' : ¬ 3 ∣ d := fun hd => ht (.inr (Nat.mod_eq_zero_of_dvd (hd.trans hv)))
      unfold Signs
      omega

theorem same (B n : ℕ) : test n=Cross.test B n :=
  Bool.eq_iff_iff.mpr ((all n).trans (Cross.all B n).symm)

theorem right {D e : ℕ} (hd : 2 ≤ D) (hn : 1<n) (ho : Odd n)
    (hs : span D (2^e) ≤ n) (hw : n < span D (2^e)^2)
    (hr : Cross.RightRule n D) : check n D e = true ↔ n.Prime := by
  apply criterion hn hd hs hw
  intro d hp hv
  have h₂ : 2 < d := lt_of_le_of_ne hp.two_le
    (by intro h;exact ho.not_two_dvd_nat (h.symm ▸ hv))
  rcases hr d hp h₂ hv with h|h
  · left
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1<D)]
  · right
    have he := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<D)] at he
    have ht := Nat.mod_lt d (by omega : 0<D)
    have hf : d%D+1=D := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega : d%D+1<D)] at he
      omega
    omega

end BitRace.PlusTrace.Batch
