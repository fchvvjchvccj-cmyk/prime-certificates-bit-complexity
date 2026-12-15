import RaceStripLadder

/-! 顺次检查相邻两行。最后一个零余数的行也必须检查。 -/
namespace BitRace.PlusTrace.EuclidStrip
variable {n L s r a q A B f : ℕ} {p : Bool}

def run (L n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0,_,r,_,q,p => row L n r q p
  | f+1,s,r,a,q,p => row L n r q p ||
    (r != 0 && run L n f r (s%r) q (a+s/r*q) (!p))

theorem hit (hn : n=A*B) (hw : n<L^3) (hd : L ∣ A-1) (ha : 1<A) (hb : 1<B)
    (hl : 0<L) (bound : L^2 ≤ s*A)
    (hs : r<s) (hq : 0<q) (hdet : s*q+r*a=L)
    (h₁ : Align L n s a (!p)) (h₂ : Align L n r q p) (hf : s*r<2^f) :
    run L n f s r a q p = true := by
  induction f generalizing s r a q p with
  | zero =>
    have hz : r=0 := by
      by_contra! hh
      have := Nat.mul_pos (by omega : 0<s) (by omega : 0<r)
      omega
    rw [run]
    exact caught hn hd ha hb hq h₂ (by rw [hz,zero_mul];positivity) (narrow hn hw hdet bound hl)
  | succ f ih =>
    rw [run,Bool.or_eq_true]
    by_cases ht : r*A<L^2
    · exact Or.inl (caught hn hd ha hb hq h₂ ht (narrow hn hw hdet bound hl))
    right
    have hr : 0<r := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0<L^2) (le_of_not_gt ht))
    have hp : 0<s/r := Nat.div_pos hs.le hr
    rw [Bool.and_eq_true]
    refine ⟨by simp [hr.ne'],?_⟩
    exact ih (le_of_not_gt ht) (Nat.mod_lt _ hr) (by positivity) (det hdet)
      (by simpa using h₂) (nextAlign h₁ h₂) (shrink hs hr hf)

theorem clear (hp : n.Prime) : run L n f s r a q p = false := by
  induction f generalizing s r a q p with
  | zero => rw [run,clearRow hp]
  | succ f ih => simp [run,clearRow hp,ih]

def sieve (L n : ℕ) := run L n (2*L.size) L (n%L) 0 1 true

theorem caughtDivisor (hn : n=A*B) (hw : n<L^3) (hd : L ∣ A-1) (ha : 1<A) (hb : 1<B)
    (hl : 0<L) : sieve L n=true := by
  have hs : L ≤ A-1 := Nat.le_of_dvd (by omega) hd
  have ht := Nat.mod_lt n hl
  apply hit hn hw hd ha hb hl (by rw [sq];exact Nat.mul_le_mul_left _ (by omega)) ht
    (by decide) (by simp)
  · simp [Align,signed,Int.ModEq]
  · simp [Align,signed,Int.ModEq]
  · rw [mul_comm 2,pow_mul,sq]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.lt_size_self L).le (ht.trans (Nat.lt_size_self L)) (by positivity)

end BitRace.PlusTrace.EuclidStrip
