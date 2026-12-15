import RaceStripRow

/-! 欧几里得相邻两行保持行列式。余数两两相乘每步至少减半，
    既限制行数，也为递归的显式燃料提供证明。 -/
namespace BitRace.PlusTrace.EuclidStrip
variable {n L s r a q A B : ℕ} {p : Bool}

theorem nextAlign (hs : Align L n s a (!p)) (hr : Align L n r q p) :
    Align L n (s%r) (a+s/r*q) (!p) := by
  have ht := hs.sub (hr.mul_left (↑(s/r)))
  have hd : (s:ℤ)-(↑(s/r):ℤ)*r=↑(s%r) := by
    have he : (s%r:ℕ)+(s/r)*r=s := by rw [mul_comm (s/r)];exact Nat.mod_add_div _ _
    have : ((s%r:ℕ):ℤ)+↑(s/r)*(r:ℤ)=s := by exact_mod_cast he
    omega
  rw [hd,show signed (!p) a*n - ↑(s/r)*(signed p q*n) = signed (!p) (a+s/r*q)*n by
    cases p <;> simp [signed] <;> ring] at ht
  exact ht

theorem det (hs : s*q+r*a=L) : r*(a+s/r*q)+s%r*q=L := by
  rw [← hs]
  have h := Nat.div_add_mod s r
  linear_combination q*h

theorem half (s r : ℕ) (h : r<s) (hr : 0<r) : 2*(s%r) ≤ s := by
  have hl := Nat.mod_lt s hr
  have hd := Nat.div_add_mod s r
  have hq := Nat.le_mul_of_pos_right r (Nat.div_pos h.le hr)
  omega

theorem shrink {f : ℕ} (h : r<s) (hr : 0<r) (hb : s*r<2^(f+1)) : r*(s%r)<2^f := by
  have ht := Nat.mul_le_mul_right r (half s r h hr)
  rw [pow_succ] at hb
  nlinarith only [ht,hb]

theorem narrow (hn : n=A*B) (hw : n<L^3) (hd : s*q+r*a=L)
    (hb : L^2 ≤ s*A) (hl : 0<L) : q*B < L^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a := L^2)
  calc
    _ ≤ s*A*(q*B) := Nat.mul_le_mul_right _ hb
    _ = s*q*n := by rw [hn];ring
    _ ≤ L*n := Nat.mul_le_mul_right _ (by omega)
    _ < L*L^3 := Nat.mul_lt_mul_of_pos_left hw hl
    _ = _ := by ring

end BitRace.PlusTrace.EuclidStrip
