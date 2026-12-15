import RaceStepLimit

/-! 二进制递归返回时的指数。将两条链在共同端点 u 处拼接。 -/
namespace BitRace.PlusTrace.Step

def top (n i : ℕ) := n / 2^(n.size-1-i)
def chain (u v i : ℕ) :=
  if i<u.size-1 then top u i else u*top v (i-(u.size-1))

variable {n i u v p : ℕ}

theorem top_bound (n i : ℕ) : top n i < 2^(i+1) := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<(2:ℕ)^(n.size-1-i))).mpr
  rw [←pow_add]
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem top_pos (hn : 0<n) (i : ℕ) : 0 < top n i := by
  apply Nat.div_pos _ (by positivity)
  have := Nat.size_pos.mpr hn
  exact Nat.lt_size.mp (by omega)

theorem top_zero (hn : 0<n) : top n 0 = 1 := by
  have := top_pos hn 0
  have := top_bound n 0
  omega

theorem top_last (n : ℕ) : top n (n.size-1) = n := by simp [top]

theorem half (hi : i<n.size-1) : top n (i+1)/2=top n i := by
  rw [top,top,Nat.div_div_eq_div_mul,←pow_succ,show n.size-1-(i+1)+1=n.size-1-i by omega]

theorem rise (hn : 0<n) (hi : i<n.size-1) : top n i < top n (i+1) := by
  have := half hi
  have := top_pos hn i
  omega

theorem front (hv : 0<v) (hi : i≤u.size-1) : chain u v i=top u i := by
  rcases lt_or_eq_of_le hi with h|rfl
  · rw [chain,ite_eq_left h]
  simp [chain,top_last,top_zero hv]

theorem back (hi : u.size-1≤ i) : chain u v i=u*top v (i-(u.size-1)) := by
  rw [chain,ite_eq_right (not_lt.mpr hi)]

theorem growth (hu : 0<u) (hv : 0<v) (hi : i<Solo.squares u v) :
    chain u v i < chain u v (i+1) := by
  by_cases hh : i<u.size-1
  · rw [front hv hh.le,front hv hh]
    exact rise hu hh
  rw [back (le_of_not_gt hh),back (by omega : u.size-1 ≤ i+1),
    show i+1-(u.size-1)=i-(u.size-1)+1 by omega]
  unfold Solo.squares at hi
  exact Nat.mul_lt_mul_of_pos_left (rise hv (by omega)) hu

theorem ceiling (u v i : ℕ) : chain u v i ≤ 2^(i+2) := by
  unfold chain
  split
  · exact (top_bound _ _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  next hh =>
    apply (Nat.mul_le_mul (Nat.lt_size_self u).le (top_bound _ _).le).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def binary (hp : p.Prime) (h : Solo.Split p u v)
    (c : ℕ → ZMod p) (hc : ∀ i, c i ≠ 0) : Schedule p where
  exp := chain u v
  factor := c
  unit := hc
  inc := by
    have he := Solo.split_ok h
    have hx := Solo.digits he
    have hm := hp.one_lt
    have ht : 0<u*v := by omega
    intro i hi
    unfold rounds at hi
    exact growth (Nat.pos_of_mul_pos_right ht) (Nat.pos_of_mul_pos_left ht) (by omega)
  cap i _ := ceiling u v (i+1)

theorem first {R : Type} [CommRing R] (a : R) (hv : 0<v) (hi : i≤u.size-1) :
    Strip.binary a (top u i) = a^chain u v i := by rw [Strip.binary_eq,front hv hi]

theorem second {R : Type} [CommRing R] (a : R) (hi : u.size-1≤ i) :
    Strip.binary (Strip.binary a u) (top v (i-(u.size-1))) = a^chain u v i := by
  rw [Strip.binary_eq,Strip.binary_eq,←pow_mul,back hi]

end BitRace.PlusTrace.Step
