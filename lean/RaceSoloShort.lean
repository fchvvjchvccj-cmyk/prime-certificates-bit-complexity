import RaceSoloWidth

/-! 大素因子时给出短字长的显式上界。 -/
namespace BitRace.PlusTrace.Solo
variable {n : ℕ} {c : Job}

def cap (b : ℕ) := (b+2)/3 + 2*b.size + 7

theorem bits (h : Valid n c) (hq : n<c.Q^3) :
    c.E < 2^(2*((n.size+2)/3)) := by
  have hn := h.large
  have hh : c.E^3 < n^2 := by
    have hs := Nat.pow_lt_pow_left (show c.E*c.Q<n by rw [←h.split];omega)
      (by decide : 3 ≠ 0)
    rw [mul_pow] at hs
    apply Nat.lt_of_mul_lt_mul_right (a:=n)
    calc
      c.E^3*n ≤ c.E^3*c.Q^3 := Nat.mul_le_mul_left _ hq.le
      _ < n^2*n := by rwa [← pow_succ]
  have hw := Cover.room n
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  apply hh.trans
  have ht := Nat.pow_lt_pow_left hw (by decide : 2≠0)
  unfold Cover.radius at ht
  rw [← pow_mul,← pow_mul] at ht
  rw [← pow_mul]
  exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem slim_cap (h : Valid n c) (hq : n<c.Q^3) : slim n c ≤ cap n.size := by
  have he := bits h hq
  have hb := Nat.lt_size_self n.size
  have ht : target n c ≤ 2^(2*cap n.size) := by
    rw [target,scale]
    have hi := Nat.mul_le_mul_left 8 hb.le
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left hi 2)) 2) he.le).trans
    rw [show 8=(2:ℕ)^3 by decide,← pow_add,← pow_mul,← pow_succ',← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold cap;omega)
  have hh : (target n c-1).size ≤ 2*cap n.size := by
    have : 0<2^(2*cap n.size) := by positivity
    apply Nat.size_le.mpr
    omega
  unfold slim;omega

theorem log_control {b : ℕ} (hb : 192≤b) : 12*b.size+52 < b := by
  have hl : ∀ k : ℕ, 12*(8+k)+52 < 2^(7+k)+64 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 7,pow_succ]
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤7+k)
      omega
  by_cases hm : b.size≤8
  · omega
  have he : 2^(b.size-1) ≤ b := Nat.lt_size.mp (by omega)
  have hk := hl (b.size-9)
  rw [show 7+(b.size-9)=b.size-2 by omega] at hk
  rw [show b.size-1=b.size-2+1 by omega,pow_succ] at he
  have hu := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤b.size-2)
  omega

theorem short (h : Valid n c) (hq : n<c.Q^3) (hb : 192≤n.size) :
    width n c ≤ cap n.size := by
  have hl := log_control hb
  have hs := slim_cap h hq
  have hh : 2*slim n c < n.size-1 := by unfold cap at hs;omega
  rw [width,ite_eq_left hh]
  exact (min_le_right _ _).trans hs

end BitRace.PlusTrace.Solo
