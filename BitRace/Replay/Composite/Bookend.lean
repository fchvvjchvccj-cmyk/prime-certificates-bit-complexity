import BitRace.Replay.Composite.ShortWord

/-! 低位先读三个随机位，决定底数的高两位和低两位。其余位不变。 -/
namespace BitRace.Replay.Composite.ShortWord.Bookend

def head (t : ℕ) := t/3+1
def tail (t : ℕ) := t%3+1

def pack (h t r : ℕ) := 4*(head t*h+r)+tail t

def base (w i : ℕ) := pack (2^(w-3)) (i%8) (i/8)

variable {w i j n h t r u s : ℕ}

theorem parts (ht : t < 8) (hr : r < h) :
    4*h ≤ pack h t r ∧ pack h t r < 16*h ∧ pack h t r % 4 = tail t ∧
    0 < tail t ∧ tail t < 4 ∧ pack h t r / 4 % h = r ∧ pack h t r / 4 / h = head t := by
  have hl : 1 ≤ head t := by unfold head; omega
  have hu : head t ≤ 3 := by unfold head; omega
  have hp : 0 < tail t := by unfold tail; omega
  have hm : tail t < 4 := by unfold tail; omega
  have h₁ := Nat.mul_le_mul_right h hl
  have h₂ := Nat.mul_le_mul_right h hu
  have h₃ : pack h t r / 4 = h*head t+r := by unfold pack; rw [mul_comm (head t)]; omega
  rw [h₃,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,Nat.mul_add_div (by omega : 0 < h),
    Nat.div_eq_of_lt hr,add_zero]
  unfold pack
  exact ⟨by omega,by omega,by omega,hp,hm,rfl,rfl⟩

theorem unique (ht : t < 8) (hr : r < h) (hu : u < 8) (hs : s < h)
    (he : pack h t r = pack h u s) : t = u ∧ r = s := by
  obtain ⟨_,_,ha,_,_,hb,hc⟩ := parts ht hr
  obtain ⟨_,_,ha',_,_,hb',hc'⟩ := parts hu hs
  rw [he,ha'] at ha
  rw [he,hb'] at hb
  rw [he,hc'] at hc
  unfold head at hc
  unfold tail at ha
  omega

theorem split (hw : 3 ≤ w) : 2^w = 8*2^(w-3) := by
  rw [show 8 = (2:ℕ)^3 by decide,← pow_add,Nat.add_sub_of_le hw]

theorem inject (hw : 3 ≤ w) (hi : i < 2^w) (hj : j < 2^w)
    (he : base w i = base w j) : i = j := by
  rw [split hw] at hi hj
  have := unique (by omega : i%8 < 8) (by omega : i/8 < 2^(w-3))
    (by omega : j%8 < 8) (by omega : j/8 < 2^(w-3)) he
  omega

theorem range (hw : 3 ≤ w) (hi : i < 2^w) :
    2^(w-1) ≤ base w i ∧ base w i < 2^(w+1) ∧ ¬ 4 ∣ base w i := by
  rw [split hw] at hi
  obtain ⟨hl,hu,hh,ht,hv,_⟩ := parts (by omega : i%8 < 8) (by omega : i/8 < 2^(w-3))
  rw [show 2^(w-1) = 4*2^(w-3) by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add,show 2+(w-3)=w-1 by omega],
    pow_succ,split hw,base]
  exact ⟨hl,by omega,by omega⟩

theorem avoids (hb : 32 ≤ n.size) (hi : i < 2^width n.size) :
    let a := base (width n.size) i
    n+1 < a^3 ∧ a < n ∧ (∀ b j : ℕ, b%2 = 0 → 2 ≤ j → a ≠ b^j) := by
  let w := width n.size
  have hw : 3 ≤ w := by unfold w width; omega
  obtain ⟨hl,hu,he⟩ := range hw hi
  have ht : 2^n.size < (2^(w-1))^3 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold w width; omega)
  have hr : 2^(w+1) ≤ n := Nat.lt_size.mp (by unfold w width; omega)
  refine ⟨lt_of_le_of_lt (show n+1 ≤ 2^n.size from Nat.lt_size_self n) ?_,hu.trans_le hr,?_⟩
  · exact ht.trans_le (Nat.pow_le_pow_left hl 3)
  · intro b j h hj ha
    exact he (ha.symm ▸ (dvd_trans (pow_dvd_pow_of_dvd
      (Nat.dvd_of_mod_eq_zero h) 2) (pow_dvd_pow b hj)))

end BitRace.Replay.Composite.ShortWord.Bookend
