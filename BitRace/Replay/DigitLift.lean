import BitRace.Replay.DigitShort

/-! A possible small factor has one of two digit patterns. -/
namespace BitRace.DigitClass
open ShortSeeds.Fourth
variable {n p F D E x y k B : ℕ}

def Form (n F D E : ℕ) := n = F*(D+F*E)+1 ∧ D < F
def Room (F E B : ℕ) := 0 < B ∧ 2*E < F*B ∧ 4*B^3 ≤ F

structure Digits (F D E x y k : ℕ) : Prop where
  xpos : 0 < x
  order : x ≤ y
  sum : x+y = D+F*k
  product : x*y+k = E

theorem decompose (fm : Form n F D E) (xp : 0 < x) (le : x ≤ y)
    (eq : n = (F*x+1)*(F*y+1)) : ∃ k, Digits F D E x y k := by
  obtain ⟨data,less⟩ := fm
  have pos : 0 < F := by omega
  have e : x+y+F*(x*y) = D+F*E := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [data] at eq
    nlinarith
  have lo : x*y ≤ E := by
    by_contra! high
    have h := Nat.mul_le_mul_left F high
    rw [Nat.mul_succ] at h
    omega
  refine ⟨E-x*y,xp,le,?_,by omega⟩
  have le' := Nat.mul_le_mul_left F lo
  rw [Nat.mul_sub]
  omega

theorem factors (two : 2 ≤ n) (fm : Form n F D E)
    (localDiv : Common n F) (bad : ¬ n.Prime) :
    ∃ x y k, Digits F D E x y k ∧ (F*x+1) ∣ n ∧ (F*x+1)^2 ≤ n := by
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := Nat.minFac_dvd n
  have sq := Nat.minFac_sq_le_self (by omega) bad
  obtain ⟨x,hx⟩ := localDiv _ pr dv
  have h := pr.one_lt
  have xp : 0 < x := by by_contra! no;rw [show x = 0 by omega,mul_zero] at hx;omega
  have e : F*x+1 = n.minFac := by omega
  obtain ⟨m,prod⟩ := dv
  have le : n.minFac ≤ m := by
    apply le_of_mul_le_mul_left _ pr.pos
    rw [← prod]
    simpa only [pow_two] using sq
  have md : F ∣ m-1 := by
    have rep : F*(D+F*E)+1 = F*(x*m)+m := by
      rw [← fm.1]
      calc
        _ = n.minFac*m := prod
        _ = _ := by rw [← e];ring
    have minus : m-1 = F*(D+F*E)-F*(x*m) := by omega
    rw [minus,← Nat.mul_sub]
    exact dvd_mul_right _ _
  obtain ⟨y,ey⟩ := md
  have same : m = F*y+1 := by omega
  have ord : x ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < F by have := fm.2;omega)
    omega
  have eq : n = (F*x+1)*(F*y+1) := by rw [e,← same];exact prod
  obtain ⟨k,ok⟩ := decompose fm xp ord eq
  exact ⟨x,y,k,ok,by rw [e];exact Nat.minFac_dvd _,by rwa [e]⟩

theorem Digits.tight (rep : Digits F D E x y k) (room : Room F E B) (pos : 0 < k) :
    x < B ∧ k < B := by
  obtain ⟨xp,le,add,prod⟩ := rep
  have low := Nat.le_mul_of_pos_right F pos
  have up : F*k ≤ 2*y := by omega
  have much : 2*(x*y) < F*B := by have := room.2.1;omega
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le F)
    calc
      F*x ≤ 2*y*x := Nat.mul_le_mul_right x (low.trans up)
      _ = 2*(x*y) := by ring
      _ < _ := much
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le F)
    exact lt_of_le_of_lt (up.trans (by nlinarith)) much

end BitRace.DigitClass


/-! Two possible multiples after the one-dimensional approximation. -/
namespace BitRace.DigitClass
variable {F D E x y k B s : ℕ} {t : ℤ}

def shift (F E s : ℕ) := s*E%F

def lift (F E s : ℕ) (t : ℤ) (x k : ℕ) : ℤ :=
  s*(x:ℤ)^2-t*x+shift F E s - s*k

theorem exact_lift (rep : Digits F D E x y k) (h : Near F D (2*B) s t) :
    (F:ℤ) ∣ lift F E s t x k := by
  obtain ⟨m,hm⟩ := h.2.2.2.2
  have e : (x:ℤ)+y = D+(F:ℤ)*k := by exact_mod_cast rep.sum
  have z : (x:ℤ)*y+k = E := by exact_mod_cast rep.product
  have w : (shift F E s:ℤ) + (F:ℤ)*(↑(s*E/F):ℤ) = (s:ℤ)*E := by
    exact_mod_cast Nat.mod_add_div (s*E) F
  refine ⟨(s:ℤ)*k*x+m*x-↑(s*E/F),?_⟩
  unfold lift
  linear_combination (s:ℤ)*x*e + x*hm + w - (s:ℤ)*z

theorem bounds (room : Room F E B) (h : Near F D (2*B) s t)
    (small : x < B) (other : k < B) :
    -(F:ℤ) < lift F E s t x k ∧ lift F E s t x k < 2*F := by
  obtain ⟨pos,_,big⟩ := room
  obtain ⟨sp,le,lo,hi,_⟩ := h
  have fp : 0 < F := lt_of_lt_of_le (by positivity) big
  have c : shift F E s < F := Nat.mod_lt _ fp
  have cap : 2*(s*x^2) ≤ F := by
    refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul le
      (Nat.pow_le_pow_left small.le 2))) ?_
    nlinarith
  have bot : 2*(s*k) ≤ F := by
    have kk : k ≤ B^2 := other.le.trans (Nat.le_self_pow (by decide) B)
    refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul le kk)) ?_
    nlinarith
  have l : 2*((s:ℤ)*k) ≤ F := by exact_mod_cast bot
  have r : 2*((s:ℤ)*x^2) ≤ F := by exact_mod_cast cap
  have ht : -(F:ℤ) < 2*(t*x) ∧ 2*(t*x) < F := by
    push_cast at lo hi
    have lt : (x:ℤ) < B := by exact_mod_cast small
    have nz : (0:ℤ) < F := by exact_mod_cast fp
    rcases le_total t 0 with neg|nonneg
    · constructor
      · nlinarith [mul_le_mul_of_nonpos_left lt.le neg]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg x)]
    · constructor
      · nlinarith [mul_nonneg nonneg (Int.natCast_nonneg x)]
      · nlinarith [mul_le_mul_of_nonneg_left lt.le nonneg]
  have u : (0:ℤ) ≤ s*(x:ℤ)^2 := by positivity
  have v : (0:ℤ) ≤ (s:ℤ)*k := by positivity
  unfold lift
  omega

theorem branch (rep : Digits F D E x y k) (room : Room F E B)
    (h : Near F D (2*B) s t) (pos : 0 < k) :
    lift F E s t x k = 0 ∨ lift F E s t x k = F := by
  obtain ⟨l,r⟩ := rep.tight room pos
  obtain ⟨lo,hi⟩ := bounds room h l r
  obtain ⟨m,e⟩ := exact_lift rep h
  have fp : (0:ℤ) < F := by
    have a := room.1
    have b := room.2.2
    exact_mod_cast lt_of_lt_of_le (by positivity) b
  have mlo : -1 < m := by nlinarith
  have mhi : m < 2 := by nlinarith
  rcases (show m = 0 ∨ m = 1 by omega) with zero|one
  · left;rw [e,zero,mul_zero]
  · right;rw [e,one,mul_one]

end BitRace.DigitClass
