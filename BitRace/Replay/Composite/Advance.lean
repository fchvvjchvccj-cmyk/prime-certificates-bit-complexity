import BitRace.Replay.Composite.Radix

namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine

variable {B : ℕ} [NeZero B] {n f u s p z t a r d : ℕ}

theorem take_digit (m : Mode) (hx : Fits n (frame f u s p z t a r)) :
    Step (program B) n (.read m) (frame f u s p z t a r)
      (some (.pick m (digit B (B^2*z/2^n)) (decide (B^2*t/2^n ≠ 0))))
      (frame f u s p (B^2*z%2^n) (B^2*t%2^n) a r) := by
  refine ⟨hx,?_,?_⟩
  · rw [show (program B).next = jump from rfl]
    simp only [jump,val,raw,frame]
    norm_cast
  · intro j
    rw [val]
    cases j with
    | src | mark => simp only [raw,frame]; norm_cast
    | f => exact same hx .f
    | u => exact same hx .u
    | s => exact same hx .s
    | p => exact same hx .p
    | a => exact same hx .a
    | r => exact same hx .r

theorem finite_search {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {k : ℕ}
    (h : ∀ i ≤ k, P i ↔ Q i) : Nat.findGreatest P k = Nat.findGreatest Q k := by
  induction k with
  | zero => simp [Nat.findGreatest]
  | succ k ih =>
    simp only [Nat.findGreatest, h _ le_rfl, ih (fun i hi => h i (by omega))]

def pickNat (B : ℕ) (m : Mode) (f a r d : ℕ) : ℕ :=
  match m with
  | .div => Digits.quotient (B^2) f r d
  | .mul => 0
  | .root => Digits.rootDigit B a r d

theorem pick_lt (B : ℕ) [NeZero B] (m : Mode) (f a r d : ℕ) :
    pickNat B m f a r d < B^2 := by
  have hb := NeZero.pos B
  have h : B ≤ B^2 := by nlinarith
  cases m
  · exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  · simp only [pickNat]; omega
  · exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)

theorem digit_val {v : ℕ} (h : v < B^2) : (digit B v).val = v := Nat.mod_eq_of_lt h

theorem pick_digit (m : Mode) (l : Bool) (hx : Fits n (frame f u s p z t a r))
    (hd : d < B^2) :
    Step (program B) n (.pick m (digit B d) l) (frame f u s p z t a r)
      (some (.save m (digit B d) (digit B (pickNat B m f a r d)) l))
      (frame f u s p z t a r) := by
  refine ⟨hx,?_,fun j => by rw [val]; exact same hx j⟩
  rw [show (program B).next = jump from rfl]
  simp only [jump,chooseDigit,val,raw,pos_iff]
  cases m
  · simp only [pickNat,Digits.quotient]
    congr 3
    apply finite_search
    intro i hi
    have hb : 0 < B^2 := pow_pos (NeZero.pos B) _
    rw [digit_val hd,digit_val (show i < B^2 by omega)]
    simp only [diff,frame,sub_nonneg]
    norm_cast
  · simp [pickNat,Nat.findGreatest]
  · simp only [pickNat,Digits.rootDigit]
    congr 3
    apply finite_search
    intro i hi
    have hb := NeZero.pos B
    rw [digit_val hd,digit_val (show i < B^2 by exact lt_of_lt_of_le (by omega : i < B) (by nlinarith))]
    simp only [diff,frame,sub_nonneg]
    norm_cast

/-- 一个算术阶段的前缀值。乘法和开方均以 a 保存主结果。 -/
def main (m : Mode) (f s v : ℕ) :=
  match m with
  | .div => v/f
  | .mul => v*s
  | .root => v.sqrt

def rest (m : Mode) (f v : ℕ) :=
  match m with
  | .div => v%f
  | .mul => 0
  | .root => v-v.sqrt^2

theorem append_digit (m : Mode) {v : ℕ} (hf : 0 < f) (hd : d < B^2)
    (ha : a = main m f s v) (hr : r = rest m f v) :
    let x := frame f u s p z t a r
    let i := digit B (pickNat B m f a r d)
    let w := B^2*v+d
    raw (.save m (digit B d) i false) x (.inl .a) = (main m f s w : ℤ) ∧
    raw (.save m (digit B d) i false) x (.inl .r) = (rest m f w : ℤ) := by
  have hb := NeZero.pos B
  simp only [raw,frame,diff,digit_val hd,digit_val (pick_lt B m f a r d)]
  cases m with
  | div =>
    simp only [main,rest] at ha hr ⊢
    let i := Digits.quotient (B^2) f r d
    let t := B^2*r+d-i*f
    have h₁ : v = a*f+r := by rw [ha,hr,mul_comm,Nat.div_add_mod]
    obtain ⟨_,he,ht⟩ := Digits.quotient_step (by positivity : 0 < B^2)
      (show r < f by rw [hr]; exact Nat.mod_lt _ hf) hd
    change B^2*r+d = i*f+t at he
    change t < f at ht
    have h₂ : B^2*v+d = (B^2*a+i)*f+t := by rw [h₁]; nlinarith only [he]
    have hq : (B^2*v+d)/f = B^2*a+i :=
      Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
    have hm : (B^2*v+d)%f = t := by
      have := Nat.div_add_mod (B^2*v+d) f
      rw [hq,mul_comm] at this
      omega
    rw [hq,hm]
    have he' : (B:ℤ)^2*r+d = (i:ℤ)*f+t := by exact_mod_cast he
    simp only [pickNat,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    exact ⟨rfl,sub_eq_iff_eq_add.mpr (he'.trans (add_comm _ _))⟩
  | mul =>
    simp only [main,rest] at ha hr ⊢
    rw [ha]
    push_cast
    exact ⟨by ring,trivial⟩
  | root =>
    simp only [main,rest] at ha hr ⊢
    have hl := Nat.sqrt_le v
    have hu := Nat.lt_succ_sqrt v
    rw [← ha] at hl hu hr
    have hh : v = a^2+r := by rw [← sq] at hl; omega
    have hlt : r < 2*a+1 := by nlinarith
    let i := Digits.rootDigit B a r d
    let t := B^2*r+d-i*(2*B*a+i)
    obtain ⟨_,he,ht⟩ := Digits.root_step hb hlt hd
    change (a^2+r)*B^2+d = (B*a+i)^2+t at he
    rw [← hh,mul_comm v] at he
    have hs : (B^2*v+d).sqrt = B*a+i := by rw [he]; exact Digits.root_final ht
    have eq : B^2*r+d = t+i*(2*B*a+i) := by rw [hh] at he; nlinarith only [he]
    have he' : (B:ℤ)^2*r+d = (t:ℤ)+i*(2*(B:ℤ)*a+i) := by exact_mod_cast eq
    rw [hs,show B^2*v+d-(B*a+i)^2 = t by omega]
    simp only [pickNat,Nat.cast_add,Nat.cast_mul]
    exact ⟨rfl,sub_eq_iff_eq_add.mpr he'⟩

theorem save_digit (m : Mode) (l : Bool) {v : ℕ} (hf : 0 < f) (hd : d < B^2)
    (ha : a = main m f s v) (hr : r = rest m f v)
    (hx : Fits n (frame f u s p z t a r))
    (hm : main m f s (B^2*v+d) < 2^n) (ht : rest m f (B^2*v+d) < 2^n) :
    Step (program B) n (.save m (digit B d) (digit B (pickNat B m f a r d)) l)
      (frame f u s p z t a r) (some (if l then .endOf m else .read m))
      (frame f u s p z t (main m f s (B^2*v+d)) (rest m f (B^2*v+d))) := by
  refine ⟨hx,rfl,?_⟩
  intro j
  rw [val]
  have h := append_digit (u := u) (p := p) (z := z) (t := t) m hf hd ha hr
  cases j with
  | f => exact same hx .f
  | u => exact same hx .u
  | s => exact same hx .s
  | p => exact same hx .p
  | src => exact same hx .src
  | mark => exact same hx .mark
  | a => exact mod_of_eq h.1 hm
  | r => exact mod_of_eq h.2 ht

end BitRace.Replay.Composite.Radix
