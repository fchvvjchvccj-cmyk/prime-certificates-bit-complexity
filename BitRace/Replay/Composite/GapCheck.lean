import BitRace.Replay.Composite.SquareTest

/-! 在已有二幂因子和商的条件下，仅用位比较排除任意偶间距重复族。 -/
namespace BitRace.Replay.Composite.GapCheck

open Spaced

variable {n u f k j p : ℕ}

inductive Mode
  | seek (even : Bool)
  | top
  | dead
  deriving Fintype

def start : Mode := .seek true

def advance : Mode → Bool → Bool → Mode
  | .seek e, a, b => if a = b then .seek (!e) else if e && a then .top else .dead
  | .top, a, b => if a || b then .dead else .top
  | .dead, _, _ => .dead

def valid : Mode → ℕ → ℕ → Prop
  | .seek e, n, u => ∃ j : ℕ, (j%2 = 0 ↔ e = true) ∧ u < 2^j ∧ n = u+2^j
  | .top, n, u => n = 0 ∧ u = 0
  | .dead, _, _ => False

def digit (n : ℕ) := decide (n%2 = 1)

theorem more (e : Bool) :
    valid (.seek e) n u ↔
      (e = true ∧ n = 1 ∧ u = 0) ∨
      (n%2 = u%2 ∧ valid (.seek (!e)) (n/2) (u/2)) := by
  constructor
  · rintro ⟨j,hj,hu,hn⟩
    cases j with
    | zero => simp only [pow_zero] at hu hn; exact .inl ⟨hj.mp rfl,by omega,by omega⟩
    | succ j =>
      rw [pow_succ] at hu hn
      refine .inr ⟨by omega,j,?_,by omega,by omega⟩
      cases e <;> simp at hj ⊢ <;> omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨hm,j,hj,hu,hn⟩)
    · exact ⟨0,by decide,by decide,by decide⟩
    · refine ⟨j+1,?_,?_,?_⟩
      · cases e <;> simp at hj ⊢ <;> omega
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

theorem step (s : Mode) (n u : ℕ) : valid s n u ↔
    valid (advance s (digit n) (digit u)) (n/2) (u/2) := by
  cases s with
  | dead => rfl
  | top =>
    by_cases hn : n%2 = 1 <;> by_cases hu : u%2 = 1 <;>
      simp [valid,advance,digit,hn,hu] <;> omega
  | seek e =>
    rw [more,advance]
    have he : digit n = digit u ↔ n%2 = u%2 := by simp [digit]; omega
    split
    next h =>
      rw [he] at h
      have ha : ¬ (e = true ∧ n = 1 ∧ u = 0) := by omega
      simp only [ha,false_or,h,true_and]
    next h =>
      rw [he] at h
      simp only [h,false_and,or_false,Bool.and_eq_true,digit,decide_eq_true_eq]
      cases e <;> by_cases hn : n%2 = 1 <;> simp [hn,valid] <;> omega

def Hit (n f u : ℕ) :=
  valid start n u ∧ valid start f 0 ∧ ¬ valid start u 0

theorem sound (hn' : 1 < n) (hf : 1 < f) (eq : n = f*u+1) (h : Hit n f u) : ¬ n.Prime := by
  obtain ⟨⟨j,hj,_,hn⟩,⟨k,hk,_,hF⟩,hu⟩ := h
  rw [zero_add] at hF
  have hl : 1 < u := by
    by_contra! hs
    rcases Nat.eq_zero_or_pos u with hz|hz
    · subst u
      simp only [mul_zero,zero_add] at eq hn
      omega
    · exact hu ⟨0,by decide,by decide,by rw [pow_zero]; omega⟩
  have ht : f+1 < n := by nlinarith
  have hm : (f-1)*n+1 = f*2^j := by
    rw [Nat.sub_mul,one_mul]
    have he : f*n = f*2^j + (n-1) := by
      calc
        _ = f*(u+2^j) := congrArg (f*·) hn
        _ = _ := by rw [mul_add,add_comm,show n-1 = f*u by omega]
    rw [he]
    have hx : 0 < f*2^j := by positivity
    omega
  apply SquareTest.sound (P := SquareTest.family (f-2))
  apply SquareTest.criterion.mpr
  constructor
  · change f-2+1+2*1 < n
    omega
  · refine ⟨2^((k+j)/2),?_⟩
    change (f-2+1)*n+1^2 = _
    have := hj.mpr rfl
    have := hk.mpr rfl
    rw [show f-2+1=f-1 by omega,one_pow,hm,hF,← pow_add,← pow_mul]
    congr 1
    omega

/-- 任意正偶数间距均命中。无需预先固化间距或知道项数的分解。 -/
theorem catches (hk : 0 < k) (hp : 3 ≤ p) :
    let X := 2^(2*k)
    let n := rep X p
    Hit n X ((n-1)/X) := by
  let X := 2^(2*k)
  let u := rep X (p-1)
  have hX : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have he : rep X p = X*u+1 := by
    unfold u
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep]
  have hu : 1 < u := (one_lt_pow₀ hX (by omega : p-1-1 ≠ 0)).trans_le
    (bounds hX (by omega : 1 ≤ p-1)).1
  have hm : (X-1)*u+1 = X^(p-1) := geom hX _
  have h₁ : u < X^(p-1) := by
    have := Nat.le_mul_of_pos_left u (show 0 < X-1 by omega)
    omega
  have h₂ : rep X p = u+X^(p-1) := by
    rw [he,← hm,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left u (show 0 < X by omega)
    omega
  have ho : u%2 = 1 := by
    have hv : ∃ r, u = X*r+1 := by
      refine ⟨rep X (p-2),?_⟩
      unfold u
      rw [show p-1=p-2+1 by omega,rep]
    obtain ⟨r,hr⟩ := hv
    have hd : 2 ∣ X*r := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 2*k ≠ 0)) _
    omega
  change Hit (rep X p) X ((rep X p-1)/X)
  rw [show (rep X p-1)/X = u by rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]]
  refine ⟨⟨2*k*(p-1),?_,?_,?_⟩,⟨2*k,by simp,by positivity,by simp [X]⟩,?_⟩
  · simp [mul_assoc]
  · rw [pow_mul]; exact h₁
  · rw [pow_mul]; exact h₂
  · rintro ⟨j,_,_,hj⟩
    cases j with
    | zero => simp at hj; omega
    | succ j => rw [pow_succ] at hj; omega

end BitRace.Replay.Composite.GapCheck
