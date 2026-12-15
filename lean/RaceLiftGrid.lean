import RaceLiftForce

/-! 将候选窗口从二幂推广到已认证的任意偶模数。
    只根据整除方向决定前驱或后继，认证过程可独立替换。 -/
namespace BitRace.PlusTrace.Lift
open Band

variable {n F u H s r w : ℕ}

theorem plusSound (hf : 4 ≤ F) (he : Even F) (hn : n+1=F*u) (hodd : Odd n)
    (ho : Odd u) (hh : 0 < H) (hu : u < (F*H)^2)
    (rule : ∀ d : ℕ, d.Prime → 2 < d → d ∣ n → F ∣ d-1 ∨ F ∣ d+1)
    (h : sieve n F u H = false) : n.Prime := by
  have h₁ : 1 < n := by
    have := Nat.le_mul_of_pos_right F (show 0 < u by obtain ⟨j,hj⟩ := ho; omega)
    omega
  by_contra hc
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ n := Nat.minFac_dvd _
  have hs : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have h₂ : 2 < d := lt_of_le_of_ne hd.two_le (by intro heq;exact hodd.not_two_dvd_nat (heq.symm ▸ hv))
  obtain ⟨e,he'⟩ := hv
  have h₃ : 1 < e := by
    by_contra! hle
    have := Nat.mul_le_mul_left d hle
    nlinarith
  obtain ⟨x,y,hx,hy,heq⟩ := split hn hd.one_lt h₃ he' (rule d hd h₂ ⟨e,he'⟩)
  exact Bool.false_ne_true (h.symm.trans (catchFactor hf he ho hh hu hn hx hy heq))

theorem minusSound (hf : 0 < F) (he : Even F) (hn : n=F*u+1) (ho : Odd n)
    (hu : Odd u) (hh : 0 < H) (hc : u < (F*H)^2)
    (rule : ∀ d : ℕ, d.Prime → 2 < d → d ∣ n → F ∣ d-1)
    (hs : Minus.sieve n F u H = false) : n.Prime := by
  have hn₁ : 1 < n := by
    have h : 0 < u := by obtain ⟨i,hi⟩ := hu;omega
    rw [hn];have : 0 < F*u := by positivity
    omega
  by_contra bad
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ n := Nat.minFac_dvd _
  have hl : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) bad
  have hd₂ : 2 < d := lt_of_le_of_ne hd.two_le (by intro h;exact ho.not_two_dvd_nat (h.symm ▸ hv))
  have hdv := rule d hd hd₂ hv
  obtain ⟨r,hr⟩ := hv
  have hr₁ : 1 < r := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    nlinarith
  have hm : 1 ≡ n [MOD F] := (Nat.modEq_iff_dvd' hn₁.le).mpr (by rw [hn,Nat.add_sub_cancel];exact dvd_mul_right _ _)
  have hx := ((Nat.modEq_iff_dvd' hd.one_lt.le).mpr hdv).mul_right r
  rw [one_mul,← hr] at hx
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' hr₁.le).mp (hm.trans hx.symm)
  obtain ⟨x,hx⟩ := hdv
  have hx₀ : 0 < x := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hx;omega
  have hy₀ : 0 < y := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hy;omega
  have eq : n = (F*x+1)*(F*y+1) := by
    change d-1=F*x at hx
    rw [← hx,← hy,Nat.sub_add_cancel hd.one_lt.le,Nat.sub_add_cancel hr₁.le,← hr]
  exact Bool.false_ne_true (hs.symm.trans (Minus.caught hf hh he hu hc hn hx₀ hy₀ eq))

def width (s r w : ℕ) := span (s+2) (w/3^(r+1)/3^(r+1))

theorem widthPos (s r w : ℕ) : 0 < width s r w := by unfold width span;positivity

theorem fits (s r w : ℕ) : w < (scale s r * width s r w)^2 := by
  have ht := enough (s+2) (w/3^(r+1)/3^(r+1))
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by positivity)] at ht
  unfold scale width
  convert ht using 1
  ring

theorem shrink (s r w : ℕ) : width s r w ≤ span (s+2) (3^(r+1)*w) := by
  have ht : w/3^(r+1)/3^(r+1) ≤ 3^(r+1)*w :=
    (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have := Nat.size_le_size ht
  unfold width span
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scaleInfo (s r : ℕ) : 4 ≤ scale s r ∧ Even (scale s r) := by
  have hf : 4 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ s+2)
  refine ⟨hf.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^(r+1))),?_⟩
  unfold scale
  rw [pow_succ]
  exact (even_two.mul_left _).mul_right _

end BitRace.PlusTrace.Lift
