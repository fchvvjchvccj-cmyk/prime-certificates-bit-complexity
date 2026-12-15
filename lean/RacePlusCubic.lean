import RacePlusTrace

/-! 已认证二幂的正负余类只需检查一个判别式。
    用偶数乘积取整，最后回乘核对，避免把下取整平方根当成精确根。 -/

namespace BitRace.PlusTrace

variable {n d e F u x y s a : ℕ}

def prodGuess (F u : ℕ) := 2*((u+F)/(2*F))

def hit (n F u : ℕ) : Bool :=
  let P := prodGuess F u
  let D := Nat.sqrt ((u-F*P + (F*P-u))^2+4*P)
  let l := F*((D+F*P-u)/2)+1
  let r := F*((D+u-F*P)/2)-1
  decide (1 < l ∧ 1 < r ∧ n = l*r)

theorem composite {l r : ℕ} (hl : 1 < l) (hr : 1 < r) (he : n = l*r) : ¬ n.Prime := by
  intro hp
  have hd := (Nat.dvd_prime hp).mp (show l ∣ n from ⟨r,he⟩)
  have : l < n := he.symm ▸ lt_mul_of_one_lt_right (by omega) hr
  omega

theorem hit_sound (hh : hit n F u = true) : ¬ n.Prime := by
  simp only [hit,decide_eq_true_eq] at hh
  exact composite hh.1 hh.2.1 hh.2.2

theorem guess (hf : 4 ≤ F) (he : Even F) (ho : Odd u) (hu : u < F^2)
    (hx : 0 < x) (hy : 0 < y) (eq : u+x = F*(x*y)+y) : prodGuess F u = x*y := by
  have hp : x*y < F+1 := by
    have h₁ : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
    by_contra! h
    nlinarith [Nat.mul_le_mul_left F h]
  have hx' : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
  have hy' : y ≤ x*y := Nat.le_mul_of_pos_left _ hx
  have ht : Even (x*y) := by
    obtain ⟨j,hj⟩ := he.mul_right (x*y)
    obtain ⟨k,hk⟩ := ho
    rcases Nat.even_or_odd x with h|h
    · exact h.mul_right _
    · obtain ⟨z,hz⟩ := h
      exact Even.mul_left (show Even y by rw [Nat.even_iff]; omega) _
  obtain ⟨k,hk⟩ := ht
  have hg : (u+F)/(2*F) = k := by
    have h₁ : k*(2*F) = F*(x*y) := by rw [hk]; ring
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le (by omega)]
      omega
  rw [prodGuess,hg,two_mul,← hk]

theorem detected (hf : 4 ≤ F) (he : Even F) (ho : Odd u) (hu : u < F^2)
    (hn : n+1 = F*u) (hx : 0 < x) (hy : 0 < y)
    (eq : n = (F*x+1)*(F*y-1)) : hit n F u = true := by
  have h₀ : 4 ≤ F*y := hf.trans (Nat.le_mul_of_pos_right _ hy)
  have h₁ : 4 ≤ F*x := hf.trans (Nat.le_mul_of_pos_right _ hx)
  have hm : u+x = F*(x*y)+y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < F)
    rw [mul_add,← hn,eq]
    have hs : F*y-1+1 = F*y := by omega
    nlinarith [congrArg (fun t => (F*x+1)*t) hs]
  have hr : (u-F*(x*y)+(F*(x*y)-u))^2+4*(x*y) = (x+y)^2 := by
    rcases le_total x y with h|h
    · have hd : u-F*(x*y)+(F*(x*y)-u)+x=y := by omega
      nlinarith [congrArg (fun t : ℕ => t^2) hd]
    · have hd : u-F*(x*y)+(F*(x*y)-u)+y=x := by omega
      nlinarith [congrArg (fun t : ℕ => t^2) hd]
  simp only [hit,guess hf he ho hu hx hy hm,hr,Nat.sqrt_eq',decide_eq_true_eq]
  rw [show (x+y+F*(x*y)-u)/2=x by omega,show (x+y+u-F*(x*y))/2=y by omega]
  exact ⟨by omega,by omega,eq⟩

theorem split (hn : n+1 = F*u) (hd : 1 < d) (he : 1 < e) (h : n=d*e)
    (sign : F ∣ d-1 ∨ F ∣ d+1) :
    ∃ x y, 0 < x ∧ 0 < y ∧ n = (F*x+1)*(F*y-1) := by
  have hz : n+1 ≡ 0 [MOD F] := Nat.modEq_zero_iff_dvd.mpr ⟨u,hn⟩
  rw [h] at hz
  rcases sign with hpos|hneg
  · have hm := ((Nat.modEq_iff_dvd' hd.le).mpr hpos).mul_right e
    rw [one_mul] at hm
    obtain ⟨x,hx⟩ := hpos
    obtain ⟨y,hy⟩ := Nat.modEq_zero_iff_dvd.mp ((hm.add_right 1).trans hz)
    have h₁ : 0 < x := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hx; omega
    have h₂ : 0 < y := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hy; omega
    exact ⟨x,y,h₁,h₂,by rw [← hx,← hy];simpa [Nat.sub_add_cancel hd.le] using h⟩
  · have hm := (Nat.modEq_zero_iff_dvd.mpr hneg).mul_right e
    rw [add_mul,one_mul,zero_mul] at hm
    have hp := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (d*e)) (hz.trans hm.symm)
    obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' he.le).mp hp
    obtain ⟨y,hy⟩ := hneg
    have h₁ : 0 < x := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hx; omega
    have h₂ : 0 < y := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hy; omega
    exact ⟨x,y,h₁,h₂,by rw [← hx,← hy,mul_comm];simpa [Nat.sub_add_cancel he.le] using h⟩

theorem criterion (hn : n+1 = 2^(s+2)*u) (hodd : Odd n) (ho : Odd u)
    (hu : u < (2^(s+2))^2) (hg : Gate n a s u) :
    n.Prime ↔ hit n (2^(s+2)) u = false := by
  constructor
  · intro hp
    exact Bool.eq_false_iff.mpr (fun h => hit_sound h hp)
  intro h
  have hf : 4 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ s+2)
  have he : Even ((2:ℕ)^(s+2)) := by rw [pow_succ];exact even_two.mul_left _
  have h₁ : 1 < n := by
    have := Nat.le_mul_of_pos_right ((2:ℕ)^(s+2)) (show 0 < u by obtain ⟨j,hj⟩ := ho; omega)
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
  obtain ⟨x,y,hx,hy,heq⟩ := split hn hd.one_lt h₃ he' (forces hd h₂ ⟨e,he'⟩ hg)
  exact Bool.false_ne_true (h.symm.trans (detected hf he ho hu hn hx hy heq))

end BitRace.PlusTrace
