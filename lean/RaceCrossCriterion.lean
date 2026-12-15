import RaceCrossGrid

/-! 与两个阶证据的来源解耦，允许同一后端传入任意互素的 F 和 G。 -/
namespace BitRace.PlusTrace.Cross
open Band

variable {n F G u H d : ℕ}

def LeftRule (n G : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → G ∣ p-1
def RightRule (n F : ℕ) := ∀ p : ℕ, p.Prime → 2 < p → p ∣ n → F ∣ p-1 ∨ F ∣ p+1

theorem inheritLeft (hn : 0 < n) (hl : LeftRule n G) :
    ∀ d : ℕ, d ∣ n → 1 ≡ d [MOD G] := by
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h;have := Nat.eq_zero_of_zero_dvd h;omega
  | one => intro _;rfl
  | prime p hp => exact fun hv => (Nat.modEq_iff_dvd' hp.one_lt.le).mpr (hl p hp hv)
  | mul a b ha hb =>
    intro h
    simpa only [one_mul] using (ha ((dvd_mul_right _ _).trans h)).mul (hb ((dvd_mul_left _ _).trans h))

theorem four (n : ℕ) : RightRule n 4 := by
  intro p hp h₂ _
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

theorem criterion (hf : 4 ≤ F) (he : Even F) (hg : Odd G) (co : G.Coprime F)
    (hn : n+1=F*u) (hodd : Odd n) (ho : Odd u) (hh : 0 < H) (hu : u < (F*(G*H))^2)
    (hl : LeftRule n G) (hr : RightRule n F) :
    n.Prime ↔ screen n F G u H = false := by
  refine ⟨fun hp => clear hp,fun h => ?_⟩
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
  obtain ⟨x,y,hx,hy,heq⟩ := split hn hd.one_lt h₃ he' (hr d hd h₂ ⟨e,he'⟩)
  have ht := inheritLeft (by omega : 0<n) hl (F*x+1) ⟨_,heq⟩
  have hk := (Nat.modEq_iff_dvd' (by omega : 1 ≤ F*x+1)).mp ht
  rw [Nat.add_sub_cancel] at hk
  exact Bool.false_ne_true (h.symm.trans (caught hf he ho hg hh hu hn hx hy heq
    (co.dvd_of_dvd_mul_left hk)))

def width (e u G : ℕ) := (span e u-1)/G+1

theorem ceil (e u : ℕ) (hg : 0 < G) :
    span e u ≤ G*width e u G ∧ G*(width e u G-1) < span e u := by
  have ht : 0 < span e u := by unfold span;positivity
  unfold width
  rw [mul_add,mul_one,Nat.add_sub_cancel]
  have := Nat.mod_add_div (span e u-1) G
  have := Nat.mod_lt (span e u-1) hg
  omega

theorem covers (e u : ℕ) (hg : 0 < G) :
    u < (2^e*(G*width e u G))^2 :=
  (enough e u).trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (ceil e u hg).1) _)

end BitRace.PlusTrace.Cross
