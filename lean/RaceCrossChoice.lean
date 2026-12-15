import RaceCrossRoot

/-! 同一份前驱证据有两种用途。若单用它更便宜，整段跳过后继迹。
    模数 F=4 时后继限制对任意奇素因子恒成立，也无需计算迹。 -/
namespace BitRace.PlusTrace.Cross
open Band Prefix

variable {n G u s : ℕ}

def joint (n s u G : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if screen n (2^(s+2)) G u (width (s+2) u G) then false
    else if s=0 then true
    else decide (tail (pair (seed (pick n).1 : ZMod n) u).1 s = 0)
  else false

theorem joint_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hg : Odd G) (hl : LeftRule n G) : joint n s u G = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hp : 0 < G := by obtain ⟨a,ha⟩ := hg;omega
  have hu₀ : 0 < u := by obtain ⟨a,ha⟩ := hu;omega
  have hf : 4 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ s+2)
  have he : Even ((2:ℕ)^(s+2)) := by rw [pow_succ];exact even_two.mul_left _
  have use := criterion hf he hg ((Nat.coprime_two_right.mpr hg).pow_right (s+2))
    hn ho hu (show 0 < width (s+2) u G from Nat.succ_pos _) (covers _ _ hp) hl
  simp only [joint,dite_eq_left h,fast _ hu₀]
  split
  next hs =>
    have : ¬n.Prime := fun hpr => Bool.false_ne_true ((Cross.clear hpr).symm.trans hs)
    simp [this]
  next hs =>
    have hn₀ := Bool.eq_false_iff.mpr hs
    split
    next ht =>
      subst s
      exact iff_of_true rfl ((use (four n)).mpr hn₀)
    next =>
      rw [decide_eq_true_eq]
      refine ⟨fun ht => (use ?_).mpr hn₀,fun hpr => gate hpr hn ho (pick_good hpr h4)⟩
      exact fun _ hd h₂ hv => forces (a := seed (pick n).1) (u := u) hd h₂ hv ht

def front (G v : ℕ) := span 1 (v/G/G)

theorem frontFits (v : ℕ) (hg : 0<G) : v < (2*G*front G v)^2 := by
  have ht := enough 1 (v/G/G)
  rw [Nat.div_lt_iff_lt_mul hg,Nat.div_lt_iff_lt_mul hg] at ht
  unfold front
  convert ht using 1
  ring

def choose (n s u G : ℕ) : Bool :=
  let v := (n-1)/(2*G)
  let H := front G v
  if H ≤ width (s+2) u G then !Minus.sieve n (2*G) v H
  else joint n s u G

theorem choose_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hg : Odd G) (hd : G ∣ n-1) (hl : LeftRule n G) :
    choose n s u G = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hp : 0 < G := by obtain ⟨a,ha⟩ := hg;omega
  have he : 2*G ∣ n-1 :=
    (Nat.coprime_two_right.mpr hg).symm.mul_dvd_of_dvd_of_dvd (by omega) hd
  let v := (n-1)/(2*G)
  have hv : 2*G*v = n-1 := Nat.mul_div_cancel' he
  have hv' : n=2*G*v+1 := by omega
  have hodd : Odd v := by
    rw [mul_assoc] at hv
    exact (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : G*v%2=1))).2
  have hr : ∀ d : ℕ, d.Prime → 2 < d → d ∣ n → 2*G ∣ d-1 := by
    intro d hpr h₂ hdn
    have := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
    exact (Nat.coprime_two_right.mpr hg).symm.mul_dvd_of_dvd_of_dvd (by omega) (hl d hpr hdn)
  unfold choose
  dsimp only
  split
  · rw [Bool.not_eq_true']
    exact ⟨Lift.minusSound (by positivity) (even_two.mul_right _) hv' ho hodd
      (by unfold front span;positivity) (frontFits v hp) hr,fun hpr => Minus.clear hpr⟩
  · exact joint_iff hn h4 hu hg hl

end BitRace.PlusTrace.Cross
