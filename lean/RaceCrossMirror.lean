import RaceCrossChoice

/-! 当 n 模三余一时，真分解的两个因子均余一或均余二。
    对第二种情形补两组小系数，仍复用同一个步长为六的乘积窗口。 -/
namespace BitRace.PlusTrace.Cross.Free
open Band

variable {n F u x y H : ℕ}

def mirror (n F u H : ℕ) :=
  ((List.range (H-1)).any fun i => proper n (F*(3*(i+1))-1)) ||
  ((List.range H).any fun i => proper n (F*((3-u%3)%3+3*i)+1))

def sieve (n F u H : ℕ) :=
  smallGrid n F 3 u H || mirror n F u H || windowGrid n F 3 u H

theorem clear (hp : n.Prime) : sieve n F u H = false := by
  have ht := Cross.clear (F := F) (G := 3) (u := u) (H := H) hp
  rw [screen,Bool.or_eq_false_iff] at ht
  have h (d : ℕ) : proper n d = false := by
    simp only [proper,decide_eq_false_iff_not]
    rintro ⟨hl,hr,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  simp [sieve,mirror,ht.1,ht.2,h]

theorem caught (hf : 4 ≤ F) (he : Even F) (ho : Odd u)
    (hh : 0 < H) (hu : u < (F*(3*H))^2) (hn : n+1 = F*u) (h3 : n%3=1)
    (hx : 0 < x) (hy : 0 < y) (eq : n = (F*x+1)*(F*y-1)) :
    sieve n F u H = true := by
  have hl : 1 < F*x+1 := by have := Nat.le_mul_of_pos_right F hx;omega
  have hr : 1 < F*y-1 := by have := Nat.le_mul_of_pos_right F hy;omega
  have hm := relation hf hn hy eq
  have hf₃ : F%3 ≠ 0 := by
    intro h
    have : 3 ∣ n+1 := hn.symm ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) u
    omega
  have ht := keepPlus (by omega : 1 ≤ F*y) eq
  have hp : 3 ∣ x*y := Nat.dvd_of_mod_eq_zero (by simpa [keep,h3,hf₃] using ht)
  rw [sieve,Bool.or_eq_true,Bool.or_eq_true]
  rcases Nat.prime_three.dvd_mul.mp hp with h|h
  · have hc := Cross.caught hf he ho (by decide : Odd (3:ℕ)) hh hu hn hx hy eq h
    rw [screen,Bool.or_eq_true] at hc
    exact hc.imp Or.inl id
  have hx₃ : x%3=(3-u%3)%3 := by
    have : 3 ∣ F*(x*y) := dvd_mul_of_dvd_right hp _
    omega
  by_cases ax : x < 3*H
  · left;right
    rw [mirror,Bool.or_eq_true]
    right
    have ht : F*x+1 < n := eq.symm ▸ lt_mul_of_one_lt_right (by omega) hr
    have hd : F*x+1 ∣ n := ⟨_,eq⟩
    apply List.any_eq_true.mpr
    exact ⟨x/3,List.mem_range.mpr (by omega),by simp [proper,← hx₃,Nat.mod_add_div,hl,ht,hd]⟩
  by_cases ay : y < 3*H
  · left;right
    rw [mirror,Bool.or_eq_true]
    left
    have ht : F*y-1 < n := eq.symm ▸ lt_mul_of_one_lt_left (by omega) hl
    have hd : F*y-1 ∣ n := by rw [eq];exact dvd_mul_left _ _
    obtain ⟨a,ha⟩ := h
    apply List.any_eq_true.mpr
    exact ⟨a-1,List.mem_range.mpr (by omega),by
      simp [proper,Nat.sub_add_cancel (by omega : 1≤a),← ha,hr,ht,hd]⟩
  right
  obtain ⟨i,hi,hi'⟩ := atIndex hf he ho (by decide : Odd (3:ℕ)) hp hm (narrow hf
    (by omega : 0 < 3*H) hu (by omega) (by omega) hm)
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_range.mpr hi,by
    rw [hi',Bool.and_eq_true]
    exact ⟨keepPlus (by omega) eq,found hf hx hy hm eq⟩⟩

theorem sound (hf : 4 ≤ F) (he : Even F) (hn : n+1=F*u) (hodd : Odd n)
    (ho : Odd u) (hh : 0 < H) (hu : u < (F*(3*H))^2) (h3 : n%3=1)
    (hr : RightRule n F) :
    n.Prime ↔ Free.sieve n F u H = false := by
  refine ⟨fun hp => Free.clear hp,fun h => ?_⟩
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
  exact Bool.false_ne_true (h.symm.trans (Free.caught hf he ho hh hu hn h3 hx hy heq))

open Prefix
variable {s : ℕ}

def basic (n s u : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if Free.sieve n (2^(s+2)) u (width (s+2) u 3) then false
    else if s=0 then true
    else decide (tail (pair (seed (pick n).1 : ZMod n) u).1 s = 0)
  else false

theorem basic_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (h3 : n%3=1) : basic n s u = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hu₀ : 0 < u := by obtain ⟨a,ha⟩ := hu;omega
  have hf : 4 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ s+2)
  have he : Even ((2:ℕ)^(s+2)) := by rw [pow_succ];exact even_two.mul_left _
  have use := Free.sound hf he hn ho hu (show 0 < width (s+2) u 3 from Nat.succ_pos _)
    (covers _ _ (by decide : 0 < 3)) h3
  simp only [basic,dite_eq_left h,fast _ hu₀]
  split
  next hs =>
    have : ¬n.Prime := fun hpr => Bool.false_ne_true ((Free.clear hpr).symm.trans hs)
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

end BitRace.PlusTrace.Cross.Free
