import RaceBand

/-! 小系数显式试除，剩余的积只需 H 个偶数候选。 -/
namespace BitRace.PlusTrace.Band

open Prefix Route

variable {n F u H x y s : ℕ}

def proper (n d : ℕ) := decide (1 < d ∧ d < n ∧ d ∣ n)
def small (n F H : ℕ) :=
  (List.range (H-1)).any fun i =>
    proper n (F*(i+1)+1) || proper n (F*(i+1)-1)
def sieve (n F u H : ℕ) := small n F H || window n F u H

theorem single (n F u : ℕ) : sieve n F u 1 = hit n F u := by
  simp [sieve,small,old]

theorem clear (hp : n.Prime) : sieve n F u H = false := by
  have h (d : ℕ) : proper n d = false := by
    simp only [proper,decide_eq_false_iff_not]
    rintro ⟨hl,hr,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hp' (P : ℕ) : probe n F u P = false := by
    simp only [probe,decide_eq_false_iff_not]
    exact fun ⟨hl,hr,he⟩ => composite hl hr he hp
  simp [sieve,small,h,window,hp']

theorem catchFactor (hf : 4 ≤ F) (he : Even F) (ho : Odd u)
    (hh : 0 < H) (hu : u < (F*H)^2) (hn : n+1 = F*u)
    (hx : 0 < x) (hy : 0 < y) (eq : n = (F*x+1)*(F*y-1)) :
    sieve n F u H = true := by
  have hl : 1 < F*x+1 := by have := Nat.le_mul_of_pos_right F hx;omega
  have hr : 1 < F*y-1 := by have := Nat.le_mul_of_pos_right F hy;omega
  rw [sieve,Bool.or_eq_true]
  by_cases ax : x < H
  · left
    have ht : F*x+1 < n := eq.symm ▸ lt_mul_of_one_lt_right (by omega) hr
    have hd : F*x+1 ∣ n := ⟨_,eq⟩
    apply List.any_eq_true.mpr
    refine ⟨x-1,List.mem_range.mpr (by omega),?_⟩
    simp [proper,Nat.sub_add_cancel hx,hl,ht,hd]
  by_cases ay : y < H
  · left
    have ht : F*y-1 < n := eq.symm ▸ lt_mul_of_one_lt_left (by omega) hl
    have hd : F*y-1 ∣ n := by rw [eq];exact dvd_mul_left _ _
    apply List.any_eq_true.mpr
    refine ⟨y-1,List.mem_range.mpr (by omega),?_⟩
    simp [proper,Nat.sub_add_cancel hy,hr,ht,hd]
  right
  have hm := relation hf hn hy eq
  obtain ⟨i,hi,hi'⟩ := locate hf he ho hm (narrow hf hh hu (by omega) (by omega) hm)
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_range.mpr hi,by
    rw [hi',Bool.and_eq_true]
    exact ⟨by simp [keepPlus (show 1 ≤ F*y by omega) eq],found hf hx hy hm eq⟩⟩

theorem criterionWide {a : ℕ} (hn : n+1 = 2^(s+2)*u) (hodd : Odd n) (ho : Odd u)
    (hh : 0 < H) (hu : u < (2^(s+2)*H)^2) (hg : Gate n a s u) :
    n.Prime ↔ sieve n (2^(s+2)) u H = false := by
  refine ⟨fun hp => clear hp,fun h => ?_⟩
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
  exact Bool.false_ne_true (h.symm.trans (catchFactor hf he ho hh hu hn hx hy heq))

end BitRace.PlusTrace.Band
