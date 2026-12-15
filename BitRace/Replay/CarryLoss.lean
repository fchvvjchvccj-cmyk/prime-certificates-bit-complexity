import BitRace.Replay.CarryPower

/-! 丢失若干层二部时，低部不再是 1，而是 s。控制高低两个系数
    以避免 F 进制进位，仍能把所有相容分解压到一个三次式。 -/

namespace BitRace.ShortOrder.Carry

open Replay.Composite

variable {n F x y j L s d t : ℕ}

theorem carry (hf : 0 < F) (hl : 0 < L)
    (top : s^2 ≤ F) (hu : n = F*(F*(F*L)+s)+1) (v : Visible n F) :
    ∃ x y j : ℕ, 0 < x ∧ x ≤ y ∧ 0 < j ∧ x+y = s+F*j ∧ x*y+j = F*L := by
  obtain ⟨x,y,hx,hxy,h⟩ := split_visible hu v
  have eq : F*(F*L)+s = F*(x*y)+(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hf
    nlinarith only [hu,h]
  have lt : x*y < F*L := by
    by_contra! hd
    have m := Nat.mul_le_mul_left F hd
    have z : x+y ≤ s := by omega
    have lt : x*y < s^2 := by nlinarith
    have := Nat.le_mul_of_pos_right F hl
    omega
  have := Nat.mul_le_mul_left F lt.le
  exact ⟨x,y,F*L-x*y,hx,hxy,by omega,by rw [Nat.mul_sub];omega,by omega⟩

theorem loss_equation (hf : 0 < F) (hs : 0 < s) (hl : 0 < L)
    (top : s^2 ≤ F) (high : (2*L)^2 ≤ F) (sparse : (2*s+1)*L ≤ F)
    (hu : n = F*(F*(F*L)+s)+1) (v : Visible n F) :
    ∃ x : ℕ, s < x ∧ L = x^2*(x-s) := by
  obtain ⟨x,y,j,hx,hy,hj,h₁,h₂⟩ := carry hf hl top hu v
  have prod : x+y ≤ x*y+1 := by nlinarith
  have sj : j < L := Nat.lt_of_mul_lt_mul_left (a := F) (by omega)
  have big : F < 2*y := by have := Nat.le_mul_of_pos_right F hj;omega
  have sx : x < 2*L := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    nlinarith only [Nat.mul_lt_mul_of_pos_left big hx,h₂,hj]
  have lo : s*x+j < F := by nlinarith
  have hi : x^2 < F := lt_of_lt_of_le (Nat.pow_lt_pow_left sx (by decide)) high
  have eq : s*x+j+F*(x*j) = x^2+F*L := by nlinarith only [congrArg (fun w => x*w) h₁,h₂]
  have md := congrArg (fun w => w%F) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] at md
  have parts := Nat.eq_of_mul_eq_mul_left hf (show F*(x*j)=F*L by omega)
  have lb : s < x := by nlinarith
  have he : j = x*(x-s) := by rw [Nat.mul_sub,mul_comm x s,← sq];omega
  refine ⟨x,lb,?_⟩
  rw [← parts,he];ring

theorem double_only (high : 2^d < x) (eq : 2^t = x^2*(x-2^d)) :
    x = 2*2^d := by
  have xd : x ∣ 2^t := by rw [eq,sq,mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨i,_,xi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp xd
  rw [xi] at high
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp high
  let q := 2^(i-d)
  have hx : x = 2^d*q := by unfold q;rw [← pow_add,Nat.add_sub_of_le le.le,xi]
  have even : Even q := even_two.pow_of_ne_zero (by omega)
  have ho : Odd (q-1) := by
    have := Nat.even_iff.mp even
    have pos : 0 < q := by unfold q; positivity
    rw [Nat.odd_iff];omega
  have dv : q-1 ∣ 2^t := by
    rw [eq,hx,show 2^d*q-2^d=2^d*(q-1) by rw [Nat.mul_sub,mul_one]]
    exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have := odd_div ho dv
  rw [hx,show q = 2 by omega,mul_comm]

theorem special (high : 2^d < x) (eq : 2^t = x^2*(x-2^d)) :
    t = 3*d+2 := by
  rw [double_only high eq,show 2*2^d-2^d=2^d by omega] at eq
  apply Nat.pow_right_injective (by decide : 1 < (2:ℕ))
  change 2^t = 2^(3*d+2)
  rw [eq,pow_add,mul_comm 3 d,pow_mul]
  ring

/-- 对二部少取得 d 层的真实证据，也能排除相容分解。 -/
theorem reduced {m k : ℕ} (min : 3*d+2 ≤ m) (edge : 2*m ≤ k+3*d)
    (upper : 2*k+7*d+2 ≤ 5*m) (exc : k ≠ 2*m+2) :
    ¬ Visible (sparse m k) (2^(m-d)) := by
  let t := k+3*d-2*m
  have high : (2*2^t)^2 ≤ 2^(m-d) := by
    rw [← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have top : (2*2^d)^2 ≤ 2^(m-d) := by
    rw [← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have st : (2*2^d+1)*2^t ≤ 2^(m-d) := by
    have := Nat.two_pow_pos d
    have := Nat.two_pow_pos t
    rcases le_total (2^d) (2^t) with h|h <;> nlinarith
  have eq : sparse m k = 2^(m-d)*(2^(m-d)*(2^(m-d)*2^t)+2^d)+1 := by
    rw [sparse,mul_add,mul_one,mul_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add,
      show m-d+(m-d+(m-d+t))=m+k by unfold t;omega,show m-d+d=m by omega]
  intro v
  obtain ⟨x,hx,h⟩ := loss_equation (by positivity) (by positivity) (by positivity)
    (by nlinarith : (2^d)^2 ≤ 2^(m-d)) high st eq v
  have := special hx h
  unfold t at this
  omega

end BitRace.ShortOrder.Carry
