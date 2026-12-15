import Mathlib

/-! 二幂 n+1 支路。执行中只用模 n 的两个相邻迹，
    代数闭包中的两个根仅用于证明模每个素因子的阶。 -/

namespace BitRace.PlusTrace

variable {K : Type} [Field K] {x y : K} {s k u n d : ℕ}

def pair {R : Type} [CommRing R] (a : R) (j : ℕ) : R × R :=
  if j = 0 then (2,a) else
    let t := pair a (j/2)
    let m := t.1*t.2-a
    if j%2 = 0 then (t.1^2-2,m) else (m,t.2^2-2)
termination_by j
decreasing_by omega

theorem pair_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (j : ℕ) :
    f (pair a j).1 = (pair (f a) j).1 ∧ f (pair a j).2 = (pair (f a) j).2 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j = 0
    · simp [h,pair,map_ofNat]
    obtain ⟨ha,hb⟩ := ih (j/2) (by omega)
    have hs {D : Type} [CommRing D] (b : D) :
        pair b j = (let t := pair b (j/2)
                    let m := t.1*t.2-b
                    if j%2 = 0 then (t.1^2-2,m) else (m,t.2^2-2)) := by
      rw [pair,ite_eq_right h]
    rw [hs a,hs (f a)]
    dsimp only
    split <;> simp [ha,hb,map_ofNat]

theorem square (h : x*y = 1) (j : ℕ) :
    (x^j+y^j)^2-2 = x^(2*j)+y^(2*j) := by
  have ht : x^j*y^j = 1 := by rw [← mul_pow,h,one_pow]
  rw [mul_comm 2 j,pow_mul,pow_mul]
  linear_combination 2*ht

theorem cross (h : x*y = 1) (j : ℕ) :
    (x^j+y^j)*(x^(j+1)+y^(j+1))-(x+y) = x^(2*j+1)+y^(2*j+1) := by
  have ht : x^j*y^j = 1 := by rw [← mul_pow,h,one_pow]
  rw [mul_comm 2 j,pow_succ,pow_succ y,pow_succ x (j*2),pow_succ y (j*2),pow_mul,pow_mul]
  linear_combination (x+y)*ht

theorem pair_eq (h : x*y = 1) (j : ℕ) :
    pair (x+y) j = (x^j+y^j,x^(j+1)+y^(j+1)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [pair]
    split
    next hj => subst j; simp; norm_num
    next hj =>
      rw [ih (j/2) (by omega)]
      dsimp only
      rw [cross h]
      split
      next he =>
        rw [square h,show 2*(j/2) = j by omega]
      next he =>
        rw [square h,show 2*(j/2)+1 = j by omega,show 2*(j/2+1)=j+1 by omega]

theorem dyadic (h₂ : (2:K) ≠ 0) (h : x^(2^s*u) = -1) (hk : x^k = 1) :
    2^(s+1) ∣ k := by
  induction s generalizing x k
  all_goals
    have he : Even k := by
      rcases Nat.even_or_odd k with h'|h'
      · exact h'
      have ht : (-1:K)^k = 1 := by rw [← h,← pow_mul,mul_comm,pow_mul,hk,one_pow]
      rw [h'.neg_one_pow] at ht
      exact (h₂ (by linear_combination -ht)).elim
    obtain ⟨j,rfl⟩ := he
    rw [← two_mul]
  case zero => exact dvd_mul_right _ _
  case succ s ih =>
    rw [pow_succ']
    apply Nat.mul_dvd_mul_left
    apply ih (x := x^2)
    · rw [← pow_mul,← mul_assoc,← pow_succ']
      exact h
    · rw [← pow_mul,two_mul]
      exact hk

def Gate (n a s u : ℕ) : Prop := (pair (a : ZMod n) (2^s*u)).1 = 0

theorem forces {a : ℕ} (hd : d.Prime) (hd₂ : 2 < d) (hv : d ∣ n)
    (hg : Gate n a s u) : 2^(s+2) ∣ d-1 ∨ 2^(s+2) ∣ d+1 := by
  have : Fact d.Prime := ⟨hd⟩
  let L := AlgebraicClosure (ZMod d)
  let A := (a : L)
  have h₂ : (2:L) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := L) (n := 2), Ne, CharP.cast_eq_zero_iff L d]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hd₂
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4) (by decide : 0 < 2)
  let v := (A+r)/2
  let w := (A-r)/2
  have hvw : v*w = 1 := by
    unfold v w
    field_simp
    linear_combination -hr
  have hsum : v+w = A := by unfold v w; field_simp; ring
  have hf : A^d = A := by
    have hi := congrArg (algebraMap (ZMod d) L) (ZMod.pow_card (a : ZMod d))
    simpa only [map_pow,map_natCast] using hi
  have he : (pair A (2^s*u)).1 = 0 := by
    let f := (algebraMap (ZMod d) L).comp (ZMod.castHom hv (ZMod d))
    have hm := (pair_map f (a : ZMod n) (2^s*u)).1
    unfold Gate at hg
    rw [hg,map_zero,map_natCast] at hm
    exact hm.symm
  rw [← hsum,pair_eq hvw] at he
  change v^(2^s*u)+w^(2^s*u) = 0 at he
  have hneg : v^(2^(s+1)*u) = -1 := by
    rw [pow_succ',mul_assoc,mul_comm 2,pow_mul]
    have ht : v^(2^s*u)*w^(2^s*u) = 1 := by rw [← mul_pow,hvw,one_pow]
    linear_combination v^(2^s*u)*he - ht
  rw [← hsum,add_pow_char] at hf
  have hvd : v^d*w^d = 1 := by rw [← mul_pow,hvw,one_pow]
  have hcase : (v^d-v)*(v^d-w) = 0 := by
    linear_combination v^d*hf - hvd + hvw
  rcases mul_eq_zero.mp hcase with hh|hh
  · left
    apply dyadic h₂ hneg
    have hv₀ := left_ne_zero_of_mul_eq_one hvw
    apply mul_right_cancel₀ hv₀
    rw [← pow_succ,Nat.sub_add_cancel hd.one_lt.le,one_mul]
    exact sub_eq_zero.mp hh
  · right
    apply dyadic h₂ hneg
    rw [pow_succ,sub_eq_zero.mp hh,mul_comm,hvw]

end BitRace.PlusTrace
