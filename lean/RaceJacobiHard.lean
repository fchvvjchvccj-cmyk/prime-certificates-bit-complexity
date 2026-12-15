import RaceJacobiCost

/-! 模 24 余 23 的可达合数。使 n+1 为平方，并使它被给定表中的
    所有小素数整除，从而 n 自身没有这些小因子。 -/

namespace BitRace.PlusTrace.Strip

open Finset Prefix Route

variable {L d x k n u e j : ℕ}

def wheel (L : ℕ) := ∏ i ∈ range (L+2), (2*i+1)

theorem wheel_odd (L : ℕ) : Odd (wheel L) := by
  induction L with
  | zero => exact ⟨1,by decide⟩
  | succ L ih =>
    rw [wheel,show L+1+2=L+2+1 by omega,prod_range_succ]
    exact ih.mul ⟨L+2,rfl⟩

theorem wheel_dvd (hd : Odd d) (hb : d ≤ L+3) : d ∣ wheel L := by
  obtain ⟨i,hi⟩ := hd
  rw [hi]
  exact dvd_prod_of_mem (fun i : ℕ => 2*i+1) (mem_range.mpr (by omega : i<L+2))

theorem plus_ones (h : n+1 = 2^e*u) (ho : Odd u) : ones n.bits = e := by
  obtain ⟨z,hz,he⟩ := factor n
  have unique (i j a b : ℕ) (ha : Odd a) (eq : 2^i*a = 2^j*b) : j ≤ i := by
    by_contra! hh
    obtain ⟨c,hc⟩ := pow_dvd_pow (2:ℕ) (by omega : i+1 ≤ j)
    rw [hc,pow_succ,mul_assoc,mul_assoc] at eq
    exact ha.not_two_dvd_nat ⟨c*b,Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^i) eq⟩
  exact le_antisymm (unique _ _ _ _ ho (h.symm.trans he)) (unique _ _ _ _ hz (he.symm.trans h))

theorem miss (n : ℕ) (h : u < 2^e) : hit n (2^e) u = false := by
  have ht : prodGuess (2^e) u = 0 := by
    rw [prodGuess,Nat.div_eq_of_lt (by omega),mul_zero]
  simp only [hit,ht,mul_zero,Nat.sub_zero,Nat.zero_sub,add_zero,Nat.sqrt_eq']
  simp

/-- 差值的低零串长度和奇部。 -/
theorem gap (hn : n+1 = 2^e*u) (hu : Odd u) (hj : 1 ≤ j) (hl : j+2 ≤ e) :
    let a := top n j
    Odd a ∧ 1 < a ∧ a < n ∧ n-a = 2^(e-j)*(u*rep j) ∧ Odd (u*rep j) := by
  let v := 2^(e-j)*u
  have hv : 2 ∣ v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have ht : 2 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hh : n+1 = v*2^j := by
    rw [hn,show v = 2^(e-j)*u from rfl,mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega : j ≤ e)]
  have hp : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hh;omega)
  have ha : top n j = v-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul];omega
    · rw [Nat.sub_add_cancel hp];omega
  have hd : n-top n j = 2^(e-j)*(u*rep j) := by
    rw [ha,← mul_assoc,rep,Nat.mul_sub,mul_one]
    change n-(v-1) = v*2^j-v
    omega
  have ho : Odd (rep j) := by
    have : 2 ∣ rep j + 1 := by rw [inc];exact dvd_pow_self _ (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hgt : 2 < v := by
    have h₄ : 4 ∣ v := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (by omega : 2 ≤ e-j)) _
    omega
  have hnn : v*2 ≤ n+1 := by rw [hh]; exact Nat.mul_le_mul_left v ht
  exact ⟨Nat.odd_iff.mpr (by omega),by omega,by omega,hd,hu.mul ho⟩

structure Hard (L k n u e j : ℕ) : Prop where
  composite : ¬ n.Prime
  avoid : ∀ d : ℕ, d.Prime → d ∣ n → L < d
  large : 200+100*u.size ≤ k
  width : 2*k ≤ n.size ∧ n.size ≤ 2*k+3*u.size
  residue : n%24 = 23
  split : n+1 = 2^e*u
  odd : Odd u
  suffix : ones n.bits = e
  flag : usePlus n.bits = true
  noHit : hit n (2^e) u = false
  mid : ((n-1).size-1)/2 = j
  limits : k ≤ j ∧ j+k ≤ e

theorem supply23 (L : ℕ) : ∃ k n u e j, L ≤ k ∧ Hard L k n u e j := by
  let w := wheel L
  let u := w^2
  let k := L+200+100*u.size
  let e := 2*(k+u.size)
  let z := 2^(k+u.size)*w
  let n := z^2-1
  let j := ((n-1).size-1)/2
  have hw : 3 ∣ w := wheel_dvd ⟨1,rfl⟩ (by omega)
  have ho : Odd u := (wheel_odd L).pow
  have hp : 0 < w := by
    obtain ⟨i,hi⟩ := wheel_odd L
    change 0 < wheel L
    omega
  have hw₁ : 3 ≤ w := Nat.le_of_dvd hp hw
  have hu : 3 ≤ u := by unfold u;nlinarith
  have hk : 200+100*u.size ≤ k := by unfold k;omega
  have he : e = 2*(k+u.size) := rfl
  have hz : 3 ≤ z := hw₁.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hh : n+1 = z^2 := Nat.sub_add_cancel (by nlinarith)
  have hn : n+1 = 2^e*u := by rw [hh];unfold z e u;rw [mul_pow,← pow_mul,mul_comm 2 (k+_)]
  have h₈ : 8 ∣ n+1 := by rw [hn];exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (by omega : 3 ≤ e)) _
  have h₃ : 3 ∣ n+1 := by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) _
  have hl : 2^e*3 ≤ n+1 := by rw [hn];exact Nat.mul_le_mul_left _ hu
  have hb : e < (n-1).size := Nat.lt_size.mpr (by omega)
  have hbs := Nat.size_le_size (Nat.sub_le n 1)
  have ht : n.size ≤ e+u.size := Nat.size_le.mpr (by
    rw [pow_add]
    exact lt_trans (by omega : n < 2^e*u) (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self u) (by positivity)))
  have hf := plus_ones hn ho
  refine ⟨k,n,u,e,j,by unfold k;omega,?_,?_,hk,⟨by omega,by omega⟩,by omega,hn,ho,hf,
    by rw [usePlus,decide_eq_true_eq,Nat.size_eq_bits_len,hf];omega,
    miss _ (Nat.size_le.mp (by omega : u.size ≤ e)),rfl,by unfold j;omega⟩
  · have hd : n = (z-1)*(z+1) := by rw [Nat.sub_mul,one_mul,mul_add,mul_one,← sq];omega
    exact PlusTrace.composite (by omega) (by omega) hd
  · intro d hd hdv
    by_contra! h
    have hv : d ∣ n+1 := by
      rw [hn]
      by_cases h₂ : d=2
      · subst d; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      exact dvd_mul_of_dvd_right (dvd_pow (wheel_dvd (hd.odd_of_ne_two h₂) (by omega : d ≤ L+3))
        (by decide : 2 ≠ 0)) _
    exact hd.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hdv).mpr hv))

end BitRace.PlusTrace.Strip
