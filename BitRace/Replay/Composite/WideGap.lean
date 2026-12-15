import BitRace.Replay.Composite.Spaced

/-! 轮筛、稀疏筛、交替位筛和自动二幂判别式的共同漏筛族。 -/
namespace BitRace.Replay.Composite.Spaced

open Radix Radix.Pre BitRace.Replay.Composite.Dyadic BitRace.EF.Criterion

variable {m n k y s p : ℕ} [NeZero m]

def guard (m : ℕ) [NeZero m] := Screen.join (Dyadic.guard m) Alternating.filter

def negative (K b : ℕ) := (9*blocks (2*K) b+6)*(36*height K b+2)

theorem negative_miss {u : ℕ} (hk : 3 ≤ k) (hu : 1 < u) (hu' : u%2 = 1) (hc : n.Coprime m)
    (he' : n = 2^k*u+1) (hr : 4*prodKey (2^k) u > sumKey (2^k) u ^ 2) :
    n%2 = 1 ∧ blocked (guard m) n = false ∧ factor n = 2^k ∧
    hit n = false ∧ ∀ K, work K n = negative K n.size := by
  let f := 2^k
  have hf : 0 < f := by unfold f; positivity
  change n = f*u+1 at he'
  have hn : 1 < n := by have := Nat.mul_pos hf (show 0 < u by omega); omega
  have hd : 8 ∣ f := pow_dvd_pow 2 hk
  have ho : n%2 = 1 := by have := dvd_mul_of_dvd_left hd u; omega
  have ha : ¬ Alternating.filter.blocks n := by
    have h : n = 2*(2*(2*(f*u/8)))+1 := by have := dvd_mul_of_dvd_left hd u; omega
    have ht : 0 < f*u/8 := by omega
    intro hl
    have hh := of_decide_eq_true hl
    change n.bits.tail.foldl Alternating.step (some (false,0)) = some (false,2) at hh
    rw [h,Nat.bit1_bits,Nat.bit0_bits _ (by omega),Nat.bit0_bits _ (by omega),
      List.tail_cons,List.foldl_cons,List.foldl_cons] at hh
    change (f*u/8).bits.foldl Alternating.step none = some (false,2) at hh
    rw [Alternating.dead] at hh
    contradiction
  have hz : ¬ Sparse.guard.blocks n := by
    intro h
    obtain ⟨a,_,h₁⟩ := (Sparse.recognize ho).mp (of_decide_eq_true h)
    have hv : u ∣ 2^(3*a) := by
      unfold Late.N at h₁
      exact ⟨f,by rw [mul_comm u f]; omega⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    cases i with
    | zero => simp at hi; omega
    | succ i => rw [hi,pow_succ] at hu'; omega
  have hw : ¬ (guard m).blocks n := by
    rw [guard,Screen.join_iff,Dyadic.guard,Screen.join_iff,Screen.wheel_iff ho]
    simp [ha,hz,Screen.Block,hc,hn.ne']
  have ht : factor n = f := by
    have h : k-1+1 = k := by omega
    exact (unique (r := k-1) (u := u/2) ho hn
      (by rw [h,show 2*(u/2)+1=u by omega]; exact he')).trans (by rw [h])
  have hs : n-1 = f*u := by omega
  have hnr : ¬ ready f u := fun h => hr.not_ge h.1
  refine ⟨ho,by simp [blocked,hn.ne',hw],ht,?_,fun K => ?_⟩
  · rw [hit,output,ht,hs,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hf,
      ite_eq_left rfl,Bool.eq_false_iff]
    exact fun h => hr.not_ge (Radix.hit_iff.mp (Digits.test_iff.mp h)).1
  · rw [work,Pre.cost,passes,ht,hs,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hf,
      ite_eq_left rfl,trips,ite_eq_right hnr,negative]
    ring

theorem misses (hk : 3 ≤ k) (hy : 0 < y) (hc : n.Coprime m)
    (he : n = 2^k*(2^k*y+1)+1) :
    n%2 = 1 ∧ blocked (guard m) n = false ∧ factor n = 2^k ∧
    hit n = false ∧ ∀ K, work K n = negative K n.size := by
  let f := 2^k
  let u := f*y+1
  have hf : 0 < f := by unfold f; positivity
  have hu : 1 < u := by unfold u; have := Nat.mul_pos hf hy; omega
  have he' : n = f*u+1 := he
  have hd : 8 ∣ f := pow_dvd_pow 2 hk
  have hu' : u%2 = 1 := by unfold u; have := dvd_mul_of_dvd_left hd y; omega
  apply negative_miss hk hu hu' hc he'
  change 4*prodKey f u > sumKey f u ^ 2
  have hs' : u-1 = f*y := by unfold u; omega
  rw [prodKey,sumKey,hs',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hf]
  norm_num
  omega

theorem family (m s b : ℕ) [NeZero m] (hs : Odd s) :
    ∃ p n : ℕ, b < p ∧ p < n.size ∧ n = rep (2^(8*s)) p ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ blocked (guard m) n = false ∧ factor n = 2^(8*s) ∧
      hit n = false ∧ (∀ K, work K n = negative K n.size) ∧
      let a := 2^ShortWord.width n.size
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧ p ≤ orderOf (a : ZMod n) ∧
      orderOf (a : ZMod n)^3 ≤ n := by
  obtain ⟨t,l,hl,hm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  have h₀ := Nat.odd_iff.mp hs
  let k := 8*s
  let x := 2^k
  have hk : 8 ≤ k := by unfold k; omega
  have hx : 256 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hc := Nat.coprime_two_left.mpr (hs.mul hl)
  obtain ⟨p,hp,hb,hd⟩ := choose (show 1 < x by omega) (by have := Nat.odd_iff.mp (hs.mul hl); omega : 0 < s*l) (hc.pow_left k) (b+x)
  let n := rep x p
  have hn : n = x*(x*rep x (p-2)+1)+1 := by
    unfold n
    conv => lhs; arg 2; rw [show p = p-2+1+1 by omega]
    rw [rep,rep]
  have hy : 0 < rep x (p-2) :=
    lt_of_lt_of_le (by positivity) (bounds (by omega : 1 < x) (by omega : 1 ≤ p-2)).1
  have h₈ : 8 ∣ n-1 := by
    rw [hn,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ k by omega)) _
  have hco : n.Coprime m := by
    rw [hm,Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right t,
      Nat.Coprime.of_dvd_right ((dvd_mul_left l s).trans hd)
        ((Nat.coprime_self_sub_right (show 1 ≤ n by omega)).mpr (by simp))⟩
  have hks : k ∣ n-1 := (show Nat.Coprime 8 s from (Nat.coprime_two_left.mpr hs).pow_left 3
    ).mul_dvd_of_dvd_of_dvd h₈ ((dvd_mul_right s l).trans hd)
  have hkp : k*p ∣ n-1 := by
    have hkl : k < p := Nat.lt_two_pow_self.trans (show 2^k < p by omega)
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkl)).symm
      |>.mul_dvd_of_dvd_of_dvd hks (prime_dvd (by omega : 1 < x) hp (by omega))
  obtain ⟨ho,hw,hf,hh,ht⟩ := misses (by omega : 3 ≤ k) hy hco hn
  have hi : p < n.size := by
    rw [show n = rep (2^k) p by rfl,size_eq (by omega) (by omega)]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hcp : ¬ n.Prime := by
    change ¬ (rep (2^(8*s)) p).Prime
    rw [show 8*s = 2*(4*s) by omega]
    exact composite (by omega) (by omega)
  obtain ⟨ha,hv,hu⟩ := word (by omega : 0 < s) hp (show x < p by omega) hkp
  have h₁ : 1 < 2^ShortWord.width n.size := one_lt_pow₀ (by decide) (by unfold ShortWord.width; omega)
  have h₂ : 2^ShortWord.width n.size < n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show ShortWord.width n.size < n.size-1 by unfold ShortWord.width; omega)).trans_le
      (Nat.lt_size.mp (by omega))
  have hr : orderOf (((2^ShortWord.width n.size : ℕ)) : ZMod n) ∣ n-1 := by
    apply orderOf_dvd_of_pow_eq_one
    apply power_one_iff.mpr
    rw [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < n by omega)]
    exact ha
  exact ⟨p,n,by omega,hi,rfl,ho,hcp,hw,hf,hh,ht,h₁,h₂,ha,
    Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hr (by omega)) hv,hu⟩

end BitRace.Replay.Composite.Spaced
