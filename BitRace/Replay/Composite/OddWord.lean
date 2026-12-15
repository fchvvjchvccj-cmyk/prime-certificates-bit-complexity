import BitRace.Replay.Composite.OddGap

/-! 不删除任何短字也仍有漏筛路径。用 3 的幂命中首尾重编码的像。 -/
namespace BitRace.Replay.Composite.Spaced

open ShortWord ShortWord.Bookend

variable {w p a : ℕ}

theorem odd_image (hw : 3 ≤ w) (ha : a%2 = 1) (hl : 2^(w-1) ≤ a) (hu : a < 3*2^(w-1)) :
    ∃ i < 2^w, base w i = a := by
  let h := 2^(w-3)
  have ht : 2^(w-1) = 4*h := by
    unfold h
    rw [show 4=(2:ℕ)^2 by decide,← pow_add,show 2+(w-3)=w-1 by omega]
  rw [ht] at hl hu
  have hh : 0 < h := by unfold h; positivity
  rw [Bookend.split hw]
  change ∃ i < 8*h, pack h (i%8) (i/8) = a
  by_cases hi : a < 8*h
  · let t := a%4-1
    let r := a/4-h
    have h₁ : head t = 1 := by unfold head t; omega
    have h₂ : tail t = a%4 := by unfold tail t; omega
    have hr : r < h := by unfold r; omega
    have he : t < 8 := by unfold t; omega
    refine ⟨8*r+t,by omega,?_⟩
    rw [show (8*r+t)%8=t by omega,show (8*r+t)/8=r by omega,pack,h₁,h₂]
    unfold r
    omega
  · let t := a%4+2
    let r := a/4-2*h
    have h₁ : head t = 2 := by unfold head t; omega
    have h₂ : tail t = a%4 := by unfold tail t; omega
    have hr : r < h := by unfold r; omega
    have he : t < 8 := by unfold t; omega
    refine ⟨8*r+t,by omega,?_⟩
    rw [show (8*r+t)%8=t by omega,show (8*r+t)/8=r by omega,pack,h₁,h₂]
    unfold r
    omega

theorem odd_span (hp : 3 ≤ p) :
    let a := 3^(3*(p-1))
    let D := 2^(width (rep 6561 p).size-1)
    a < 2*D ∧ D ≤ 3*a := by
  let n := rep 6561 p
  let v := 6561^(p-1)
  let a := 3^(3*(p-1))
  let t := width n.size-1
  have h : v ≤ n ∧ n < 2*v := bounds (by decide : 1 < 6561) (by omega : 1 ≤ p)
  have ha : a^8 = v^3 := by
    unfold a v
    rw [show 6561=(3:ℕ)^8 by decide,← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  have hn : 1 ≤ n.size := Nat.lt_size.mpr ((show 1 ≤ v by unfold v; exact Nat.one_le_pow _ _ (by decide)).trans h.1)
  have hv : 2^n.size ≤ 4*v := by
    have := Nat.lt_size.mp (show n.size-1 < n.size by omega)
    rw [show 2^n.size = 2^(n.size-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hn]]
    omega
  change a < 2*2^t ∧ 2^t ≤ 3*a
  constructor
  · apply lt_of_not_ge
    intro ht
    have hl := Nat.pow_le_pow_left ht 8
    rw [ha,← pow_succ',← pow_mul 2 (t+1)] at hl
    have hr := Nat.pow_lt_pow_left (h.1.trans_lt (Nat.lt_size_self n)) (by decide : 3 ≠ 0)
    rw [← pow_mul 2 n.size] at hr
    exact hr.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n.size*3 ≤ (t+1)*8 by unfold t width; omega)).trans hl)
  · apply le_of_not_gt
    intro ht
    have hl := Nat.pow_lt_pow_left ht (by decide : 8 ≠ 0)
    rw [mul_pow,ha,← pow_mul 2 t] at hl
    have hw : 2^(t*8) ≤ 2^(n.size*3) :=
      Nat.pow_le_pow_right (by decide) (by unfold t width; omega)
    rw [pow_mul 2 n.size] at hw
    have hr := Nat.pow_le_pow_left hv 3
    rw [mul_pow] at hr
    omega

theorem odd_word (hp : 6561 < p) (hs : p < (rep 6561 p).size) :
    let w := width (rep 6561 p).size
    ∃ i < 2^w, ∃ j : ℕ, 0 < j ∧ ¬ p ∣ j ∧ base w i = 3^j := by
  let w := width (rep 6561 p).size
  have hw : 3 ≤ w := by unfold w width; omega
  let D := 2^(w-1)
  let j := 3*(p-1)
  have ht : 3^j < 2*D ∧ D ≤ 3*3^j := odd_span (by omega)
  have hn (i : ℕ) (hi : 2*p < i) (hi' : i < 3*p) : ¬ p ∣ i := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (show 0 < i-2*p by omega) (by omega)
      (Nat.dvd_sub h (dvd_mul_left p 2))
  have ho (i : ℕ) : 3^i%2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  by_cases h : D ≤ 3^j
  · obtain ⟨i,hi,he⟩ := odd_image hw (ho j) h (show 3^j < 3*D by omega)
    exact ⟨i,hi,j,by unfold j; omega,hn _ (by unfold j; omega) (by unfold j; omega),he⟩
  · have ha : D ≤ 3^(j+1) := by rw [pow_succ']; exact ht.2
    obtain ⟨i,hi,he⟩ := odd_image hw (ho (j+1)) ha (show 3^(j+1) < 3*D by rw [pow_succ']; omega)
    exact ⟨i,hi,j+1,by omega,hn _ (by unfold j; omega) (by unfold j; omega),he⟩

theorem bookend_family (m b : ℕ) [NeZero m] :
    ∃ p n i : ℕ, b < p ∧ p < n.size ∧ n.size ≤ 16*p ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (guard m) n = false ∧ Dyadic.factor n ∣ p-1 ∧
      Dyadic.hit n = false ∧ (∀ K, Dyadic.work K n = negative K n.size) ∧
      i < 2^width n.size ∧
      let a := base (width n.size) i
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧ p ≤ orderOf (a : ZMod n) ∧
      orderOf (a : ZMod n)^3 ≤ n := by
  obtain ⟨p,hp,hb,hl,hd,hc⟩ := odd_select m b
  obtain ⟨hi,ho,hw,hf,hh,hk⟩ := odd_miss hl hd hc
  obtain ⟨i,hz,j,hj,hv,ha⟩ := odd_word hl hi
  have hu : (rep 6561 p).size ≤ 16*p := by
    apply Nat.size_le.mpr
    rw [pow_mul]
    have he := geom (by decide : 1 < 6561) p
    have := Nat.pow_le_pow_left (by decide : 6561 ≤ 2^16) p
    omega
  have hcp : ¬ (rep 6561 p).Prime :=
    composite_base (by decide : 1 < 3) (by decide : 1 ≤ 4) (by omega : 3 ≤ p)
  have hx := (avoids (by omega : 32 ≤ (rep 6561 p).size) hz).2.1
  refine ⟨p,_,i,hb,hi,hu,ho,hcp,hw,hf,hh,hk,hz,?_,hx,?_⟩
  · rw [ha]; exact one_lt_pow₀ (by decide) hj.ne'
  · rw [ha]
    exact oct_power (by decide : 2 ≤ 3) hd hp hl hv

end BitRace.Replay.Composite.Spaced
