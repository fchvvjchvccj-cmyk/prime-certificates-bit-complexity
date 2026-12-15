import BitRace.Replay.Composite.Monotone
import BitRace.Replay.Composite.WideGap

/-! 以 6 为底的两个相邻幂中的至少一个会保留，指数选在短字顶端附近。 -/
namespace BitRace.Replay.Composite.Spaced

open ShortWord ShortWord.Monotone

variable {d w i l r a p : ℕ}

theorem high_ones (hd : d ≤ w) (hi : i < 2^w)
    (h : Prefix.high d w i = List.replicate d true) :
    2^w ≤ i+2^(w-d) := by
  induction d generalizing i w with
  | zero => simp
  | succ d ih =>
    rw [Prefix.high,List.replicate_succ,List.cons.injEq,decide_eq_true_eq] at h
    have ht : 0 < 2^(w-1) := by positivity
    have hw : 2^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hv := ih (by omega : d ≤ w-1) (Nat.mod_lt _ ht) h.2
    rw [Nat.mod_eq_sub_mod h.1,Nat.mod_eq_of_lt (by omega : i-2^(w-1) < 2^(w-1)),
      show w-1-d = w-(d+1) by omega] at hv
    omega

theorem near (hd : l+r ≤ w) (hi : i < 2^w)
    (h : Prefix.high (l+r) w i = List.replicate l false ++ List.replicate r true) :
    i < 2^(w-l) ∧ 2^(w-l) ≤ i+2^(w-(l+r)) := by
  induction l generalizing w with
  | zero =>
    simp only [zero_add,List.replicate_zero,List.nil_append] at h
    simpa using And.intro hi (high_ones (by omega) hi h)
  | succ l ih =>
    rw [Nat.succ_add,Prefix.high,List.replicate_succ,List.cons_append,List.cons.injEq,
      decide_eq_false_iff_not,not_le] at h
    rw [Nat.mod_eq_of_lt h.1] at h
    have hh := ih (by omega : l+r ≤ w-1) h.1 h.2
    rwa [show w-1-l = w-(l+1) by omega,show w-1-(l+r) = w-(l+1+r) by omega] at hh

theorem close (hd : d ≤ w) (hi : i < 2^w) (h : banned (Prefix.high d w i)) :
    ∃ t : ℕ, i < 2^t ∧ 2^t ≤ i+2^(w-d) := by
  obtain ⟨l,r,he⟩ := h
  have ht := congrArg List.length he
  rw [Monotone.length,List.length_append,List.length_replicate,List.length_replicate] at ht
  subst d
  exact ⟨_,near hd hi he⟩

theorem separate (hl : 7 ≤ d) (hd : d ≤ w) (ha : 6*a ≤ 2^w) (hb : 2^w ≤ 24*a) :
    ¬ banned (Prefix.high d w (a-1)) ∨ ¬ banned (Prefix.high d w (6*a-1)) := by
  have ht : 0 < 2^w := by positivity
  have he : 128*2^(w-d) ≤ 2^w := by
    rw [show 128 = (2:ℕ)^7 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  obtain ⟨t,ht₁,ht₂⟩ := close hd (by omega : a-1 < 2^w) h.1
  obtain ⟨u,hu₁,hu₂⟩ := close hd (by omega : 6*a-1 < 2^w) h.2
  have h₁ : 2^(t+2) < 2^u := by rw [pow_add]; omega
  have h₂ : 2^u < 2^(t+3) := by rw [pow_add]; omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₁
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₂
  omega

def six (p : ℕ) := rep (6^8) p

theorem span (hp : 3 ≤ p) :
    let a := 6^(3*(p-1))
    a ≤ 2^width (six p).size ∧ 2^width (six p).size ≤ 4*a := by
  let n := six p
  let v := (6^8)^(p-1)
  let a := 6^(3*(p-1))
  let w := width n.size
  have h : v ≤ n ∧ n < 2*v := bounds (by decide : 1 < 6^8) (by omega : 1 ≤ p)
  have ha : a^8 = v^3 := by
    unfold a v
    rw [← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  have hn : 1 ≤ n.size := Nat.lt_size.mpr ((show 1 ≤ v by unfold v; exact Nat.one_le_pow _ _ (by decide)).trans h.1)
  have hv : 2^n.size ≤ 4*v := by
    have := Nat.lt_size.mp (show n.size-1 < n.size by omega)
    rw [show 2^n.size = 2^(n.size-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hn]]
    omega
  change a ≤ 2^w ∧ 2^w ≤ 4*a
  constructor
  · apply le_of_not_gt
    intro ht
    have hl := Nat.pow_lt_pow_left ht (by decide : 8 ≠ 0)
    rw [ha,← pow_mul 2 w] at hl
    have hr := Nat.pow_le_pow_left (h.1.trans (Nat.lt_size_self n).le) 3
    rw [← pow_mul 2 n.size] at hr
    exact hl.not_ge (hr.trans (Nat.pow_le_pow_right (by decide) (by unfold w width; omega)))
  · apply le_of_not_gt
    intro ht
    have hl := Nat.pow_lt_pow_left ht (by decide : 8 ≠ 0)
    rw [mul_pow,ha,← pow_mul 2 w] at hl
    have hw : 2^(w*8) ≤ 2^(n.size*3+8) :=
      Nat.pow_le_pow_right (by decide) (by unfold w width; omega)
    rw [pow_add,pow_mul 2 n.size] at hw
    have hr := Nat.pow_le_pow_left hv 3
    rw [mul_pow] at hr
    omega

theorem pick (hp : 5 ≤ p) (hl : 7 ≤ d) (hd : d ≤ width (six p).size) :
    ∃ j : ℕ, 0 < j ∧ ¬ p ∣ j ∧ 6^j ≤ 2^width (six p).size ∧
      ¬ banned (Prefix.high d (width (six p).size) (6^j-1)) := by
  let j := 3*(p-1)-1
  have he : j+1 = 3*(p-1) := by unfold j; omega
  have h := span (show 3 ≤ p by omega)
  dsimp only at h
  rw [← he,pow_succ'] at h
  have hn (i : ℕ) (hi : 2*p < i) (hi' : i < 3*p) : ¬ p ∣ i := by
    intro ht
    exact Nat.not_dvd_of_pos_of_lt (show 0 < i-2*p by omega) (by omega)
      (Nat.dvd_sub ht (dvd_mul_left p 2))
  rcases separate hl hd h.1 (by omega) with h₁|h₂
  · exact ⟨j,by omega,hn _ (by omega) (by omega),by omega,h₁⟩
  · exact ⟨j+1,by omega,hn _ (by omega) (by omega),by rw [pow_succ']; exact h.1,
      by rw [pow_succ']; exact h₂⟩

end BitRace.Replay.Composite.Spaced
