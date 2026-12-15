import RaceBinaryJacobi

/-! 对 p−1 的高位前缀作二分。只需区间两端的符号相异，
    符号可以来回改变，不要求单调。返回前缀的移位量与询问次数。 -/

namespace BitRace.PlusTrace.Prefix

def top (n j : ℕ) := (n-1) / 2^j

def seek (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | i+1, l, r =>
    if r ≤ l+1 then (l,0) else
      let m := (l+r)/2
      let out := if symbol n (top n m) = -1 then seek n i m r else seek n i l m
      (out.1,out.2+1)

def locate (n : ℕ) : ℕ × ℕ :=
  if n%8 = 3 then (2,0) else
  let out := seek n n.size.size 0 ((n-1).size-1)
  (top n out.1,out.2)

variable {n p i j l r : ℕ}

theorem queries (n i l r : ℕ) : (seek n i l r).2 ≤ i := by
  induction i generalizing l r with
  | zero => simp [seek]
  | succ i ih =>
    rw [seek]
    split
    · simp
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)

theorem cost (n : ℕ) : (locate n).2 ≤ n.size.size := by
  unfold locate
  split
  · exact Nat.zero_le _
  · exact queries _ _ _ _

theorem down (n j : ℕ) : top n (j+1) = top n j / 2 := by
  rw [top,top,Nat.div_div_eq_div_mul,pow_succ]

theorem hi (n j : ℕ) : top n j < n ∨ n = 0 := by
  have : top n j ≤ n-1 := Nat.div_le_self _ _
  omega

theorem alt (hp : p.Prime) (hj : j < (p-1).size) :
    jacobiSym (top p j) p = -1 ∨ jacobiSym (top p j) p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : 0 < top p j := Nat.div_pos (Nat.lt_size.mp hj) (by positivity)
  have hb := (hi p j).resolve_right hp.ne_zero
  have hc : ((top p j : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hb
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_or_neg_one p hc).symm

theorem bracket (hp : p.Prime) (ho : p%2 = 1)
    (hl : l < r) (hr : r < (p-1).size) (hsize : r ≤ l+2^i)
    (h₁ : jacobiSym (top p l) p = -1) (h₂ : jacobiSym (top p r) p = 1) :
    let k := (seek p i l r).1
    l ≤ k ∧ k < r ∧ jacobiSym (top p k) p = -1 ∧ jacobiSym (top p (k+1)) p = 1 := by
  induction i generalizing l r with
  | zero =>
    have he : r = l+1 := by rw [pow_zero] at hsize;omega
    subst r
    exact ⟨le_rfl,hl,h₁,h₂⟩
  | succ i ih =>
    rw [seek]
    split
    next h =>
      have he : r = l+1 := by omega
      subst r
      exact ⟨le_rfl,hl,h₁,h₂⟩
    next h =>
      let m := (l+r)/2
      have hlm : l < m := by unfold m;omega
      have hmr : m < r := by unfold m;omega
      rw [pow_succ] at hsize
      have he : symbol p (top p m) = jacobiSym (top p m) p :=
        correct ho ((hi p m).resolve_right hp.ne_zero).le
      dsimp only
      rw [he]
      split
      next ht =>
        obtain ⟨a,b,c,d⟩ := ih hmr hr (by unfold m;omega) ht h₂
        exact ⟨hlm.le.trans a,b,c,d⟩
      next ht =>
        have hh := (alt hp (hmr.trans hr)).resolve_left ht
        obtain ⟨a,b,c,d⟩ := ih hlm (hmr.trans hr) (by unfold m;omega) h₁ hh
        exact ⟨a,b.trans hmr,c,d⟩

theorem first (hp : 2 < p) (h4 : p%4=3) : jacobiSym (top p 0) p = -1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hh : top p 0 = p-1 := by simp [top]
  rw [hh,Nat.cast_sub (by omega),Nat.cast_one]
  have he : ((p:ℤ)-1) % (p:ℤ) = (-1:ℤ) % (p:ℤ) := by
    rw [show (p:ℤ)-1 = -1+p by ring,Int.add_emod_right]
  rw [jacobiSym.mod_left' he,jacobiSym.at_neg_one ho,← ZMod.natCast_mod p 4,h4]
  rfl

theorem last (hp : 2 < p) : top p ((p-1).size-1) = 1 := by
  have hs := Nat.size_pos.mpr (show 0 < p-1 by omega)
  apply Nat.div_eq_of_lt_le
  · rw [one_mul]; exact Nat.lt_size.mp (by omega)
  · rw [show 1+1=(2:ℕ) by decide,mul_comm,← pow_succ,Nat.sub_add_cancel hs]
    exact Nat.lt_size_self _

theorem good (hp : p.Prime) (h4 : p%4=3) : Good p (locate p).1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hp₂ : 2 < p := by omega
  have ht := jacobiSym.at_two ho
  rw [← ZMod.natCast_mod p 8] at ht
  unfold locate
  split
  next h =>
    rw [h] at ht
    exact ⟨by decide,by simpa using ht,by simp [jacobiSym.one_left]⟩
  next h =>
    have h8 : p%8=7 := by omega
    rw [h8] at ht
    have ht' : jacobiSym 2 p = 1 := ht
    have hs : 1 < (p-1).size := Nat.lt_size.mpr (by omega)
    have hv : (p-1).size-1 ≤ 0+2^p.size.size := by
      have := Nat.size_le_size (Nat.sub_le p 1)
      have := Nat.lt_size_self p.size
      omega
    obtain ⟨_,_,h₁,h₂⟩ := bracket hp (Nat.odd_iff.mp ho)
      (by omega : 0 < (p-1).size-1) (by omega) hv (first hp₂ h4)
      (by rw [last hp₂,Nat.cast_one,jacobiSym.one_left])
    rw [down] at h₂
    dsimp only
    generalize top p (seek p p.size.size 0 ((p-1).size-1)).1 = t at *
    have he : t = 2*(t/2)+1 := by
      by_contra hne
      have he : t = 2*(t/2) := by omega
      rw [he,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,ht',h₂] at h₁
      contradiction
    refine ⟨by omega,h₁,?_⟩
    rw [show t-1=2*(t/2) by omega,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,ht',h₂,one_mul]

end BitRace.PlusTrace.Prefix
