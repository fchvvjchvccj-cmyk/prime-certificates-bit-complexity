import BitRace.SignedRace

/-! 欧几里得截断可识别整模数上的短带符号关系，只能用来提前拒绝。 -/
namespace BitRace.AffineBox.Cut

variable {n H u v A B j i : ℕ} {g : ZMod n}

def Short (g : ZMod n) (H : ℕ) :=
  ∃ j : ℕ, 0 < j ∧ j ≤ H ∧ ∃ i : ℕ, i ≤ H ∧
    (g*j = i ∨ g*j = -(i : ZMod n))

theorem flip : Short (-g) H ↔ Short g H := by
  simp only [Short,neg_mul,neg_eq_iff_eq_neg,neg_neg,or_comm]

structure Basis (g : ZMod n) (u v A B : ℕ) : Prop where
  det : u*B+v*A = n
  left : g*A = (u : ZMod n)
  right : g*B = -(v : ZMod n)
  le : A ≤ B
  pos : 0 < B
  lt : v < u

theorem initial (hn : 0 < n) (g : ZMod n) : Basis (-g) n g.val 0 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨by simp,by simp,by simp,by decide,by decide,ZMod.val_lt _⟩

theorem advance (h : Basis g u v A B) (hv : 0 < v) :
    Basis (-g) v (u%v) B (A+(u/v)*B) := by
  have e : u%v + (u/v)*v = u := Nat.mod_add_div' _ _
  have ord : B ≤ A+(u/v)*B :=
    (Nat.le_mul_of_pos_left B (Nat.div_pos h.lt.le hv)).trans (Nat.le_add_left _ _)
  refine ⟨?_,by rw [neg_mul,h.right,neg_neg],?_,ord,h.pos.trans_le ord,Nat.mod_lt _ hv⟩
  · calc
      _ = (u%v + (u/v)*v)*B+v*A := by ring
      _ = _ := by rw [e,h.det]
  · have ce := congrArg (fun t : ℕ => (t : ZMod n)) e
    simp only [Nat.cast_add,Nat.cast_mul] at ce
    rw [neg_mul,Nat.cast_add,Nat.cast_mul,mul_add,mul_left_comm g,h.left,h.right,← ce]
    ring

theorem beyond (h : Basis g u v A B) (hu : H < u) (hb : H < B) : ¬ Short g H := by
  rintro ⟨j,jp,jh,i,ih,pos|neg⟩
  · have eq : u*j = A*i := by
      have lim : u*B ≤ n := (Nat.le_add_right _ _).trans_eq h.det
      have hi : A*i < u*B := by
        rw [mul_comm u]
        exact (Nat.mul_le_mul_right _ h.le).trans_lt (Nat.mul_lt_mul_of_pos_left
          (ih.trans_lt hu) h.pos)
      apply Nat.ModEq.eq_of_lt_of_lt _ ((Nat.mul_lt_mul_of_pos_left
        (jh.trans_lt hb) (by omega)).trans_le lim) (hi.trans_le lim)
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,← h.left,← pos]
      ring
    have jl : j ≤ A := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < u)
      rw [eq,mul_comm u]
      exact Nat.mul_le_mul_left _ (ih.trans hu.le)
    have dv : n ∣ v*j+B*i := by
      have e : (v : ZMod n) = -(g*B) := by rw [h.right,neg_neg]
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,e,← pos]
      ring
    have ip : 0 < i := Nat.pos_of_ne_zero fun z => by
      rw [z,mul_zero] at eq
      exact (Nat.mul_pos (by omega : 0 < u) jp).ne' eq
    have lt : v*j+B*i < n := by
      rw [← h.det,add_comm,mul_comm u]
      exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ih.trans_lt hu) h.pos)
        (Nat.mul_le_mul_left _ jl)
    exact (Nat.not_dvd_of_pos_of_lt (by have := h.pos;positivity) lt) dv
  · have eq : v*j = B*i := by
      have lim : u*B ≤ n := (Nat.le_add_right _ _).trans_eq h.det
      have hi : B*i < u*B := by
        rw [mul_comm u]
        exact Nat.mul_lt_mul_of_pos_left (ih.trans_lt hu) h.pos
      have hj : v*j < u*B := (Nat.mul_le_mul_right j h.lt.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (jh.trans_lt hb) (by omega))
      apply Nat.ModEq.eq_of_lt_of_lt _ (hj.trans_le lim) (hi.trans_le lim)
      have e : (v : ZMod n) = -(g*B) := by rw [h.right,neg_neg]
      have f : (i : ZMod n) = -(g*j) := by rw [neg,neg_neg]
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,e,f]
      ring
    have il : i ≤ v := by
      apply Nat.le_of_mul_le_mul_left _ h.pos
      rw [← eq,mul_comm B]
      exact Nat.mul_le_mul_left _ (jh.trans hb.le)
    have dv : n ∣ u*j+A*i := by
      have f : (i : ZMod n) = -(g*j) := by rw [neg,neg_neg]
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← h.left,f]
      ring
    have up : 0 < u := by omega
    have lt : u*j+A*i < n := by
      rw [← h.det,mul_comm v]
      exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (jh.trans_lt hb) up)
        (Nat.mul_le_mul_left _ il)
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) lt) dv

theorem at_cut (h : Basis g u v A B) (hu : H < u) (hv : v ≤ H) : Short g H ↔ B ≤ H :=
  ⟨fun yes => le_of_not_gt (fun lt => beyond h hu lt yes),
    fun le => ⟨B,h.pos,le,v,hv,Or.inr h.right⟩⟩

end BitRace.AffineBox.Cut
