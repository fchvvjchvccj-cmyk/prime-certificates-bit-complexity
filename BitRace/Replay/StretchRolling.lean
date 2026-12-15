import BitRace.Replay.StretchCapture

/-! One ascending stream suffices. Snapshot only on a nonzero pair
of digits and keep the latest four-column word for the pivot test. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

structure Snapshot where
  w : ℤ
  roll : Duo
  best : Duo

def init : Snapshot := ⟨1,zero,zero⟩

def addDigit (B : ℤ) (m : Snapshot) (d : Duo) : Snapshot :=
  let v := append m.w m.roll d
  let b := if d=zero then m.best else v
  if m.w=B^3 then ⟨m.w,highPair B v,b⟩ else ⟨m.w*B,v,b⟩

def window (B w : ℤ) := w=1 ∨ w=B ∨ w=B^2 ∨ w=B^3

structure View (K : ℕ) (r : ℤ) (a : Duo) (m : Snapshot) : Prop where
  pos : 0<r
  range : window (2^K) m.w
  room : normed r a
  track : ∃ u, 0<u ∧ r=u*m.w ∧ (u=1 ∨ m.w=(2^K)^3) ∧ trailed u a m.roll
  top : good K a m.best
  size : height m.best ≤ ((2:ℤ)^K)^4

variable {K : ℕ} {B r w : ℤ} {a d : Duo} {m : Snapshot}

theorem empty (K : ℕ) : View K 1 zero init := by
  refine ⟨by decide, Or.inl rfl,by norm_num [normed,init,height,zero],?_,?_,?_⟩
  · exact ⟨1,by decide,rfl,Or.inl rfl,by norm_num [trailed,init,zero]⟩
  · exact ⟨1,0,by decide,le_rfl,by norm_num [gap,init,zero,scaled],by norm_num [height,zero]⟩
  · simp [init,height,zero]

theorem ww (hb : 4≤B) (h : window B w) : 0<w ∧ w≤B^3 := by
  have h1 : (1:ℤ) ≤ B := by omega
  rcases h with h|h|h|h <;> subst w
  · exact ⟨by decide,one_le_pow₀ h1⟩
  · exact ⟨by omega,le_self_pow₀ h1 (by decide)⟩
  · exact ⟨by positivity,pow_le_pow_right₀ h1 (by decide)⟩
  · exact ⟨by positivity,le_rfl⟩

theorem win_next (h : window B w) (e : w≠B^3) : window B (w*B) := by
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl (by rw [h,one_mul]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h,pow_two])))
  · exact Or.inr (Or.inr (Or.inr (by rw [h,pow_succ B 2])))
  · contradiction


theorem roll_bound (hk : 8≤K) (h : View K r a m) : height m.roll ≤ ((2:ℤ)^K)^3 := by
  obtain ⟨u,hu,hr,_,ht⟩ := h.track
  have hb : 4≤(2:ℤ)^K := le_trans (by decide : (4:ℤ)≤2^8) (pow_le_pow_right₀ (by decide) hk)
  exact (size_window hu ht h.room hr).trans (ww hb h.range).2

theorem clicked (hk : 8≤K) (h : View K r a m) (hd : normed (2^K) d) :
    View K (2^K*r) (append r a d) (addDigit (2^K) m d) := by
  let B := (2:ℤ)^K
  have hb : 4≤B := le_trans (by decide : (4:ℤ)≤2^8) (pow_le_pow_right₀ (by decide) hk)
  have hp : 0<B := by omega
  have hp' : 0<B*r := mul_pos hp h.pos
  let v := append m.w m.roll d
  obtain ⟨u,hu,hr,wid,ht⟩ := h.track
  have t : trailed u (append r a d) v := trail_more ht d hr
  have nr : normed (B*r) (append r a d) := normed_more h.pos h.room hd
  have eh : B*r = u*(m.w*B) := by rw [hr];ring
  have big : height v ≤ B^4 := by
    rw [pow_succ]
    exact (size_window hu t nr eh).trans (mul_le_mul_of_nonneg_right (ww hb h.range).2 hp.le)
  have ok : good K (append r a d) (if d=zero then m.best else v) := by
    split
    · rename_i dz
      have eq : append r a d=a := by rw [dz];simp [append,zero]
      rw [eq];exact h.top
    · rename_i ne
      apply precise hk hu _ t
      rcases wid with small|full
      · exact Or.inl small
      · right;rw [← full,← hr];exact nonzero_column h.pos h.room ne
  have bt : height (if d=zero then m.best else v) ≤ B^4 := by
    split
    · exact h.size
    · exact big
  unfold addDigit
  dsimp only
  split
  · rename_i full
    refine ⟨hp',h.range,nr,?_,ok,bt⟩
    exact ⟨u*B,mul_pos hu hp,by change B*r=u*B*m.w;rw [hr];ring,
      Or.inr full,trail_up hu hb t⟩
  · rename_i small
    refine ⟨hp',win_next h.range small,nr,?_,ok,bt⟩
    exact ⟨u,hu,eh,Or.inl (wid.resolve_right small),t⟩

end BitRace.PowerClass.Stretch.Sparse.Descend
