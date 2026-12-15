import LucasSplitCarry

/-! 双通道的标量整数恒等式。允许负卷积及合数模数。 -/
namespace LucasDual
variable {B v u w c m z p : ℤ}

def mix (B u w c : ℤ) := (B+1)*u+(1-B)*w+(B^2-1)*c

theorem bezout (e : Even B) : IsCoprime (B-1) (B+1) := by
  obtain ⟨k,rfl⟩ := e
  exact ⟨k,1-k,by ring⟩

theorem half (e : Even B) : IsCoprime 2 (B-1) ∧ IsCoprime 2 (B+1) := by
  obtain ⟨k,rfl⟩ := e
  exact ⟨⟨k,-1,by ring⟩,⟨-k,1,by ring⟩⟩

theorem divides (e : Even B) (a : B-1 ∣ v-2*u) (b : B+1 ∣ v-2*w) :
    B^2-1 ∣ v-((B+1)*u+(1-B)*w) := by
  rw [show B^2-1=(B-1)*(B+1) by ring]
  apply (bezout e).mul_dvd
  · obtain ⟨k,h⟩ := a
    exact ⟨k-u+w,by linear_combination h⟩
  · obtain ⟨k,h⟩ := b
    exact ⟨k-u+w,by linear_combination h⟩

theorem rebuild (e : Even B) (a : B-1 ∣ v-2*u) (b : B+1 ∣ v-2*w) :
    ∃ c, v=mix B u w c := by
  obtain ⟨k,h⟩ := divides e a b
  exact ⟨k, by unfold mix;linear_combination h⟩

theorem low (e : v=mix B u w c) (h : m ∣ B) :
    m ∣ (u+w-v)-c := by
  obtain ⟨k,rfl⟩ := h
  rw [e,mix]
  exact ⟨k*(w-u-m*k*c),by ring⟩

theorem lowOdd (e : v=mix B u w c) (h : m ∣ z*(B^2-1)-1) :
    m ∣ z*(v-((B+1)*u+(1-B)*w))-c := by
  obtain ⟨k,h⟩ := h
  refine ⟨k*c,?_⟩
  rw [e,mix]
  linear_combination c*h

theorem centered (hm : 0 < m) (hc : 2*|c| < m)
    (hz : -m≤2*z ∧ 2*z < m) (dv : m ∣ z-c) : z=c := by
  have pos := le_abs_self c
  have neg := neg_le_abs c
  rcases dv with ⟨k,e⟩
  rcases lt_trichotomy k 0 with a|a|a
  · have f := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm.le
    nlinarith
  · rw [a,mul_zero] at e
    omega
  · have f := mul_le_mul_of_nonneg_left (show 1≤k by omega) hm.le
    nlinarith

theorem recover (hp : 1≤p) (hm : 65536*p ≤ m) (hc : |c|≤16384*p)
    (hz : -m≤2*z ∧ 2*z < m) (e : v=mix B u w c) (h : m ∣ B)
    (r : m ∣ (u+w-v)-z) : z=c := by
  apply centered (by omega : 0 < m) (by omega) hz
  convert dvd_sub (low e h) r using 1
  ring

end LucasDual
