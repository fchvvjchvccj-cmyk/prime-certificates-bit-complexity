import BitRace.Replay.SixAll
import BitRace.Replay.Composite.Structure

/-! 允许截断的素幂提升。任一强根可强制完整三部。
    正强根没有强制二部，但奇性仍免费给出因子 2。
    合并时，两部的见证底数甚至可以不同。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion EF.Criterion.LargeOrder Replay.Composite

variable {n a b h e j D u : ℕ} {x : ZMod n}

theorem force_two (hn : 1 < n) (eq : n-1 = 6*h) (dv : 2^e ∣ n-1)
    (minusCube : ((a : ZMod n)^h)^3 = -1) : Window.Forced n (2^e) := by
  intro p hp hd _
  refine all_q (a := a) hn Nat.prime_two dv ?_ ?_ hp hd
  · rw [eq,show 6*h = h*3*2 by ring,pow_mul,pow_mul,minusCube];norm_num
  · rw [show (n-1)/2 = h*3 by omega,pow_mul,minusCube]
    exact unit2 eq hn

theorem force_three (hn : 1 < n) (eq : n-1 = 6*h) (dv : 3^j ∣ n-1)
    (root : ((a : ZMod n)^h)^2+(a : ZMod n)^h+1=0 ∨ ((a : ZMod n)^h)^2+1=(a : ZMod n)^h) :
    Window.Forced n (3^j) := by
  intro p hp hd _
  exact all_three hn eq dv root hp hd

theorem join (d : Window.Forced n (2^e)) (t : Window.Forced n (3^j)) :
    Window.Forced n (2^e*3^j) := by
  intro p hp hv lt
  exact (((show Nat.Coprime 2 3 by decide).pow_left e).pow_right j).mul_dvd_of_dvd_of_dvd
    (d p hp hv lt) (t p hp hv lt)

/-- 正根分支也可给出 2 倍三部。 -/
theorem double (ho : Odd n) (t : Window.Forced n (3^j)) : Window.Forced n (2*3^j) := by
  apply join (e := 1) _ t
  intro p _ hp _
  have := Nat.odd_iff.mp (ho.of_dvd_nat hp)
  rw [pow_one]
  omega

theorem certify (hn : 1 < n) (de : n = D*u+1) (big : n < D^3) (force : Window.Forced n D) :
    n.Prime ↔ ¬ Hit D u 0 := by
  have pos : 0 < D := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul] at de;omega
  refine ⟨fun hp hit => (hit_sound pos de hit).2 hp,?_⟩
  intro miss
  by_contra no
  exact miss ((cubic pos de big).mp (visible_of_forced hn no force))

/-- 单个负强根同时提升两部，不要求 u 是奇数或与 3 互素。 -/
theorem strong (hn : 1 < n) (eq : n-1 = 6*h)
    (de : n = 2^e*3^j*u+1) (big : n < (2^e*3^j)^3)
    (root : ((a : ZMod n)^h)^2+1=(a : ZMod n)^h) :
    n.Prime ↔ ¬ Hit (2^e*3^j) u 0 := by
  have dv : 2^e*3^j ∣ n-1 := ⟨u,by omega⟩
  exact certify hn de big (join
    (force_two hn eq ((dvd_mul_right _ _).trans dv) (minus eq hn root).1)
    (force_three hn eq ((dvd_mul_left _ _).trans dv) (.inr root)))

theorem positive (hn : 1 < n) (eq : n-1 = 6*h)
    (de : n = 2*3^j*u+1) (big : n < (2*3^j)^3)
    (root : ((a : ZMod n)^h)^2+(a : ZMod n)^h+1=0) :
    n.Prime ↔ ¬ Hit (2*3^j) u 0 := by
  have dv : 2*3^j ∣ n-1 := ⟨u,by omega⟩
  exact certify hn de big (double (Nat.odd_iff.mpr (by omega))
    (force_three hn eq ((dvd_mul_left _ _).trans dv) (.inl root)))

end BitRace.ShortOrder.Prefix.Reuse.Sixth
