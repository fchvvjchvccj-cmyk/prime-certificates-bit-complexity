import SpRoot
namespace BitRace.Sp

theorem orient {n : ℕ} {y w : ZMod n} (eq : y^7=w) (top : w^6=1)
    (ne : y≠w) (ok : ¬7 ∣ n) (pos : 0<n) :
    ∃ q, ∃ d : q ∣ n, q.Prime ∧ ZMod.castHom d (ZMod q) y≠ZMod.castHom d (ZMod q) w := by
  have : NeZero n := ⟨by omega⟩
  let D := y-w
  have u : addOrderOf D ≠ 1 := by
    intro a
    have v := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf D ∣ 1 by rw [a])
    exact ne (sub_eq_zero.mp (by simpa using v))
  obtain ⟨q,p,i⟩ := Nat.exists_prime_and_dvd u
  have d : q ∣ n := i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  let f := ZMod.castHom d (ZMod q)
  refine ⟨q,d,p,?_⟩
  intro bad
  let g := y^6+y^5*w+y^4*w^2+y^3*w^3+y^2*w^4+y*w^5+w^6
  have a : g*D=0 := by
    unfold g D
    linear_combination eq-w*top
  have z : f g=0 := by
    rw [←ZMod.natCast_zmod_val g,map_natCast,ZMod.natCast_eq_zero_iff]
    exact i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,a]))
  have r : f w^6=1 := by rw [←map_pow,top,map_one]
  change f y=f w at bad
  unfold g at z
  simp only [map_add,map_mul,map_pow,bad] at z
  have s : (7:ZMod q)=0 := by linear_combination z-7*r
  have t := (ZMod.natCast_eq_zero_iff 7 q).mp (by simpa using s)
  exact ok (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp t).resolve_left p.ne_one ▸ d)

theorem exactSeven {R : Type*} [Monoid R] {w y : R} {c : ℕ} (hc : c=3 ∨ c=6)
    (eq : y^7=w) (ord : orderOf w=c) (ne : y≠w) : orderOf y=7*c := by
  have m : orderOf (y^7)=c := by rw [eq,ord]
  rw [orderOf_pow' _ (by decide : 7≠0)] at m
  have gd := Nat.gcd_dvd_right (orderOf y) 7
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp gd with h|h
  · rw [h,Nat.div_one] at m
    have v : y^6=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [m];rcases hc with rfl|rfl <;> decide)
    exact False.elim (ne (by rw [←eq,show 7=6+1 from rfl,pow_succ,v,one_mul]))
  have dl := Nat.gcd_dvd_left (orderOf y) 7
  rw [h] at m dl
  rw [←m,Nat.mul_div_cancel' dl]

theorem full {n a c : ℕ} (x w : ZMod n) (hc : c=3 ∨ c=6) (ha : 0<a)
    (eq : (x^a)^7=w) (top : w^6=1) (ne : x^a≠w) (ok : ¬7 ∣ n) (pos : 0<n)
    (o : ∀ q (d : q ∣ n), q.Prime → orderOf (ZMod.castHom d (ZMod q) w)=c)
    (support : ∀ l : ℕ, l.Prime → l ∣ a → l ∣ 7*c) :
    ∃ q, q.Prime ∧ q ∣ n ∧ 7*c*a ∣ q-1 := by
  obtain ⟨q,d,p,b⟩ := orient eq top ne ok pos
  have : Fact q.Prime := ⟨p⟩
  let f := ZMod.castHom d (ZMod q)
  have h := exactSeven hc (show f (x^a)^7=f w by rw [←map_pow,eq]) (o q d p) b
  rw [map_pow] at h
  have v := raise (f x) h ha support
  have u : f x≠0 := by
    intro z
    have e := pow_orderOf_eq_one (f x)
    have : 0<c := by omega
    rw [v,z,zero_pow (by positivity)] at e
    exact zero_ne_one e
  refine ⟨q,p,d,?_⟩
  rw [←v]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one u)

theorem enlarged {N H A v L u : ℕ} (shape : N+H^2=H^4+1)
    (e : H=3*(u*v)^2) (ep : 0<H) (a : A=9*u^4)
    (l : L ∣ H^2-1) (b : v^2≤24*u^2*L) :
    A*L ∣ N-1 ∧ N<(8*(A*L))^4 := by
  have r : H^2=A*v^4 := by rw [e,a];ring
  have f : H^2*(H^2-1)=N-1 := by
    have g := Nat.sub_add_cancel (show 1≤H^2 by nlinarith)
    have y : H^2*(H^2-1)+1=N := by nlinarith [congrArg (H^2*·) g]
    omega
  constructor
  · rw [←f]
    exact mul_dvd_mul ⟨v^4,r⟩ l
  have t : 1<H := by rw [e] at ep ⊢;omega
  have h : H≤8*(A*L) := by rw [e,a];nlinarith [Nat.mul_le_mul_left (3*u^2) b]
  exact lt_of_lt_of_le (by nlinarith : N<H^4) (Nat.pow_le_pow_left h 4)
end BitRace.Sp
