import LucasWeave

/-! 独立二部、三部乃至任意一族短门在同一素因子上的方向合并。 -/
namespace LucasSplit
open BitRace.Hidden LucasSpan LucasBlend LucasSmooth LucasRay
variable {a c j n q h k d : ℕ}

theorem both (ac : a.Coprime c) (u : a*6 ∣ d) (v : c*6 ∣ d) :
    a*c*6 ∣ d := by
  obtain ⟨e,he⟩ := (dvd_mul_left 6 a).trans u
  rw [he,mul_comm a 6] at u
  rw [he,mul_comm c 6] at v
  rw [he,mul_comm (a*c) 6]
  exact mul_dvd_mul_left _ (ac.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) u)
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) v))

theorem align (pr : q.Prime) (ac : a.Coprime c)
    (u : a*6 ∣ q-1 ∨ a*6 ∣ q+1) (v : c*6 ∣ q-1 ∨ c*6 ∣ q+1) :
    a*c*6 ∣ q-1 ∨ a*c*6 ∣ q+1 := by
  have bad : 6 ∣ q-1 → 6 ∣ q+1 → False := by have := pr.two_le;omega
  rcases u with u|u <;> rcases v with v|v
  · exact Or.inl (both ac u v)
  · exact (bad ((dvd_mul_left _ _).trans u) ((dvd_mul_left _ _).trans v)).elim
  · exact (bad ((dvd_mul_left _ _).trans v) ((dvd_mul_left _ _).trans u)).elim
  · exact Or.inr (both ac u v)

theorem gate (sh : Profile n h) (ac : a.Coprime c) (e : a*c*6=h)
    (sa : Support a) (sc : Support c) (A B : ZMod n) (x : D A a=1) (y : D B c=1) :
    n.Prime := by
  have six : 6 ∣ h := e ▸ dvd_mul_left 6 (a*c)
  have dn : 6 ∣ n+1 := by
    rw [sh.shape]
    exact dvd_add (six.trans (dvd_pow_self h (by decide))) (six.trans (dvd_pow_self h (by decide)))
  have pr := Nat.minFac_prime (by have := sh.big;have := sh.shape;nlinarith : n≠1)
  have dv := Nat.minFac_dvd n
  obtain ⟨_,o,u⟩ := localOrder pr dv dn sa A x
  obtain ⟨_,p,v⟩ := localOrder pr dv dn sc B y
  rw [o] at u
  rw [p] at v
  apply close sh pr dv
  rw [←e]
  exact align pr ac u v

theorem project {L : Type} [CommRing L] {w : L} (r : D w (a*c)=1) :
    D (D w c) a=1 ∧ D (D w a) c=1 := by
  rw [compose,compose,mul_comm c a,r]
  simp

theorem independent (lo : 2≤j) (s : j%6=2 ∨ j%6=4 ∨ j%6=5)
    (shape : n+1=(6^j)^4+(6^j)^2) :
    n.Prime ↔ ∃ A B : ZMod n, D A (2^(j-1))=1 ∧ D B (3^(j-1))=1 := by
  have d : 36 ∣ 6^j := pow_dvd_pow 6 lo
  have u := Nat.le_of_dvd (by positivity : 0<6^j) d
  have sh : Profile n (6^j) := ⟨by omega,dvd_trans (by decide : 4 ∣ 36) d,
    ⟨j,j,by rw [←mul_pow];rfl⟩,by omega,shape⟩
  have e : 2^(j-1)*3^(j-1)*6=6^j := by
    rw [←mul_pow,show 2*3=6 by decide,←pow_succ,Nat.sub_add_cancel (by omega : 1≤j)]
  constructor
  · intro pr
    have low := dvd_of_eq e.symm
    have hi := (dvd_of_eq e).trans (dvd_pow_self (6^j) (by decide : 2≠0))
    obtain ⟨w,ok⟩ := (family lo s shape low hi).2.mp pr
    exact ⟨_,_,project ok⟩
  · rintro ⟨A,B,x,y⟩
    exact gate sh (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _) e
      (by simpa using supported (j-1) 0) (by simpa using supported 0 (j-1)) A B x y

end LucasSplit
