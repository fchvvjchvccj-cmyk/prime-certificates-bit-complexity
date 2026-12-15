import tools.e3.CrushRing
import tools.e3.CrushAux
import tools.e3.CrushBound

namespace BitRace.Crush
set_option exponentiation.threshold 2048

theorem finish {n P C D : ℕ} (big : 1<n) (hi : 7<P)
    (pc : 0<C) (pd : 0<D) (oc : Odd C)
    (left : n-1=6*C) (right : n+1=8*D) (res : n ≡ 7 [MOD P])
    (pg : ∀ r : ℕ, r.Prime → r ∣ C → r ≡ 1 [MOD P])
    (ph : ∀ r : ℕ, r.Prime → r ∣ D → r ≡ 1 [MOD P])
    (large : 2^768 ≤ C) (sc : C^2 ≤ P^9)
    (rough : ∀ r : ℕ, 1<r → r ∣ C → r ≡ 1 [MOD P] → C^9 < r^32)
    (localOrder : Witness n C D) : n.Prime := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  obtain ⟨e,d,ee,dd,ec,dc,a,b⟩ := localOrder q pr dv
  obtain ⟨y,eq⟩ := dv
  by_cases hy : 1<y
  · have en : e ∣ n-1 := by rw [left];exact dvd_mul_of_dvd_right ec _
    have dn : d ∣ n+1 := by rw [right];exact dvd_mul_of_dvd_right dc _
    have co := oddPair oc (show C ∣ n-1 by rw [left];simp) dn big
    obtain ⟨x,z,k,hx,hz,u,v⟩ := oriented eq pr.one_lt hy (co.of_dvd_left ec) en dn a b
    have l := inherits pc pg ec
    have r := inherits pd ph dc
    have w : P ∣ d-1 := (Nat.modEq_iff_dvd' dd.le).mp r.symm
    have h := budget large sc (rough e ee ec l) (show P ≤ d by
      have := Nat.le_of_dvd (by omega : 0<d-1) w;omega)
    exact (exclude k hx hz u v l r hi (by decide) res (by
      rw [show n=6*C+1 by omega];exact h)).elim
  have z : y≠0 := by intro c;rw [c,mul_zero] at eq;omega
  rwa [eq,show y=1 by omega,mul_one]

theorem certify {t j : ℕ} (dv : 2^j ∣ t) (hi : 7<2^j)
    (big : 2^768≤4*t+1) (sc : (4*t+1)^2 ≤ (2^j)^9)
    (cp : (24*t+7).Coprime 2730) (fr : coeff (24*t+7) (24*t+7)=(3,-1))
    (u : (5:ZMod (4*t+1))^(2*t)= -1) (v : (5:ZMod (3*t+1))^(3*t/2)= -1)
    (rough : ∀ r : ℕ,1<r → r ∣ 4*t+1 → r ≡ 1 [MOD 2^j] → (4*t+1)^9 < r^32) :
    (24*t+7).Prime := by
  have ev : 2 ∣ t := dvd_trans (dvd_pow_self 2 (show j≠0 by
    intro e;rw [e,pow_zero] at hi;omega)) dv
  have l : 24*t+7-1=6*(4*t+1) := by omega
  have r : 24*t+7+1=8*(3*t+1) := by omega
  have h : 24*t+7 ≡ 7 [MOD 2^j] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr dv).mul_left 24).add_right 7
  have oc : Odd (4*t+1) := ⟨2*t,by omega⟩
  refine finish (by omega) hi (by omega) (by omega) oc l r h ?_ ?_ big sc rough
    (fixed (by omega) l r cp fr)
  · intro p
    exact aux oc (by omega) (by omega) u j (by simpa using dvd_mul_of_dvd_right dv 4)
  · intro p
    exact aux ⟨3*t/2,by omega⟩ (by omega) (by omega) v j (by simpa using dvd_mul_of_dvd_right dv 3)

end BitRace.Crush
