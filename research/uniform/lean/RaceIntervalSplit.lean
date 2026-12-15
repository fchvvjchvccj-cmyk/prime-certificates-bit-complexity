import RaceIntervalJoint
import RaceClaspLocal

/-! 辅助负号的两层分别对付精确块和未知块。 -/
namespace BitRace.Interval
variable {A B m H : ℕ}

theorem auxiliaryPrime (big : 1<A) (_mp : 0 < m) (small : A < m^3)
    (all : ∀ d, d ∣ A → d ≡ 1 [MOD m])
    (clear : ∀ i j : ℕ, 0 < i → 0 < j → i+j ≤ m → A≠1+m*(i+j+m*(i*j))) :
    A.Prime := by
  by_contra bad
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd big.ne'
  obtain ⟨q,eq⟩ := dv
  have dy : q ∣ A := ⟨p,eq.trans (mul_comm ..)⟩
  have h : 1<q := by
    have k := Nat.pos_of_dvd_of_pos dy (by omega)
    by_contra! u
    have w : q=1 := by omega
    rw [w,mul_one] at eq
    exact bad (eq.symm ▸ pr)
  have pp := pr.one_lt
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' pp.le).mp (all _ ⟨_,eq⟩).symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h.le).mp (all _ dy).symm
  have ip : 0 < i := by by_contra! z;rw [show i=0 by omega,mul_zero] at hi;omega
  have jp : 0 < j := by by_contra! z;rw [show j=0 by omega,mul_zero] at hj;omega
  have a : A=1+m*(i+j+m*(i*j)) := by
    rw [eq,show p=1+m*i by omega,show q=1+m*j by omega];ring
  have ij : i*j < m := by
    by_contra! g
    nlinarith only [a,small,Nat.mul_le_mul_left (m*m) g,Nat.zero_le (m*(i+j))]
  exact clear i j ip jp (by nlinarith) a

theorem signs {s : ℕ} (oa : Odd A) (ob : Odd B)
    (x : ZMod A) (y : ZMod B) (xx : (x^2)^(2^s)= -1) (yy : y^(2^s)= -1) :
    (∀ d, d ∣ A → d ≡ 1 [MOD 2^(s+1+1)]) ∧
    (∀ p, Nat.Prime p → p ∣ B → 2^(s+1)+1≤p) := by
  have u : x^(2^(s+1))= -1 := by rw [pow_succ',pow_mul];exact xx
  refine ⟨Thirteen.auxiliary oa x u,?_⟩
  intro p pr dv
  have t := (Nat.modEq_iff_dvd' pr.one_lt.le).mp (Thirteen.auxiliary ob y yy p dv).symm
  have w := Nat.le_of_dvd (show 0<p-1 by have := pr.one_lt;omega) t
  omega

theorem batch {f d : ℕ} (big : 1<f) (fb : f ∣ B) (fd : f ∣ d)
    (S : Finset ℕ) (mem : d ∈ S) (ok : Nat.gcd B (∏ i ∈ S, i)=1) : False := by
  have h := Nat.dvd_gcd fb (fd.trans (Finset.dvd_prod_of_mem (fun i : ℕ => i) mem))
  rw [ok] at h
  exact big.ne' (Nat.eq_one_of_dvd_one h)

end BitRace.Interval
