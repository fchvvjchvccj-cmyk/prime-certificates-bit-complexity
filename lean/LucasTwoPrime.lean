import LucasTwoGate

/-! 有界商窗口内，模 6L 的一个正向真因子即导致矛盾。 -/
namespace LucasTwoPrime
open LucasTwoGate
variable {n s k L : ℕ}

theorem gap {x y : ℕ} (hx : 1<x) (hy : 1<y) (eq : n=x*y)
    (pos : 0<L) (dv : L ∣ n+1) (h : x ≡ 1 [MOD 6*L])
    (cut : n < (6*L+1)*(L-1)) : False := by
  have u := (Nat.modEq_iff_dvd' hx.le).mp h.symm
  have v : L ∣ y+1 := by
    have t : L ∣ (x-1)*y := dvd_mul_of_dvd_left ((dvd_mul_left ..).trans u) _
    convert Nat.dvd_sub dv t using 1
    rw [Nat.sub_mul,one_mul,←eq]
    have e : y≤n := by rw [eq];nlinarith
    omega
  have a := Nat.le_of_dvd (by omega : 0<x-1) u
  have b := Nat.le_of_dvd (by omega : 0<y+1) v
  exact (not_le_of_gt cut) (eq ▸ Nat.mul_le_mul (by omega : 6*L+1≤x) (by omega : L-1≤y))

theorem sound (gt : 1<n) (odd : n%2=1) (con : n ≡ 1 [MOD 3])
    (shape : ∃ j, n+1=rank s k*(2*j+1))
    (cut : n < (6*rank s k+1)*(rank s k-1)) (U V : ZMod n)
    (norm : U^2-3*V^2= -2) (ok : test s k U=0) : n.Prime := by
  have dl : rank s k ∣ n+1 := by obtain ⟨j,h⟩ := shape;exact ⟨_,h⟩
  have d7 : 7 ∣ n+1 := (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega : k+1≠0))
    (2^(s+3))).trans dl
  have cp : n.Coprime (6*rank s k) := by
    have a : n.Coprime 6 := by
      have e : n%3=1 := con
      rw [show 6=2*3 by decide]
      apply Nat.Coprime.mul_right <;> rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd
        (by decide : Nat.Prime _)] <;> omega
    exact a.mul_right ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right dl)
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have d : p ∣ n := n.minFac_dvd
  have lt : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d) (fun e => bad (e ▸ hp))
  have f := hp.two_le
  have g : 3<p := by
    have e : n%3=1 := con
    by_contra! r
    interval_cases p <;> omega
  have a := factor hp g (by intro e;rw [e] at d;omega) d con shape U V norm ok
  have pc := (cp.of_dvd_left d).symm
  obtain ⟨y,eq⟩ := d
  have big : 1<y := by by_contra! r;interval_cases y <;> simp only [mul_zero,mul_one] at eq <;> omega
  rcases a with a|a
  · exact gap hp.one_lt big eq (by unfold rank;positivity) dl a cut
  · have z : y ≡ 1 [MOD 6*rank s k] := by
      symm;apply (Nat.modEq_iff_dvd' big.le).mpr
      apply pc.dvd_of_dvd_mul_left
      rw [Nat.mul_sub,mul_one,←eq]
      exact (Nat.modEq_iff_dvd' lt.le).mp a
    exact gap big hp.one_lt (eq.trans (mul_comm _ _)) (by unfold rank;positivity) dl z cut
end LucasTwoPrime
