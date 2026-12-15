import LucasDeltaFast
/-! 只需在一个真实素因子上验中。对选定块施加压缩条件。 -/
namespace LucasDeltaEnd
open LucasDeltaLift LucasTwoCompress
variable {n p s k t m a b P : ℕ}

theorem selected (gt : 1<n) (con : n ≡ 1 [MOD 3])
    (shape : n+1=2^(s+3)*((2*k+1)^(t+1)*(2*m+1)))
    (hc : (2*k+1)^(t+1)*(2*m+1) ≡ 1 [MOD P])
    (bound : ∀ e : ℕ, 1<e → e ∣ 2*k+1 → e^(t+1) ≡ 1 [MOD P] ∧
      (6*2^(s+3)+1)*((2*k+1)^(t+1)*(2*m+1)) ≤ 6*2^(s+3)*P*(e^(t+1))^2)
    (ab : b≤a) (od : Odd (a+b)) (U V : ZMod n) (norm : U^2-3*V^2= -2)
    (hp : p.Prime) (d : p ∣ n) (ok : ZMod.castHom d (ZMod p) (gate s k t a b U)=0) :
    n.Prime := by
  by_contra bad
  have lt : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d) (fun e => bad (e ▸ hp))
  have f := hp.two_le
  have cn : n%3=1 := con
  have ev : 2 ∣ n+1 := by rw [shape];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have g : 3<p := by by_contra! r;interval_cases p <;> omega
  obtain ⟨e,he,de,dir⟩ := localFactor hp g d con ⟨m,by rw [shape,mul_assoc]⟩ ab od U V norm ok
  obtain ⟨ce,hb⟩ := bound _ he de
  have hf : 1<2^(s+3) := one_lt_pow₀ (by decide) (by omega)
  have er : 1<e^(t+1) := one_lt_pow₀ he (by omega)
  have dr : e^(t+1) ∣ (2*k+1)^(t+1)*(2*m+1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd de _) _
  have cp : n.Coprime (6*(2^(s+3)*e^(t+1))) := by
    have u : n.Coprime 6 := by
      rw [show 6=2*3 by decide]
      apply Nat.Coprime.mul_right <;> rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd
        (by decide : Nat.Prime _)] <;> omega
    apply u.mul_right
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right
    rw [shape];exact mul_dvd_mul_left _ dr
  have pc := (cp.of_dvd_left d).symm
  obtain ⟨y,xy⟩ := d
  have big : 1<y := by by_contra! r;interval_cases y <;> simp only [mul_zero,mul_one] at xy <;> omega
  rcases dir with h|h
  · exact oriented hf er dr shape xy hp.one_lt h hc ce hb
  have z : y ≡ 1 [MOD 6*(2^(s+3)*e^(t+1))] := by
    symm;apply (Nat.modEq_iff_dvd' big.le).mpr
    apply pc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,←xy]
    exact (Nat.modEq_iff_dvd' lt.le).mp h
  exact oriented hf er dr shape (xy.trans (mul_comm _ _)) big z hc ce hb
end LucasDeltaEnd
