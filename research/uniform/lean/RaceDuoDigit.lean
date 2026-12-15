import RaceDuoCarry

/-! 首位太大时，删除整个三部见证。推论只用一个真实素因子的方向。 -/
namespace BitRace.Duo
variable {n M f E r : ℕ}

theorem firstBound (j k v : ℕ) (jp : 1≤j) (kp : 1≤k) (vp : 1≤v)
    (mp : 2≤M)
    (eq : n=(1+2*M*(1+M*j)*k)*((1+M*j)*(2+M*v)-1)) :
    2*((n-1)/M%M)*M^4 ≤ 5*n := by
  have form : n=1+M*(2*j+v+2*k+M*(j*v+2*k*(3*j+v)+M*(4*k*j*(j+v)+M*(2*k*j^2*v)))) := by
    have a : (1+M*j)*(2+M*v)-1=1+M*(2*j+v+M*j*v) := by
      apply Nat.sub_eq_of_eq_add;ring
    rw [eq,a]
    ring
  have low : (n-1)/M%M ≤ 2*j+v+2*k := by
    rw [form,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega : 0<M),
      Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have jl : j≤j^2 := by nlinarith
  have a : 2*j+v+2*k ≤ 5*(k*j^2*v) := by
    have h : j^2 ≤ k*j^2*v := by
      calc
        _ = 1*j^2*1 := by ring
        _ ≤ _ := by gcongr
    have g : k ≤ k*j^2*v := by
      calc
        _ = k*1*1 := by ring
        _ ≤ _ := by gcongr;omega
    have t : v ≤ k*j^2*v := by
      calc
        _ = 1*1*v := by ring
        _ ≤ _ := by gcongr;omega
    omega
  have b : 2*k*j^2*v*M^4≤n := by
    rw [form]
    simp only [mul_add]
    ring_nf
    omega
  calc
    _ ≤ 2*(5*(k*j^2*v))*M^4 := by gcongr;exact low.trans a
    _ = 5*(2*k*j^2*v*M^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b

theorem digit (big : 1<n) (odd : Odd n) (pr : r.Prime) (dv : r ∣ n)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E]) (per : n^2 ≡ 1 [MOD E])
    (mp : 4≤M) (me : M%2=0) (m : n ≡ 1+M [MOD 2*M])
    (fp : 1<f) (fr : f ≡ 1 [MOD M]) (fd : f ∣ (n+1)/2)
    (full : 2*M*f ∣ E) (cap : 5*n<2*((n-1)/M%M)*M^4) : n.Prime := by
  by_contra bad
  obtain ⟨x,y,hx,_,eq,dx,dy⟩ := orient big pr dv dir per bad
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' fp.le).mp fr.symm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hx.le).mp (dx.of_dvd full).symm
  obtain ⟨z,hz,rz,lb⟩ := residue (by omega) m fr fd odd (dy.of_dvd full)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lb).mp rz.symm
  have jp : 1≤j := by by_contra! e;rw [show j=0 by omega,mul_zero] at hj;omega
  have kp : 1≤k := by by_contra! e;rw [show k=0 by omega,mul_zero] at hk;omega
  have e : 2*z=2+M*(1+2*t) := by rw [mul_add M 1,mul_one,←mul_assoc,mul_comm M 2,mul_assoc];omega
  have a : y+1=f*(2+M*(1+2*t)) := by rw [hz,←e];ring
  apply (not_le.mpr cap)
  apply firstBound j k (1+2*t) jp kp (by omega) (by omega)
  rw [←show f=1+M*j by omega,←show x=1+2*M*f*k by omega,←a]
  simpa using eq

end BitRace.Duo
