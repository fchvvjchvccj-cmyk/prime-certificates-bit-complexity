import RaceDuoPair

/-! 隐藏的正侧阶给出商的强制余数。 -/
namespace BitRace.Duo
variable {n M e f x y E r : ℕ}

theorem residue (mp : 2≤M) (m : n ≡ 1+M [MOD 2*M])
    (fr : f ≡ 1 [MOD M]) (fd : f ∣ (n+1)/2) (odd : Odd n)
    (dy : y ≡ n [MOD 2*M*f]) :
    ∃ v : ℕ, y+1=2*f*v ∧ v ≡ 1+M/2 [MOD M] ∧ 1+M/2≤v := by
  have dn : 2*f ∣ n+1 := by
    rw [show n+1=2*((n+1)/2) by obtain ⟨a,h⟩ := odd;omega]
    exact Nat.mul_dvd_mul_left 2 fd
  have sd : 2*f ∣ 2*M*f := ⟨M,by ring⟩
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp
    (((dy.of_dvd sd).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dn))
  have c := ((dy.of_dvd (dvd_mul_right (2*M) f)).trans m).add_right 1
  have a : M%2=0 := by
    obtain ⟨i,h⟩ := odd
    have z := m.of_dvd (dvd_mul_right 2 M)
    change n%2=(1+M)%2 at z
    omega
  rw [hv,mul_assoc,show 1+M+1=2*(1+M/2) by omega] at c
  have u : f*v ≡ 1+M/2 [MOD M] := by
    unfold Nat.ModEq at *
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at c
    omega
  have w : v ≡ 1+M/2 [MOD M] := by simpa using (fr.mul_right v).symm.trans u
  refine ⟨v,hv,w,?_⟩
  have vp : 0<v := Nat.pos_of_mul_pos_left (hv ▸ Nat.succ_pos y : 0<2*f*v)
  by_cases h : M=2
  · subst M;change v%2=(1+2/2)%2 at w;omega
  have l := Nat.mod_le v M
  rw [show v%M=(1+M/2)%M from w,Nat.mod_eq_of_lt (by omega : 1+M/2<M)] at l
  exact l

theorem boosted {A B : ℕ} (big : 1<n) (odd : Odd n) (pr : r.Prime) (dv : r ∣ n)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E]) (per : n^2 ≡ 1 [MOD E])
    (mp : 2≤M) (m : n ≡ 1+M [MOD 2*M]) (fr : f ≡ 1 [MOD M]) (fd : f ∣ (n+1)/2)
    (full : 2*M*e*f ∣ E) (ae : A≤e) (bf : B≤f)
    (cap : n<(1+2*M*A*B)*(2*B*(1+M/2)-1)) : n.Prime := by
  by_contra bad
  obtain ⟨x,y,hx,_,eq,dx,dy⟩ := orient big pr dv dir per bad
  have d := dx.of_dvd full
  have a := Nat.le_of_dvd (show 0<x-1 by omega) ((Nat.modEq_iff_dvd' hx.le).mp d.symm)
  have sd : 2*M*f ∣ 2*M*e*f := ⟨e,by ring⟩
  obtain ⟨v,hv,_,lv⟩ := residue mp m fr fd odd (dy.of_dvd (sd.trans full))
  have l : 2*M*A*B≤2*M*e*f := by gcongr
  have z : 2*B*(1+M/2)≤2*f*v := by gcongr
  apply (not_le.mpr cap)
  rw [eq]
  exact Nat.mul_le_mul (by omega) (by omega)

end BitRace.Duo
