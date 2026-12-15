import PlusGate
namespace BitRace.Plus

theorem grow {k d x y : ℕ} (p : Path k d x y) (l : 3≤k) (e : d^2=k+1) :
    x<y ∧ (x=0 ∨ k*d≤y) := by
  induction p with
  | base => exact ⟨by by_contra! no; rw [show d=0 by omega] at e;nlinarith, .inl rfl⟩
  | @next x y z p h ih =>
    have v := Nat.mul_le_mul_right y l
    have t : y<z := by omega
    refine ⟨t,.inr ?_⟩
    rcases ih.2 with rfl|i
    · have b := Nat.le_of_dvd (by omega : 0<y) (common p).2
      nlinarith
    · omega

theorem cycle {k d x y : ℕ} (p : Path k d x y)
    (M : ℕ) (zero : (k:ZMod M)^2*d=d) :
    M ∣ y ∨ (y:ZMod M)=d ∨ (y:ZMod M)=k*d ∨ (y:ZMod M)= -(k*d) ∨ (y:ZMod M)= -d := by
  have f : let K := (k:ZMod M); let D := (d:ZMod M)
           ((x:ZMod M)=0 ∧ (y:ZMod M)=D) ∨
           ((x:ZMod M)=D ∧ (y:ZMod M)=K*D) ∨
           ((x:ZMod M)=K*D ∧ (y:ZMod M)=0) ∨
           ((x:ZMod M)=0 ∧ (y:ZMod M)= -(K*D)) ∨
           ((x:ZMod M)= -(K*D) ∧ (y:ZMod M)= -D) ∨
           ((x:ZMod M)= -D ∧ (y:ZMod M)=0) := by
    dsimp only
    induction p with
    | base => exact .inl ⟨by simp,rfl⟩
    | @next a b c p h ih =>
      have r : (c:ZMod M)=(k:ZMod M)*b-a := by
        rw [eq_sub_iff_add_eq,←Nat.cast_add,←Nat.cast_mul,add_comm,h]
      rcases ih with h|h|h|h|h|h <;> rw [r,h.1,h.2] <;>
        simp [←mul_assoc,←sq,zero]
  dsimp only at f
  rw [←ZMod.natCast_eq_zero_iff]
  tauto

theorem evenLarge {k d a H m : ℕ} (p : Path k d a H)
    (hh : H=3*4^m) (l : 3≤k) (e : d^2=k+1) (ap : 0<a)
    (de : 2 ∣ d) (b : 4≤d) : False := by
  have kd := (grow p l e).2.resolve_left (by omega)
  have u : 4≤k := by nlinarith
  have hd := (common p).2
  obtain ⟨r,hr⟩ := hd
  have he : 2 ∣ r := by
    by_contra no
    have c : Nat.Coprime r 4 := by
      have h := Nat.prime_two.coprime_iff_not_dvd.mpr no
      exact h.symm.pow_right 2
    have z := (c.pow_right m).dvd_of_dvd_mul_right (show r ∣ 3*4^m by rw [←hh,hr];simp)
    have t := Nat.le_of_dvd (by decide) z
    nlinarith
  let M := (k^2-1)*d
  have v : k^2-1+1=k^2 := by have : 1≤k^2 := (by nlinarith);omega
  have z : (k:ZMod M)^2*d=d := by
    have f : k^2*d=M+d := by unfold M;nlinarith [congrArg (· *d) v]
    rw [←Nat.cast_pow,←Nat.cast_mul,f];simp
  have ko : k%2=1 := by
    obtain ⟨i,hi⟩ := de
    rw [hi,show (2*i)^2=2*(2*i^2) by ring] at e;omega
  have mm : 2*d ∣ M := by
    have : 2 ∣ k^2-1 := by
      have : k^2%2=1 := by rw [Nat.pow_mod,ko]
      omega
    exact Nat.mul_dvd_mul_right this _
  have hm : 2*d ∣ H := by rw [hr,mul_comm 2];exact Nat.mul_dvd_mul_left d he
  have notzero (j : ℕ) (o : j%2=1) : ((j*d:ℕ):ZMod (2*d))≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro q
    have : 2 ∣ j := Nat.dvd_of_mul_dvd_mul_right (by omega) q
    omega
  have f : M ∣ H := by
    have g := ZMod.castHom mm (ZMod (2*d))
    have j := notzero 1 rfl
    have i := notzero k ko
    simp only [one_mul,Nat.cast_mul] at j i
    have y := (ZMod.natCast_eq_zero_iff H (2*d)).mpr hm
    rcases cycle p M z with h|h|h|h|h
    · exact h
    all_goals have t := congrArg g h; simp only [map_neg,map_mul,map_natCast,y] at t; simp_all
  have t : k^2-1 ∣ r := Nat.dvd_of_mul_dvd_mul_right (by omega)
    (show (k^2-1)*d ∣ r*d by rw [mul_comm r,←hr];exact f)
  have t2 : d^2-2 ∣ H := by
    have s : d^2-2 ∣ k^2-1 := ⟨k+1,by
      have i : d^2-2+1=k := by omega
      nlinarith [congrArg (· *k) i]⟩
    rw [hr]; exact dvd_mul_of_dvd_right (s.trans t) _
  obtain ⟨j,hj⟩ := de
  let w := 2*j^2-1
  have w1 : w+1=2*j^2 := by unfold w;have : 1≤j^2 := (by nlinarith);omega
  have w2 : d^2-2=w*2 := by have : 2≤d^2 := (by nlinarith); nlinarith [Nat.sub_add_cancel this]
  have cw := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ w by omega)).symm
  have z1 : w ∣ H := by rw [w2] at t2;exact (dvd_mul_right _ _).trans t2
  rw [hh] at z1
  have z2 := (cw.pow_right (2*m)).dvd_of_dvd_mul_right (show w ∣ 3*2^(2*m) by rw [pow_mul];exact z1)
  have := Nat.le_of_dvd (by decide) z2
  nlinarith
end BitRace.Plus
