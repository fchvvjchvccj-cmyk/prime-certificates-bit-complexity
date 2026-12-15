import SqCarry
namespace BitRace.Sp
open Sq
variable {k i d t : ℕ}
theorem noTriple (hk : 3≤k) (de : d^2=k+1) (od : ¬2 ∣ d)
    (hi : i≠0) (oi : ¬2 ∣ i) (di : 3 ∣ i) (eq : d*U k i=3*t^2) : False := by
  obtain ⟨e,m,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi 3 (by decide)
  cases e with
  | zero => simp at di;contradiction
  | succ e =>
    have om : ¬2 ∣ m := fun z => oi (dvd_mul_of_dvd_right z _)
    have f : 8 ∣ V k m := (oddK (sv hk) (eig hk de od) om).mpr (eig hk de od)
    have big := monoV hk m
    obtain ⟨l,a,na,va⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : V k m-1≠0) 3 (by decide)
    have al : a ∣ V k m-1 := by rw [va];simp
    have aa : ¬2 ∣ a := fun z => (by omega : ¬2 ∣ V k m-1) (z.trans al)
    obtain ⟨w,u,b,_⟩ := peelThree hk al na e
    have c : a.Coprime (V k m+1) := by
      have r := Nat.gcd_dvd_left a (V k m+1)
      have p := Nat.gcd_dvd_right a (V k m+1)
      have z := (Nat.dvd_add_right (r.trans al)).mp (show a.gcd (V k m+1) ∣ (V k m-1)+2 by rwa [show V k m-1+2=V k m+1 by omega])
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd z r).trans (dvd_of_eq (Nat.prime_two.coprime_iff_not_dvd.mpr aa).gcd_eq_one))
    have cd := c.of_dvd_right ((show d ∣ k+1 by rw [←de];exact dvd_pow_self _ (by decide)).trans (off hk h).2)
    have g : a.Coprime (U k m) := by
      apply Nat.coprime_of_dvd
      intro p hp pa pu
      have one := (ZMod.natCast_eq_zero_iff _ p).mpr (pa.trans al)
      rw [Nat.cast_sub (by omega),Nat.cast_one,sub_eq_zero] at one
      have y := congrArg (fun z : ℕ => (z:ZMod p)) (det hk m)
      push_cast at y
      rw [one,(ZMod.natCast_eq_zero_iff _ p).mpr pu] at y
      have z : (3:ZMod p)=0 := by linear_combination -y
      have l := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z)
      rcases (Nat.dvd_prime Nat.prime_three).mp l with t|t
      · exact hp.ne_one t
      exact na (t ▸ pa)
    have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr na).symm
    have cp := ((cd.mul_right g).mul_right c).mul_right (b.mul_right (c3.pow_right l))
    rw [pow_succ,mul_assoc,u,va] at eq
    have sq : ∃ y, a=y^2 := by
      rcases classify (t:=t) (by rw [←eq];ring) cp with z|⟨x,r⟩
      · exact z
      omega
    obtain ⟨y,rfl⟩ := sq
    have y8 : y^2%8=1 := by have := modSq y;omega
    have l8 : 3^l%8=1 ∨ 3^l%8=3 := by
      clear * - l
      induction l with
      | zero => decide
      | succ l ih => rw [pow_succ,Nat.mul_mod];rcases ih with z|z <;> rw [z] <;> decide
    have z := Nat.mul_mod (3^l) (y^2) 8
    rw [y8] at z
    omega


theorem residue (hk : 3≤k) (e : 8 ∣ k) (oi : ¬2 ∣ i) :
    U k i%8=1 ∨ U k i%8=7 := by
  obtain ⟨m,rfl⟩ : ∃ m, i=2*m+1 := ⟨i/2,by omega⟩
  clear oi
  induction m with
  | zero => exact .inl rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega]
    have := zeroK (su hk) e (2*m+1)
    omega

theorem oddShape (hk : 3≤k) (de : d^2=k+1) (ot : ¬2 ∣ t)
    (eq : d*U k i=3*t^2) :
    ¬2 ∣ d ∧ ¬2 ∣ i ∧ ¬3 ∣ i ∧ ∃ x z, U k i=x^2 ∧ d=3*z^2 := by
  have a : ¬2 ∣ d*U k i := by rw [eq];exact fun h => ot (Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp h).resolve_left (by decide)))
  have od : ¬2 ∣ d := fun h => a (dvd_mul_of_dvd_left h _)
  have ei := eig hk de od
  have oi : ¬2 ∣ i := by
    rintro ⟨m,rfl⟩
    have two : 2 ∣ k := (by decide : 2 ∣ 8).trans ei
    have b : 2 ∣ V k m := by
      clear * - m two hk
      induction m using Nat.twoStepInduction with
      | zero => exact dvd_refl 2
      | one => exact two
      | more m h _ => exact (Nat.dvd_add_left h).mp (zeroK (sv hk) two m)
    rw [(twice hk m).1] at a
    exact a (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left b _) _)
  have ti : ¬3 ∣ i := fun h => noTriple hk de od (by omega) oi h eq
  have c := cop hk de ti
  have r := residue hk ei oi
  have sq : ∃ x, U k i=x^2 := by
    rw [mul_comm] at eq
    rcases classify eq c.symm with v|⟨x,hx⟩
    · exact v
    have := modSq x
    omega
  obtain ⟨x,hx⟩ := sq
  refine ⟨od,oi,ti,x,?_⟩
  rcases classify eq c with ⟨y,hy⟩|⟨z,hz⟩
  · rw [hy,hx,←mul_pow] at eq
    have nt : t ≠ 0 := by omega
    have z : 3 ∣ y*x := Nat.prime_three.dvd_of_dvd_pow (by rw [eq];simp : 3 ∣ (y*x)^2)
    obtain ⟨w,hw⟩ := z
    rw [hw] at eq
    have bad : t^2=3*w^2 := by nlinarith
    have wn : w≠0 := by intro h;rw [h] at bad;simp at bad;contradiction
    have q := congrArg (fun n : ℕ => n.factorization 3) bad
    simp [Nat.factorization_mul (by decide : (3:ℕ)≠0) (by positivity : w^2≠0),Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_three] at q
    omega
  exact ⟨z,hx,hz⟩
end BitRace.Sp
