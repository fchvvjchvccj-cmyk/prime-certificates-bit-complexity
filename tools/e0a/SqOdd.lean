import SqGate
namespace BitRace.Sq
variable {k d i t : ℕ}
theorem eig (_hk : 3≤k) (de : d^2=k+1) (od : ¬2 ∣ d) : 8 ∣ k := by
  have a := modSq d
  have b := Nat.prime_two.dvd_of_dvd_pow (m:=d) (n:=2)
  omega

theorem vcop (hk : 3≤k) (de : d^2=k+1) (i : ℕ) {a : ℕ} (da : a ∣ V k i) (oa : ¬2 ∣ a) :
    a.Coprime d := by
  have h : d ∣ k+1 := by rw [←de];exact dvd_pow_self _ (by decide)
  have u := (Nat.gcd_dvd_left a d).trans da
  have b := Nat.gcd_dvd_right a d
  by_cases di : 3 ∣ i
  · have l := (onV hk di).of_dvd (b.trans h)
    have t : a.gcd d ∣ 2 := Nat.modEq_zero_iff_dvd.mp (l.symm.trans (Nat.modEq_zero_iff_dvd.mpr u))
    exact Nat.eq_one_of_dvd_one (by rw [←(Nat.prime_two.coprime_iff_not_dvd.mpr oa).gcd_eq_one];exact Nat.dvd_gcd t (Nat.gcd_dvd_left _ _))
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right u).mp ((b.trans h).trans (off hk di).2))

theorem noFour (hk : 3≤k) (de : d^2=k+1) (od : ¬2 ∣ d)
    (hi : i≠0) (di : 4 ∣ i) (eq : d*U k i=3*t^2) : False := by
  obtain ⟨e,m,r,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi 2 (by decide)
  have l : 2≤e := by
    by_contra! no
    interval_cases e <;> norm_num at di <;> omega
  obtain ⟨b,rfl⟩ : ∃ b, e=b+2 := ⟨e-2,by omega⟩
  have v : 8 ∣ V k m := (oddK (sv hk) (eig hk de od) r).mpr (eig hk de od)
  have h : 16 ∣ V k (2*m)+2 := by
    rw [(twice hk m).2];exact (show 16 ∣ 8^2 by decide).trans (pow_dvd_pow_of_dvd v 2)
  obtain ⟨a,va⟩ : ∃ a, V k (2*m)=2*a := ⟨V k (2*m)/2,by omega⟩
  have aa : ¬2 ∣ a := by omega
  have al : a ∣ V k (2*m) := by rw [va];simp
  obtain ⟨w,u,c,_⟩ := peel hk al aa b
  have cp := ((vcop hk de _ al aa).mul_right (gcdUV hk al aa)).mul_right
    (c.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr aa).symm)
  rw [pow_succ,pow_succ,mul_assoc,mul_assoc,u,va] at eq
  rcases classify (t:=t) (by rw [←eq];ring) cp with ⟨x,hx⟩|⟨x,hx⟩ <;> have := modSq x <;> omega

theorem noThree (hk : 3≤k) (de : d^2=k+1) (od : ¬2 ∣ d)
    (hi : i≠0) (ei : 2 ∣ i) (fi : ¬4 ∣ i) (di : 3 ∣ i) (eq : d*U k i=3*t^2) : False := by
  obtain ⟨e,m,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi 3 (by decide)
  cases e with
  | zero => simp at di;contradiction
  | succ e =>
    have um : 2 ∣ m := (Nat.prime_two.dvd_mul.mp ei).resolve_left (fun r => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow r))
    obtain ⟨j,rfl⟩ := um
    have oj : ¬2 ∣ j := fun z => fi (dvd_mul_of_dvd_right (mul_dvd_mul_left 2 z) _)
    have v : 8 ∣ V k j := (oddK (sv hk) (eig hk de od) oj).mpr (eig hk de od)
    have f : 8 ∣ V k (2*j)+2 := by rw [(twice hk j).2];exact dvd_pow v (by decide)
    obtain ⟨l,a,na,va⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : V k (2*j)-1≠0) 3 (by decide)
    have al : a ∣ V k (2*j)-1 := by rw [va];simp
    have aa : ¬2 ∣ a := fun z => (by omega : ¬2 ∣ V k (2*j)-1) (z.trans al)
    obtain ⟨w,u,b,_⟩ := peelThree hk al na e
    have c : a.Coprime (V k (2*j)+1) := by
      have r := Nat.gcd_dvd_left a (V k (2*j)+1)
      have p := Nat.gcd_dvd_right a (V k (2*j)+1)
      have z := (Nat.dvd_add_right (r.trans al)).mp (show a.gcd (V k (2*j)+1) ∣ (V k (2*j)-1)+2 by rwa [show V k (2*j)-1+2=V k (2*j)+1 by omega])
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd z r).trans (dvd_of_eq (Nat.prime_two.coprime_iff_not_dvd.mpr aa).gcd_eq_one))
    have cd := c.of_dvd_right ((show d ∣ k+1 by rw [←de];exact dvd_pow_self _ (by decide)).trans (off hk h).2)
    have g : a.Coprime (U k (2*j)) := by
      apply Nat.coprime_of_dvd
      intro p hp pa pu
      have one := (ZMod.natCast_eq_zero_iff _ p).mpr (pa.trans al)
      rw [Nat.cast_sub (by omega),Nat.cast_one,sub_eq_zero] at one
      have y := congrArg (fun z : ℕ => (z:ZMod p)) (det hk (2*j))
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

theorem last {m : ℕ} (hk : 3≤k) (de : d^2=k+1) (od : ¬2 ∣ d)
    (om : ¬2 ∣ m) (tm : ¬3 ∣ 2*m) (eq : d*U k (2*m)=3*t^2) :
    ∃ x y z, d=z^2 ∧ U k m=x^2 ∧ V k m=3*y^2 := by
  have c := cop hk de tm
  rw [(twice hk m).1] at eq c
  have o : ¬2 ∣ U k m := fun a => (by decide : ¬2 ∣ 1) ((oddK (su hk) ((by decide : 2 ∣ 8).trans (eig hk de od)) om).mp a)
  have cp : (U k m).Coprime (V k m) := by
    apply Nat.coprime_of_dvd
    intro p hp pu pv
    have r := dvd_pow pu (by decide : 2≠0)
    have z := dvd_add (dvd_pow pv (by decide : 2≠0)) (dvd_mul_of_dvd_right r 4)
    rw [det hk m] at z
    have b := (Nat.dvd_add_left (dvd_mul_of_dvd_right r (k^2))).mp z
    have u : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from b)
    rcases (Nat.dvd_prime Nat.prime_two).mp u with l|l
    · exact hp.ne_one l
    exact o (l ▸ pu)
  have v := (c.symm.of_dvd_left (dvd_mul_right _ _)).mul_right cp.symm
  have g : V k m*(d*U k m)=3*t^2 := by rw [←eq];ring
  have r : 3 ∣ V k m := by
    by_cases td : 3 ∣ d
    · have z := (show 3 ∣ k+1 by rw [←de];exact dvd_pow td (by decide)).trans
        (off hk (show ¬3 ∣ m from fun j => tm (dvd_mul_of_dvd_right j _))).2
      rcases classify g v with ⟨x,hx⟩|⟨x,hx⟩ <;> have := sqThree x <;> omega
    have dk : 3 ∣ k := by
      have s : d^2%3=1 := by rw [Nat.pow_mod];rcases (show d%3=1 ∨ d%3=2 by omega) with l|l <;> rw [l]
      omega
    exact (oddK (sv hk) dk om).mpr dk
  obtain ⟨b,hb⟩ := r
  have bv : b ∣ V k m := by rw [hb];simp
  rw [hb,mul_assoc] at g
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) g
  obtain ⟨y,hy⟩ := extract e (v.of_dvd_left bv)
  rw [mul_comm] at e
  obtain ⟨w,hw⟩ := extract e (v.of_dvd_left bv).symm
  have q := c.of_dvd_right (dvd_mul_left _ _)
  obtain ⟨z,hz⟩ := extract hw q
  rw [mul_comm] at hw
  obtain ⟨x,hx⟩ := extract hw q.symm
  exact ⟨x,y,z,hz,hx,by rw [hb,hy]⟩

theorem clean {t : ℕ} (et : 2 ∣ t)
    (stop : ∀ k z m x y : ℕ, 3≤k → (z^2)^2=k+1 → ¬2 ∣ m →
       U k m=x^2 → V k m=3*y^2 → False) : Plus.Clean (3*t^2) := by
  intro a k d _ hk de lt p
  have od := pathOdd p hk de rfl lt
  obtain ⟨j,_,eq⟩ := rep p
  have ei : 2 ∣ j+1 := by
    have dv : 2 ∣ U k (j+1) := (Nat.prime_two.dvd_mul.mp (by rw [←eq];exact dvd_mul_of_dvd_right (dvd_pow et (by decide)) _)).resolve_left od
    by_contra no
    exact (by decide : ¬2 ∣ 1) ((oddK (su hk) ((by decide : 2 ∣ 8).trans (eig hk de od)) no).mp dv)
  have f : ¬4 ∣ j+1 := fun di => noFour hk de od (by omega) di eq.symm
  have h : ¬3 ∣ j+1 := fun di => noThree hk de od (by omega) ei f di eq.symm
  obtain ⟨m,hm⟩ := ei
  rw [hm] at f h eq
  obtain ⟨x,y,z,r,s,u⟩ := last hk de od (by omega) h eq.symm
  exact stop k z m x y hk (by rw [←r,de]) (by omega) s u
end BitRace.Sq
