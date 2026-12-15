import SqMod
import SqSplit
namespace BitRace.Sq
variable {k d i a : ℕ}

theorem peel (hk : 3≤k) (da : a ∣ V k i) (odd : ¬2 ∣ a) (e : ℕ) :
    ∃ w, U k (2^e*(2*i))=V k i*U k i*w ∧ a.Coprime w ∧
      a ∣ V k (2^e*(2*i))^2-4 := by
  have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
  induction e with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨1,by rw [mul_one,(twice hk i).1],by simp,?_⟩
    rw [show V k (2*i)^2-4=(V k (2*i)+2)*(V k (2*i)-2) by
      have b := monoV hk (2*i)
      rw [Nat.sub_eq_iff_eq_add (by nlinarith : 4≤V k (2*i)^2)];nlinarith [Nat.sub_add_cancel b,congrArg (V k (2*i)*·) (Nat.sub_add_cancel b)] ,(twice hk i).2]
    exact dvd_mul_of_dvd_left (dvd_pow da (by decide)) _
  | succ e ih =>
    obtain ⟨w,u,v,b⟩ := ih
    let j := 2^e*(2*i)
    have vv : a.Coprime (V k j) := by
      apply Nat.coprime_of_dvd
      intro p hp pa pv
      have f := monoV hk j
      have h : p ∣ V k j^2-4 := pa.trans b
      have dd : p ∣ 4 := (Nat.dvd_add_right h).mp (by
        rw [Nat.sub_add_cancel (by nlinarith : 4≤V k j^2)]
        exact dvd_pow pv (by decide))
      exact hp.not_dvd_one (by rw [←(h2.pow_right 2).gcd_eq_one];exact Nat.dvd_gcd pa dd)
    rw [pow_succ',mul_assoc]
    refine ⟨w*V k j,by rw [(twice hk _).1,u];unfold j;ring,v.mul_right vv,?_⟩
    change a ∣ V k (2*j)^2-4
    have l := monoV hk (2*j)
    have h := (twice hk j).2
    rw [show V k (2*j)^2-4=V k j^2*(V k j^2-4) by
      rw [←h,show V k (2*j)+2-4=V k (2*j)-2 by omega]
      rw [Nat.sub_eq_iff_eq_add (by nlinarith : 4≤V k (2*j)^2)];nlinarith [Nat.sub_add_cancel l,congrArg (V k (2*j)*·) (Nat.sub_add_cancel l)]]
    exact dvd_mul_of_dvd_right b _

theorem gcdUV (hk : 3≤k) (da : a ∣ V k i) (odd : ¬2 ∣ a) : a.Coprime (U k i) := by
  apply Nat.coprime_of_dvd
  intro p hp pa pu
  have r := dvd_pow pu (by decide : 2≠0)
  have z := dvd_add (dvd_pow (pa.trans da) (by decide : 2≠0)) (dvd_mul_of_dvd_right r 4)
  rw [det hk i] at z
  have b := (Nat.dvd_add_left (dvd_mul_of_dvd_right r (k^2))).mp z
  have h : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from b)
  have := (Nat.dvd_prime Nat.prime_two).mp h
  rcases this with t|t
  · exact hp.ne_one t
  exact odd (t ▸ pa)

theorem peelThree (hk : 3≤k) (da : a ∣ V k i-1) (na : ¬3 ∣ a) (e : ℕ) :
    ∃ w, U k (3^e*(3*i))=U k i*(V k i-1)*(V k i+1)*w ∧ a.Coprime w ∧
      (V k (3^e*(3*i)):ZMod a)= -2 := by
  have t (j : ℕ) : U k (3*j)=U k j*(V k j-1)*(V k j+1) := by
    have s : V k j-1+1=V k j := by have := monoV hk j;omega
    have p := (triple hk j).1
    rw [←s] at p
    nlinarith [congrArg (fun z => U k j*(V k j-1)*(z+1)) s]
  have v (j : ℕ) : (V k (3*j):ZMod a)+3*V k j=(V k j:ZMod a)^3 := by simpa using congrArg (fun z : ℕ => (z:ZMod a)) (triple hk j).2
  induction e with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨1,by rw [t,mul_one],by simp,?_⟩
    have b := (ZMod.natCast_eq_zero_iff _ a).mpr da
    rw [Nat.cast_sub (by have := monoV hk i;omega),Nat.cast_one,sub_eq_zero] at b
    have r := v i
    rw [b] at r
    linear_combination r
  | succ e ih =>
    obtain ⟨w,u,h,r⟩ := ih
    let j := 3^e*(3*i)
    have b : a.Coprime ((V k j-1)*(V k j+1)) := by
      have p : ((V k j-1:ℕ):ZMod a)*↑(V k j+1)=3 := by
        rw [Nat.cast_sub (by have := monoV hk j;omega),Nat.cast_add,Nat.cast_one]
        unfold j;rw [r];ring
      have d : (V k j-1)*(V k j+1) ≡ 3 [MOD a] := by
        rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul];simpa using p
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,d,←Nat.gcd_rec]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr na).symm
    rw [pow_succ',mul_assoc]
    refine ⟨w*((V k j-1)*(V k j+1)),by rw [t,u];unfold j;ring,h.mul_right b,?_⟩
    have l := v j
    change (V k j:ZMod a)= -2 at r
    rw [r] at l
    change (V k (3*j):ZMod a)= -2
    linear_combination l
end BitRace.Sq
