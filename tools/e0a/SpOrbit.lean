import SpMass
namespace BitRace.Sp

theorem cut {R : Type*} [Monoid R] {x : R} {n d k : ℕ}
    (ord : orderOf x=n*d) (h : 0<n) (c : Nat.Coprime d k) :
    orderOf (x^(n*k))=d := by
  have f : orderOf (x^n)=d := by
    rw [orderOf_pow' x h.ne',ord,Nat.gcd_eq_right (dvd_mul_right _ _),Nat.mul_div_cancel_left _ h]
  by_cases z : k=0
  · rw [z,Nat.coprime_zero_right] at c
    simp [c,z]
  rw [pow_mul,orderOf_pow' _ z,f,c.gcd_eq_one,Nat.div_one]

theorem orbit {R : Type*} [Monoid R] {x : R} {m i B M : ℕ}
    (mp : 0 < m) (s : M=9*2^(4*m)-1) (h : orderOf x=9*2^(4*m)*B) (d : B ∣ M)
    (c : Nat.Coprime B 6) (l : i≤4*m) :
    orderOf (x^(27*2^i))=2^(4*m-i)*B ∧
    orderOf (x^(3*M*2^i))=3*2^(4*m-i) := by
  have eq : 2^i*2^(4*m-i)=2^(4*m) := by rw [←pow_add,Nat.add_sub_of_le l]
  have a : Nat.Coprime (2^(4*m-i)*B) 3 :=
    ((by decide : Nat.Coprime 2 3).pow_left _).mul_left (c.of_dvd_right (by decide))
  constructor
  · rw [show 27*2^i=(9*2^i)*3 by ring]
    apply cut _ (by positivity) a
    rw [h,←eq]
    ring
  obtain ⟨w,rfl⟩ := d
  have z : Nat.Coprime (B*w) 6 := by
    have f : 6 ∣ 9*2^(4*m) ∨ m=0 := by
      cases m with
      | zero => exact .inr rfl
      | succ m =>
        left
        rw [show 4*(m+1)=4*m+4 by omega,pow_add]
        exact ⟨24*2^(4*m),by ring⟩
    rcases f with t|rfl
    · have j := Nat.gcd_dvd_left (B*w) 6
      have b := (Nat.gcd_dvd_right (B*w) 6).trans t
      have e : 0<9*2^(4*m) := by positivity
      rw [show 9*2^(4*m)=B*w+1 by omega] at b
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right j).mp b)
    omega
  have cw := (z.of_dvd_left (dvd_mul_left w B)).symm
  have u : Nat.Coprime (3*2^(4*m-i)) w :=
    (cw.of_dvd_left (by decide : 3 ∣ 6)).mul_left ((cw.of_dvd_left (by decide : 2 ∣ 6)).pow_left _)
  rw [show 3*(B*w)*2^i=(3*B*2^i)*w by ring]
  have bp : 0<B := by
    by_contra! bad
    have : 0<2^(4*m) := by positivity
    rw [show B=0 by omega,zero_mul] at s
    omega
  apply cut _ (by positivity) u
  rw [h,←eq]
  ring

theorem twist {R : Type*} [CommMonoid R] {a b c d e f g : R} (x : a*b=c*d) (y : e*f=g) :
    (a*e)*(b*f)=(c*g)*d := by rw [mul_mul_mul_comm,x,y];ac_rfl

theorem weight {R : Type*} [CommMonoid R] (x y : R)
    {a b c d e f k i j : ℕ} (p : a+b=c+k*i) (q : d+e=f+k*j) :
    (x^a*y^d)*(x^b*y^e)=(x^c*y^f)*(x^k)^i*(y^k)^j := by
  rw [mul_mul_mul_comm,←pow_add,←pow_add,p,q,pow_add,pow_add,←pow_mul,←pow_mul]
  ac_rfl
end BitRace.Sp
