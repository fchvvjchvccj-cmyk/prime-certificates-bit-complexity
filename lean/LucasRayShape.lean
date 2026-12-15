import LucasRayGate

/-! 同一真实因子的正负方向。只用阶的下界给小乘积设限，判别式不含未知阶。 -/
namespace LucasRayShape

variable {n x y u v E M L a b c : ℕ}

def delta (n a b : ℕ) := (a+b)^2+4*(a*b)*n

def clear (n M : ℕ) := ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → a*b≤M →
  ∃ q : ℕ, 1<q ∧ ∀ t : ℕ, t<q → delta n a b % q ≠ t^2 % q

theorem size (hx : x=E*u+1) (hy : y+1=E*v) (hv : 0<v) :
    E*(E-1)*(u*v)+E ≤ x*y+1 := by
  have h : 1≤E := Nat.pos_of_ne_zero (by intro t;rw [t,zero_mul] at hy;omega)
  have w : u≤u*v := by simpa using Nat.mul_le_mul_left u hv
  have r : x*y+1+E*u=E^2*(u*v)+E*v := by
    calc
      _ = (E*u+1)*(y+1) := by rw [hx];ring
      _ = _ := by rw [hy];ring
  have s : E*(E-1)*(u*v)+E*(u*v)=E^2*(u*v) := by
    rw [←add_mul,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h,pow_two]
  have m := Nat.mul_le_mul_left E w
  have f : E≤E*v := by simpa using Nat.mul_le_mul_left E hv
  omega

theorem square (hx : x=c*a+1) (hy : y+1=c*b) :
    delta (x*y) a b=(b*x+a*y)^2 := by
  have h : b*x=a*y+(a+b) := by
    calc
      _ = a*(c*b)+b := by rw [hx];ring
      _ = _ := by rw [←hy];ring
  have f : (a*b)*(x*y)=b*x*(a*y) := by ring
  unfold delta
  rw [mul_assoc 4,f,h]
  ring

theorem oriented (hn : n=x*y) (px : 1<x) (py : 1<y)
    (le : L≤E) (dir : E ∣ x-1) (right : E ∣ y+1)
    (small : n+1<L*(L-1)*(M+1)+L) (ok : clear n M) : False := by
  obtain ⟨u,hu⟩ := dir
  obtain ⟨v,hv⟩ := right
  have pu : 0<u := Nat.pos_of_ne_zero (by intro t;rw [t,mul_zero] at hu;omega)
  have pv : 0<v := Nat.pos_of_ne_zero (by intro t;rw [t,mul_zero] at hv;omega)
  have e : x=E*u+1 := by omega
  have p : u*v≤M := by
    by_contra! bad
    have q := Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)) bad) le
    exact (Nat.not_le.mpr small) (hn ▸ q.trans (size e hv pv) : _ ≤ n+1)
  let g := u.gcd v
  let a := u/g
  let b := v/g
  have pg : 0<g := Nat.gcd_pos_of_pos_left v pu
  have l : g*a=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have r : g*b=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have pa : 0<a := Nat.pos_of_ne_zero (by intro t;rw [t,mul_zero] at l;omega)
  have pb : 0<b := Nat.pos_of_ne_zero (by intro t;rw [t,mul_zero] at r;omega)
  have cap : a*b≤M := (Nat.mul_le_mul (Nat.div_le_self u g) (Nat.div_le_self v g)).trans p
  obtain ⟨q,hq,t⟩ := ok a b pa pb (Nat.coprime_div_gcd_div_gcd pg) cap
  have sq := square (c:=E*g) (a:=a) (b:=b) (x:=x) (y:=y)
    (by rw [mul_assoc,l,e]) (by rw [mul_assoc,r,hv])
  apply t ((b*x+a*y)%q) (Nat.mod_lt _ (by omega))
  rw [hn,sq]
  exact Nat.pow_mod _ _ _

theorem exclude (hn : n=x*y) (px : 1<x) (py : 1<y)
    (le : L≤E) (d : E ∣ n+1) (dir : E ∣ x-1 ∨ E ∣ x+1)
    (small : n+1<L*(L-1)*(M+1)+L) (ok : clear n M) : False := by
  rcases dir with l|r
  · have f := Nat.dvd_sub d (dvd_mul_of_dvd_left l y)
    rw [hn,Nat.sub_mul,one_mul,show x*y+1-(x*y-y)=y+1 by
      have : y≤x*y := by simpa using Nat.mul_le_mul_right y (Nat.le_of_lt px)
      omega] at f
    exact oriented hn px py le l f small ok
  have f := Nat.dvd_sub (dvd_mul_of_dvd_left r y) d
  rw [hn,add_mul,one_mul,show x*y+y-(x*y+1)=y-1 by omega] at f
  exact oriented (hn.trans (mul_comm _ _)) py px le f r small ok

end LucasRayShape
