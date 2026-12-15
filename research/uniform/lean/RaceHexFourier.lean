import RaceHexMobius

/-! 整数傅里叶逆。四块不要求互素，只要求各自整除对应分圆值。 -/
namespace BitRace.Hex

def inv6 (a b c d e f : ℤ) : V :=
  ![a+b+2*c-d+2*e-f, a-b-c+2*d+e-2*f, a+b-c-d-e-f,
    a-b+2*c-d-2*e+f, a+b-c+2*d-e+2*f, a-b-c-d+e+f]

def four (x : V) : V :=
  ![x 0+x 1+x 2+x 3+x 4+x 5, x 0-x 1+x 2-x 3+x 4-x 5,
    x 0-x 2+x 3-x 5,x 1-x 2+x 4-x 5,x 0-x 2-x 3+x 5,-x 1-x 2+x 4+x 5]

theorem inverse (a b c d e f : ℤ) :
    four (inv6 a b c d e f)=(6:ℤ) • ![a,b,c,d,e,f] := by
  funext i;fin_cases i <;> simp [four,inv6] <;> ring

theorem liftSix {n : ℕ} {a b c d e f m₁ m₂ m₃ m₆ : ℤ}
    (u : m₁ ∣ n-1) (v : m₂ ∣ n+1) (w : m₃ ∣ (n:ℤ)^2+n+1)
    (z : m₆ ∣ (n:ℤ)^2-n+1) (h : m₁ ∣ a) (i : m₂ ∣ b)
    (j : m₃ ∣ c+d*n) (k : m₆ ∣ e-f*n) :
    m₁*m₂*m₃*m₆ ∣ ev n (inv6 a b c d e f) := by
  let x : ℤ := n
  let l := x-1
  let r := x+1
  let P := x^2+x+1
  let T := x^2-x+1
  have eql : ev n (inv6 a b c d e f)=
      a*r*P*T-l*b*P*T-l*r*(c+d*x)*T*(x+2)+l*r*P*(e-f*x)*(x-2)+
      l*r*P*T*(d+f) := by
    simp [ev,inv6,Fin.sum_univ_succ,l,r,P,T,x];ring
  rw [eql]
  apply dvd_add
  · apply dvd_add
    · apply dvd_sub
      · exact dvd_sub (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h v) w) z)
          (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul u i) w) z)
      · exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul u v) j) z) _
    · exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul u v) w) k) _
  · exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul u v) w) z) _

theorem product (n : ℤ) :
    (n-1)*(n+1)*(n^2+n+1)*(n^2-n+1)=n^6-1 := by ring

theorem height {H K n : ℕ} (h : n-1≤H*K) (big : 1<n) :
    2^(n.size-1)≤H*K+1 := by
  have l := Nat.lt_size.mpr (by omega : 2^0≤n)
  exact (Nat.lt_size.mp (by omega : n.size-1<n.size)).trans (by omega)

end BitRace.Hex
