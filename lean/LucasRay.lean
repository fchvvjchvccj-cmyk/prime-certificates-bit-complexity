import LucasSplice

/-! 在两个共轭嵌入上计算射影终检。使用线性递推，不在合数环里除法。 -/
namespace LucasRay
open LucasSmooth BitRace.Hidden
variable {R K : Type} [CommRing R] [Field K] {n p i j : ℕ}

def seq (t m u : R) : ℕ → R
  | 0 => 1
  | 1 => u
  | k+2 => t*seq t m u (k+1)-m*seq t m u k

def test (a c : R) := seq (2*a-c) (a^2-a*c+c^2) (a+c)

theorem mapped {S : Type} [CommRing S] (f : R →+* S) (t m u : R) (k : ℕ) :
    f (seq t m u k)=seq (f t) (f m) (f u) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq]
  | more k x y => simp only [seq,map_sub,map_mul,x,y]

theorem maptest {S : Type} [CommRing S] (f : R →+* S) (a c : R) (k : ℕ) :
    f (test a c k)=test (f a) (f c) k := by
  simp only [test,mapped,map_add,map_sub,map_mul,map_ofNat,map_pow]

theorem eval (w v : R) (uv : w*v=1) (s : w+v= -1) (a c : R) (k : ℕ) :
    (1+w)*test a c k=(a+c*w)^k+w*(a+c*v)^k := by
  have t : 2*a-c=(a+c*w)+(a+c*v) := by linear_combination -c*s
  have m : a^2-a*c+c^2=(a+c*w)*(a+c*v) := by linear_combination -a*c*s-c^2*uv
  unfold test
  rw [t,m]
  induction k using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp only [seq,pow_one];linear_combination -c*uv
  | more k x y =>
    rw [seq, mul_sub, mul_left_comm (1+w), y, mul_left_comm (1+w), x]
    simp only [pow_succ]
    ring

theorem divide (w v : K) (uv : w*v=1) (s : w+v= -1) (three : (3:K)≠0)
    {a c : K} (hc : c≠0) (pos : 0 < i) (ok : test a c i=0) :
    a+c*w≠0 ∧ a+c*v≠0 ∧ ((a+c*w)/(a+c*v))^i= -w := by
  have diff : w-v≠0 := by
    intro h
    apply three
    linear_combination (w+v-1)*s - (w-v)*h - 4*uv
  have e := eval w v uv s a c i
  rw [ok,mul_zero] at e
  have u : a+c*v≠0 := by
    intro h
    rw [h,zero_pow pos.ne',mul_zero,add_zero] at e
    have x := eq_zero_of_pow_eq_zero e.symm
    exact mul_ne_zero hc diff (by linear_combination x-h)
  have b : (a+c*w)^i= -w*(a+c*v)^i := by linear_combination -e
  have t := mul_ne_zero (neg_ne_zero.mpr (left_ne_zero_of_mul_eq_one uv)) (pow_ne_zero i u)
  rw [←b] at t
  exact ⟨fun x => t (by rw [x,zero_pow pos.ne']),u,by rw [div_pow,div_eq_iff (pow_ne_zero i u)];exact b⟩

variable [Fact p.Prime] [CharP K p]

theorem direction (w v : K) (uv : w*v=1) (s : w+v= -1)
    (two : (2:K)≠0) (three : (3:K)≠0) {a c : K}
    (ap : a^p=a) (cp : c^p=c) (hc : c≠0) (si : Support i)
    (pos : 0<j) (ok : test a c (j*i)=0) : i*6 ∣ p-1 ∨ i*6 ∣ p+1 := by
  obtain ⟨ua,ub,hit⟩ := divide w v uv s three hc (Nat.mul_pos pos si.1) ok
  let x := (a+c*w)/(a+c*v)
  let y := (a+c*v)/(a+c*w)
  have unit : x*y=1 := by unfold x y; field_simp
  have h : (x^j)^i= -w := by rw [←pow_mul];exact hit
  have b : x^j*y^j=1 := by rw [←mul_pow,unit,one_pow]
  have h' : (y^j)^i= -v := by
    apply mul_left_cancel₀ (pow_ne_zero i (left_ne_zero_of_mul_eq_one b))
    rw [←mul_pow,b,one_pow,h,neg_mul_neg,uv]
  have ord := sixth si two three b (by rw [h,h'];linear_combination -s)
  rw [←ord]
  apply sign b
  have sw : (w+v)^p=w+v := by rw [s,←frobenius_def,map_neg,map_one]
  unfold x y
  rw [add_pow_char,pow_right_comm _ j p,pow_right_comm _ j p,div_pow _ _ p,div_pow _ _ p,
    add_pow_char,add_pow_char,mul_pow,mul_pow,ap,cp]
  rcases LucasBraid.flip uv sw with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g]
  rw [add_comm]

end LucasRay
