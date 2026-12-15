import tools.e3.SignedShape
namespace BitRace.Signed

/-- 整数方向和规范迹的最终连接。辅助指数只需含足够二部。 -/
theorem gate {j n M h h' T H : ℕ} {a b t : ℤ}
    (big : 1<n) (odd : Odd n) (om : Odd M)
    (sa : a*a=1) (sb : b*b=1)
    (main : (n:ℤ)=(2^j:ℕ)*M+a) (sec : b*M=1+a*b*(2^j:ℕ)*t)
    (ht : 4*h=2^j*M) (hit : D (T:ZMod n) h=0) (miss : D (T:ZMod n) M ≠ T)
    (ah : 2^j ∣ 4*h') (aux : D (H:ZMod M) h'=0)
    (clear : ¬Pattern (a*n) (a*b*(2^j:ℕ)) (b*M) t) : n.Prime := by
  have co : M.Coprime n := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := M.gcd n
    have dm : (g:ℤ) ∣ (M:ℤ) := by exact_mod_cast Nat.gcd_dvd_left M n
    have dn : (g:ℤ) ∣ (n:ℤ) := by exact_mod_cast Nat.gcd_dvd_right M n
    have da : (g:ℤ) ∣ a := by
      rw [show a=(n:ℤ)-(2^j:ℕ)*M by linear_combination -main]
      exact dvd_sub dn (dvd_mul_of_dvd_right dm _)
    have one : (g:ℤ) ∣ 1 := sa ▸ dvd_mul_of_dvd_left da a
    have h1 : g ∣ 1 := by exact_mod_cast one
    exact Nat.eq_one_of_dvd_one h1
  have shape : 2^j ∣ M-1 ∨ 2^j ∣ M+1 := by
    have dis : b=1 ∨ b= -1 := by
      have a0 : (b-1)*(b+1)=0 := by linear_combination sb
      rcases mul_eq_zero.mp a0 with u|u <;> omega
    have pos : 1≤M := by have := Nat.odd_iff.mp om; omega
    rcases dis with d|d
    · left
      have z : ((2^j:ℕ):ℤ) ∣ ((M-1:ℕ):ℤ) := by
        rw [Nat.cast_sub pos,Nat.cast_one]
        rw [d] at sec
        exact ⟨a*t,by linear_combination sec⟩
      exact_mod_cast z
    right
    have z : ((2^j:ℕ):ℤ) ∣ ((M+1:ℕ):ℤ) := by
      rw [Nat.cast_add,Nat.cast_one]
      rw [d] at sec
      exact ⟨a*t,by linear_combination -sec⟩
    exact_mod_cast z
  apply prime big odd om co shape ht hit miss ah aux
  intro q e pr dv lt eb em ed qd
  exact clear (normalize sa sb (by positivity) main sec pr.one_lt dv lt eb em ed qd)

/-- 同一列权组合对所有真实尺度恒定。 -/
theorem combine (u v : ℚ) :
    195414*(-4232+2559*u+3779*v)+1891746*(-5110+3963*u+4047*v)+
    4619904*(2274-1731*u-1817*v)=11847588 := by ring

/-- 对数长度的迹计算，便于内核直接检查具体输入。 -/
def runPair (t : ℕ) (n : ℕ) : ℕ → ZMod n × ZMod n
  | 0 => (2,t)
  | k+1 =>
    let p := runPair t n ((k+1)/2)
    let z := p.1*p.2-t
    if (k+1)%2=0 then (p.1^2-2,z) else (z,p.2^2-2)
termination_by k => k
decreasing_by omega

theorem checkPair (t n k : ℕ) : runPair t n k=(D (t:ZMod n) k,D (t:ZMod n) (k+1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [runPair];rfl
    | succ k =>
      obtain ⟨x,y,xy,s⟩ := roots n t
      have dbl (l : ℕ) : D (t:ZMod n) (2*l)=D (t:ZMod n) l^2-2 := by
        apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod n)) (b:=(t:ZMod n)))
        rw [traceMap,map_sub,map_pow,traceMap,map_ofNat,map_natCast,← s,pair xy,pair xy,
          mul_comm 2 l,pow_mul,pow_mul]
        have g : x^l*y^l=1 := by rw [← mul_pow,xy,one_pow]
        linear_combination -2*g
      have adj (l : ℕ) : D (t:ZMod n) (2*l+1)=D (t:ZMod n) l*D (t:ZMod n) (l+1)-t := by
        apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod n)) (b:=(t:ZMod n)))
        rw [traceMap,map_sub,map_mul,traceMap,traceMap,map_natCast,← s,pair xy,pair xy,pair xy,
          mul_comm 2 l,pow_succ,pow_succ,pow_mul,pow_mul,pow_succ,pow_succ]
        have g : x^l*y^l=1 := by rw [← mul_pow,xy,one_pow]
        linear_combination -(x+y)*g
      rw [runPair,ih ((k+1)/2) (by omega)]
      dsimp only
      split
      · rw [← dbl,← adj]; congr 2 <;> omega
      · rw [← adj,← dbl]; congr 2 <;> omega

end BitRace.Signed
