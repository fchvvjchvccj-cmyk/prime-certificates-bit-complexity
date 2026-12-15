import CubicPhase
import CubicBand
import CubicJump

/-! 只核验各块上的短指数关系，无须对原始点验证 n 次幂。 -/
namespace BitRace.CubicGate.Actual.Parts

variable {K : Type*} [Field K] {a b c : K} {A B M n p : ℕ}

theorem normExp (unit : a*b*c=1) (h : a^A=b^B) (g : b^A=c^B) :
    a^(A^2+A*B+B^2)=1 := by
  have u : a^(A^2)=c^(B^2) := by
    rw [sq,pow_mul,h,← pow_mul,mul_comm B A,pow_mul,g,← pow_mul,sq]
  have v : a^(A*B)=b^(B^2) := by rw [pow_mul,h,← pow_mul,sq]
  rw [pow_add,pow_add,u,v]
  calc
    _ = (a*b*c)^(B^2) := by rw [mul_pow,mul_pow]; ring
    _ = 1 := by rw [unit,one_pow]

theorem localPower (unit : a*b*c=1) (h : a^A=b^B) (g : b^A=c^B) (f : c^A=a^B)
    (e : M=A^2+A*B+B^2) (cp : B.Coprime M) (rel : A ≡ B*n [MOD M])
    (ne : a≠1) (j : ℕ) (fr : (j=0 ∧ a^p=a) ∨ (j=1 ∧ a^p=b) ∨ (j=2 ∧ a^p=c)) :
    1<orderOf a ∧ orderOf a ∣ M ∧ p ≡ n^j [MOD orderOf a] ∧ a^n=b := by
  have ha : a^M=1 := by rw [e]; exact normExp unit h g
  have hb : b^M=1 := by
    rw [e]
    exact normExp (by rw [show b*c*a=a*b*c by ring,unit]) g f
  have od := orderOf_dvd_of_pow_eq_one ha
  have pos : 0<M := by
    by_contra! bad
    have bz : B=0 := by nlinarith
    rw [bz,show M=0 by omega] at cp
    simp at cp
  have hc : c^M=1 := by
    rw [e]
    exact normExp (by rw [show c*a*b=a*b*c by ring,unit]) f h
  have ab := short cp rel ha hb h
  have bc := short cp rel hb hc g
  have pow : a^p=a^(n^j) := by
    rcases fr with ⟨rfl,x⟩|⟨rfl,x⟩|⟨rfl,x⟩
    · simpa using x
    · rwa [pow_one,ab]
    rwa [sq,pow_mul,ab,bc]
  refine ⟨?_,od,eqExp ha pos pow,ab⟩
  have op := Nat.pos_of_dvd_of_pos od pos
  by_contra! le
  have t := pow_orderOf_eq_one a
  rw [show orderOf a=1 by omega,pow_one] at t
  contradiction

theorem merge {d m v : ℕ} (copr : d.Coprime m)
    (a : p ≡ v [MOD d]) (b : p ≡ v [MOD m]) :
    p ≡ v [MOD d*m] := by
  have h := aligned a b
  have e := Nat.gcd_mul_lcm d m
  rw [show Nat.gcd d m=1 from copr,one_mul] at e
  rwa [e] at h

/-- 每个互素块可以使用不同的非平凡点，不查原点上的长幂。 -/
theorem independent {v : ℕ} (L : List Part)
    (cp : L.Pairwise (fun x y => x.size.Coprime y.size))
    (ok : ∀ u ∈ L, Rough u ∧ ∃ d : ℕ, 1<d ∧ d ∣ u.size ∧ p ≡ v [MOD d]) :
    ∃ d : ℕ, 0<d ∧ d ∣ mass L ∧ gain L≤d ∧ p ≡ v [MOD d] := by
  induction L with
  | nil => exact ⟨1,by decide,dvd_refl _,le_rfl,by simp [Nat.ModEq,Nat.mod_one]⟩
  | cons u us ih =>
    obtain ⟨rel,tail⟩ := List.pairwise_cons.mp cp
    obtain ⟨d,dp,dv,lo,e⟩ := ih tail (fun x h => ok x (List.mem_cons_of_mem _ h))
    obtain ⟨b,m,mp,md,em⟩ := ok u List.mem_cons_self
    have cmp : u.size.Coprime (mass us) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro y h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact rel x hx
    obtain ⟨r,pr,rd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    have low := (b r pr (dvd_trans rd md)).trans (Nat.le_of_dvd (by omega) rd)
    exact ⟨m*d,Nat.mul_pos (by omega) dp,mul_dvd_mul md dv,Nat.mul_le_mul low lo,
      merge ((cmp.of_dvd_left md).of_dvd_right dv) em e⟩

theorem independentPrime {j : ℕ} (L : List Part)
    (cp : L.Pairwise (fun x y => x.size.Coprime y.size))
    (ok : ∀ u ∈ L, Rough u ∧ ∃ d : ℕ, 1<d ∧ d ∣ u.size ∧ p ≡ n^j [MOD d])
    (take : mass L ∣ phi n) (pr : p.Prime) (dv : p ∣ n) (js : j<3)
    (ns : ∀ t : ℕ, n≠t*t)
    (cut : phi (n/(stride n*gain L+1)) < gain L) : n.Prime := by
  obtain ⟨d,_,dm,lo,e⟩ := independent L cp ok
  apply sharp ns (dvd_trans dm take) _ lo cut
  refine ⟨p,pr,dv,?_⟩
  interval_cases j
  · exact .inl (by simpa using e)
  · exact .inr (.inl (by simpa using e))
  exact .inr (.inr e)

end BitRace.CubicGate.Actual.Parts
