import LucasProjective
import CubicSharp

/-! 未归一化射影见证。先确定唯一共用的素因子见证，再在域中处理比例。 -/
namespace LucasPivot
open BitRace.CubicGate BitRace.CubicGate.Actual
variable {n E d D : ℕ} {ι : Type*}

theorem radical (hn : 1 < n) (bound : ∀ p : ℕ, p.Prime → p ∣ n → n.factorization p ≤ E)
    (t : ℕ) : ¬ n ∣ t^E ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ t := by
  constructor
  · intro bad
    by_contra h
    apply bad
    have nz : n ≠ 0 := by omega
    by_cases z : t = 0
    · obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd hn.ne'
      have pos := (hp.factorization_pos_of_dvd nz div).trans_le (bound p hp div)
      simp [z,zero_pow pos.ne']
    apply (Nat.factorization_le_iff_dvd nz (pow_ne_zero _ z)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases e : n.factorization p = 0
      · simp [e]
      have dv := Nat.dvd_of_factorization_pos e
      have ht : p ∣ t := by by_contra k;exact h ⟨p,hp,dv,k⟩
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact (bound p hp dv).trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd z ht))
    · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  · rintro ⟨p,hp,dv,k⟩ e
    exact k (hp.dvd_of_dvd_pow (dv.trans e))

theorem joint (hn : 1 < n) (s : Finset ι) (t : ι → ℤ)
    (bound : ∀ p : ℕ, p.Prime → p ∣ n → n.factorization p ≤ E) :
    ((↑(∏ i ∈ s, t i) : ZMod n)^E ≠ 0) ↔
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ i ∈ s, ¬ (p : ℤ) ∣ t i := by
  rw [← Int.cast_pow,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,
    Int.natAbs_pow,Int.natAbs_prod,radical hn bound]
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
  simp only [Int.natCast_dvd]
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha,hp.dvd_mul,not_or,ih,Finset.forall_mem_insert]

theorem squares (hn : 1 < n) (s : Finset ι) (t : ι → ℤ) :
    ((↑(∏ i ∈ s, t i) : ZMod n)^(2^Nat.clog 2 n.size) ≠ 0) ↔
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ i ∈ s, ¬ (p : ℤ) ∣ t i := by
  apply joint hn
  intro p hp _
  have h := (hp.pow_dvd_iff_le_factorization (n := n) (by omega)).mpr
    (le_refl (n.factorization p))
  exact (Nat.lt_size.mpr ((Nat.pow_le_pow_left hp.two_le _).trans
    (Nat.le_of_dvd (by omega) h))).le.trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem finish (hn : 1 < n) (s : Finset ι) (t : ι → ℤ)
    (check : (↑(∏ i ∈ s, t i) : ZMod n)^(2^Nat.clog 2 n.size) ≠ 0)
    (localize : ∀ p : ℕ, p.Prime → p ∣ n → (∀ i ∈ s, ¬ (p : ℤ) ∣ t i) → orbit n d p)
    (ns : ∀ a, n ≠ a*a) (hd : d ∣ phi n) (lo : D ≤ d)
    (cut : phi (n / (stride n * D + 1)) < D) : n.Prime := by
  obtain ⟨p,hp,dv,ok⟩ := (squares hn s t).mp check
  exact sharp ns hd ⟨p,hp,dv,localize p hp dv ok⟩ lo cut

variable {K : Type*} [Field K]

theorem proportional (a b : ι → K) (i : ι) (hi : a i ≠ 0)
    (test : ∀ j, j ≠ i → a i * b j = a j * b i) :
    ∃ r : K, b = r • a := by
  refine ⟨b i / a i,funext fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : j = i
  · rw [h,div_mul_cancel₀ _ hi]
  · field_simp
    linear_combination test j h

/-- 不要求顶层比例系数预先非零，零坐标由旧图册的循环方程排除。 -/
theorem recover {C l p k : ℕ} [Fact l.Prime] {x y z : K}
    (hl : l = C*C+C*D+D*D) (hC : 0 < C) (co : D.Coprime l) (dir : D*n ≡ C [MOD l])
    (a b : ι → K) (i : ι) (hi : a i ≠ 0)
    (test : ∀ j, j ≠ i → a i * b j = a j * b i)
    (ev : (ι → K) →ₗ[K] (Fin 3 → K))
    (ea : ev a = ![x^C,y^C,z^C]) (eb : ev b = ![y^D,z^D,x^D])
    (ne : x ≠ y) (hk : k < 3)
    (fr : (x/y)^p = (![x/y,y/z,z/x] : Fin 3 → K) ⟨k,hk⟩) : p ≡ n^k [MOD l] := by
  obtain ⟨r,rfl⟩ := proportional a b i hi test
  rw [map_smul,ea] at eb
  have u : r*x^C = y^D := congrFun eb 0
  have v : r*y^C = z^D := congrFun eb 1
  have w : r*z^C = x^D := congrFun eb 2
  apply LucasProjective.chart hl hC co dir ne _ _ _ hk fr
  · rw [← v,← u]; ring
  · rw [← w,← v]; ring
  · rw [← u,← w]; ring

/-- 复合块保留每个不同素因子的一次降阶。 -/
theorem fullOrder {G : Type*} [Group G] (x : G) (top : x^d = 1)
    (lower : ∀ q : ℕ, q.Prime → q ∣ d → x^(d/q) ≠ 1) : orderOf x = d := by
  obtain ⟨k,h⟩ := orderOf_dvd_of_pow_eq_one top
  by_cases hk : k = 1
  · simpa [hk] using h.symm
  obtain ⟨q,hq,m,hm⟩ := Nat.exists_prime_and_dvd hk
  have e : d = q * (orderOf x * m) := by rw [h,hm]; ring
  exfalso
  apply lower q hq (dvd_of_mul_right_eq _ e.symm)
  rw [e,Nat.mul_div_cancel_left _ hq.pos,pow_mul,pow_orderOf_eq_one,one_pow]

end LucasPivot
