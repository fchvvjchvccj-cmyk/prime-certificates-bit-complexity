import tools.e3.DuoXGate

namespace BitRace.DualGate

variable {E : Type} [Field E] {p n F H : ℕ}

structure Exact (x : E) (m : ℕ) : Prop where
  top : x^m=1
  lower : ∀ q : ℕ, q.Prime → q ∣ m → x^(m/q) ≠ 1

theorem readOrder {x : E} {m : ℕ} (e : Exact x m) : orderOf x=m :=
  orderOf_eq_of_pow_and_pow_div_prime e.top e.lower

theorem traceOne {x : E} (u : x≠0) : x+x⁻¹=2 ↔ x=1 := by
  constructor
  · intro r
    have q : (x-1)^2=0 := by
      have z := congrArg (fun y : E => x*y) r
      simp only [mul_add,mul_inv_cancel₀ u] at z
      linear_combination z
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero q)
  · rintro rfl;norm_num

theorem viaTrace {x : E} {m : ℕ} (u : x≠0)
    (t : x^m+(x^m)⁻¹=2)
    (l : ∀ q : ℕ, q.Prime → q ∣ m → x^(m/q)+(x^(m/q))⁻¹≠2) : Exact x m :=
  ⟨(traceOne (pow_ne_zero _ u)).mp t,fun q h e a => l q h e ((traceOne (pow_ne_zero _ u)).mpr a)⟩

theorem link {x : E} {m t : ℕ} (ne : (-1:E)≠1)
    (hm : 0 < m) (even : Even m) (ht : Odd t)
    (r : x^(m/2) = -1) (e : Exact x (2^val n*t)) :
    t ∣ m ∧ val m = val n := by
  obtain ⟨a,b⟩ := Twin.full_two hm even ne r
  rw [readOrder e] at a b
  have k : t≠0 := by rintro rfl; simp at ht
  have j : t.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h))
  rw [Nat.factorization_mul (by positivity) k,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_two.factorization_self,smul_eq_mul,mul_one,j,add_zero] at b
  exact ⟨(dvd_mul_left t _).trans a,b.symm⟩

theorem derive (d : Data n F H) (hp : p.Prime) (dv : p∣n) (po : Odd p)
    (ne : (-1:E)≠1) (D v α : E) (vpow : v^(p-1)=1)
    (neg : D^((p-1)/2) = -1) (pos : α^((p+1)/2) = -1)
    (l : Exact (D*v^2) (2^val (n-1)*F)) (r : Exact α (2^val (n+1)*H)) :
    Hit n F H p := by
  have g := hp.one_lt
  rw [Nat.odd_iff] at po
  have z : (D*v^2)^((p-1)/2) = -1 := by
    rw [mul_pow,neg,← pow_mul,show 2*((p-1)/2)=p-1 by omega,vpow,mul_one]
  obtain ⟨f,a⟩ := link (m:=p-1) ne (by omega) (Nat.even_iff.mpr (by omega)) d.fo z l
  obtain ⟨h,b⟩ := link (m:=p+1) ne (by omega) (Nat.even_iff.mpr (by omega)) d.ho pos r
  exact ⟨hp,dv,f,h,a,b⟩

theorem anisotropic {a b d : E} (bad : ∀ z : E, z^2 ≠ d) :
    a^2-d*b^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    by_cases e : b=0
    · simp [e] at h
      exact ⟨h,e⟩
    exfalso
    apply bad (a/b)
    rw [div_pow,div_eq_iff (pow_ne_zero _ e)]
    exact sub_eq_zero.mp h
  · rintro ⟨rfl,rfl⟩;ring

end BitRace.DualGate
