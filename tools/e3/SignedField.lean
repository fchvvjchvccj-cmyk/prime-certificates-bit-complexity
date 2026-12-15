import tools.e3.SignedTrace

namespace BitRace.Signed
variable {n T M h P j o q : ℕ}

theorem full (d : 2^j ∣ 4*h) (top : o ∣ 4*h) (neg : ¬o ∣ 2*h) : 2^j ∣ o := by
  obtain ⟨b,hb⟩ := top
  have odd : Odd b := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨u,hu⟩
    rw [hu,mul_add] at hb
    exact neg ⟨u,by omega⟩
  rw [hb] at d
  exact ((Nat.coprime_two_left.mpr odd).pow_left j).dvd_of_dvd_mul_right d

theorem frob {K : Type} [Field K] [CharP K q] (pr : q.Prime)
    {x y : K} (xy : x*y=1) (s : x+y=T) :
    orderOf x ∣ q-1 ∨ orderOf x ∣ q+1 := by
  let : Fact q.Prime := ⟨pr⟩
  have a : x^q+y^q=x+y := by
    rw [← add_pow_char,s,← frobenius_def,map_natCast]
  have b : x^q*y^q=1 := by rw [← mul_pow,xy,one_pow]
  have c : (x^q-x)*(x^q-y)=0 := by linear_combination x^q*a-b+xy
  rcases mul_eq_zero.mp c with u|u
  · left
    apply orderOf_dvd_of_pow_eq_one
    have z : x ≠ 0 := left_ne_zero_of_mul_eq_one xy
    apply mul_right_cancel₀ z
    rw [← pow_succ,Nat.sub_add_cancel pr.one_lt.le,one_mul,sub_eq_zero.mp u]
  right
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_succ,sub_eq_zero.mp u,mul_comm,xy]

/-- 在同一个域中同时保留负号、非平凡性和方向。 -/
theorem component (big : 1<n) (odd : Odd n) {x y w : Quad n T}
    (xy : x*y=1) (s : x+y=T) (hit : D (x+y) h=0)
    (st : w^2 ∣ w) (nz : w ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ∃ o : ℕ, o ∣ 4*h ∧ ¬o ∣ 2*h ∧
      (o ∣ q-1 ∨ o ∣ q+1) ∧ (∀ P : ℕ, w=x^P-1 → ¬o ∣ P) := by
  obtain ⟨I,hi,hw⟩ := visible st nz
  let K := Quad n T ⧸ I
  let : Field K := Ideal.Quotient.field I
  let f : Quad n T →+* K := Ideal.Quotient.mk I
  let q := ringChar K
  have dv : q ∣ n := by
    apply (CharP.cast_eq_zero_iff K q n).mp
    rw [← map_natCast (f.comp (algebraMap (ZMod n) (Quad n T))),ZMod.natCast_self,map_zero]
  let : NeZero q := ⟨by rintro eq; rw [eq,zero_dvd_iff] at dv; omega⟩
  have pr : q.Prime := (CharP.char_is_prime_of_pos K q).out
  have ne : (-1:K) ≠ 1 := by
    intro eq
    have z : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).mp (by push_cast; linear_combination -eq)
    have a := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp z
    rw [a] at dv
    exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dv)
  obtain ⟨a,b⟩ := halves xy hit
  refine ⟨q,pr,dv,orderOf (f x),orderOf_dvd_of_pow_eq_one ?_,?_,frob (q:=q)
    (T:=T) (x:=f x) (y:=f y) pr ?_ ?_,?_⟩
  · rw [← map_pow,b,map_one]
  · intro d
    apply ne
    rw [← map_one f,← map_neg,← a,map_pow,orderOf_dvd_iff_pow_eq_one.mp d,map_one]
  · rw [← map_mul,xy,map_one]
  · rw [← map_add,s,map_natCast]
  intro P eq d
  apply hw
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f w=0
  rw [eq,map_sub,map_pow,map_one,orderOf_dvd_iff_pow_eq_one.mp d,sub_self]

theorem liftHit {x y : Quad n T} (s : x+y=T) (hit : D (T:ZMod n) h=0) : D (x+y) h=0 := by
  rw [s,← map_natCast (algebraMap (ZMod n) (Quad n T)),← traceMap,hit,map_zero]

theorem mainOrder (big : 1<n) (odd : Odd n) (om : Odd M) (co : M.Coprime n)
    (shape : 2^j ∣ M-1 ∨ 2^j ∣ M+1) (ht : 4*h=2^j*M)
    (hit : D (T:ZMod n) h=0) (miss : D (T:ZMod n) M ≠ T) :
    ∃ q e : ℕ, q.Prime ∧ q ∣ n ∧ 1<e ∧ e ∣ M ∧
      (2^j*e ∣ q-1 ∨ 2^j*e ∣ q+1) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,y,xy,s⟩ := roots n T
  have H := liftHit s hit
  have pm : 0<M := by have := Nat.odd_iff.mp om; omega
  have z : x^(2^j) ≠ 1 := by
    apply drop xy shape pm
    rw [s]
    intro eq
    apply miss
    apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod n)) (b:=(T:ZMod n)))
    rw [traceMap,map_natCast,eq]
  have top : (x^(2^j))^M=1 := by rw [← pow_mul,← ht]; exact (halves xy H).2
  have unit : IsUnit (M:Quad n T) := by
    rw [← map_natCast (algebraMap (ZMod n) (Quad n T))]
    exact ((ZMod.isUnit_iff_coprime M n).mpr co).map _
  obtain ⟨q,pr,dv,o,d,neg,dir,keep⟩ :=
    component big odd xy s H (stable unit top) (sub_ne_zero.mpr z)
  have l := full (j:=j) (by rw [ht]; simp) d neg
  obtain ⟨e,he⟩ := l
  rw [ht,he] at d
  have em := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^j)).mp d
  have ee : 1<e := by
    have nz := Nat.pos_of_dvd_of_pos em pm
    have ne := keep (2^j) rfl
    by_contra! le
    rw [he,show e=1 by omega,mul_one] at ne
    exact ne dvd_rfl
  exact ⟨q,e,pr,dv,ee,em,he ▸ dir⟩
end BitRace.Signed
