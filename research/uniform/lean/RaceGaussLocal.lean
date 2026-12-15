import RaceGaussStart

/-! 在三次商环验证任意证书。通过自同构把已选的目标归一到负 T。 -/
noncomputable section
namespace BitRace.Gauss
open Coupled OrbitEnd.Joint.SumGate PlusTrace Polynomial
variable {K : Type} [Field K] {q n s k : ℕ}

def rel (n : ℕ) : Polynomial (ZMod n) := X^3+X^2-2*X-1
abbrev Ring3 (n : ℕ) := AdjoinRoot (rel n)
def word (a b c : ZMod n) : Ring3 n :=
  let f := AdjoinRoot.of (rel n)
  let t := AdjoinRoot.root (rel n)
  f a+f b*t+f c*t^2
def Pass (s k : ℕ) (Y : Ring3 n) :=
  powerSum Y 1 (2^s*7^k)= -AdjoinRoot.root (rel n)

theorem component [Fact q.Prime] [CharP K q] (z : K) (hz : IsPrimitiveRoot z 7)
    (ne : q≠7) : cubic (z+z^6)=0 ∧ (z+z^6)^(q^3)=z+z^6 := by
  have d : z*z^6=1 := by rw [←pow_succ',hz.pow_eq_one]
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one (by decide)))
      (pow_ne_zero 3 (left_ne_zero_of_mul_eq_one d)))
    rw [mul_zero];unfold cubic
    rw [mul_assoc,show z^3*((z+z^6)^3+(z+z^6)^2-2*(z+z^6)-1)=
      (z^2+1)^3+z*(z^2+1)^2-2*z^2*(z^2+1)-z^3 by
        rw [←show z*(z+z^6)=z^2+1 by linear_combination d];ring]
    linear_combination hz.pow_eq_one
  have h : q%7≠0 := by
    intro e
    exact ne (((Nat.dvd_prime (Fact.out : q.Prime)).mp
      (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide : 7≠1)).symm
  have u : q^3 ≡ 1 [MOD 7] ∨ q^3 ≡ 6 [MOD 7] := by
    have a := Nat.mod_modEq q 7
    have l := Nat.mod_lt q (by decide : 0<7)
    have e := (a.pow 3).symm
    interval_cases q%7 <;> first | contradiction | exact .inl (e.trans (by decide)) |
      exact .inr (e.trans (by decide))
  rw [add_pow_char_pow,pow_right_comm z 6]
  rcases u with u|u
  · rw [pow_eq_pow_of_modEq u hz.pow_eq_one,pow_one]
  · rw [pow_eq_pow_of_modEq u hz.pow_eq_one,←pow_mul,
        pow_eq_pow_of_modEq (by decide : 6*6 ≡ 1 [MOD 7]) hz.pow_eq_one,pow_one,add_comm]

theorem descend [Fact q.Prime] [CharP K q] [IsAlgClosed K] {y : K}
    (two : (2:K)≠0) (seven : (7:K)≠0) (fixed : y^(q^3)=y)
    (ok : cubic (-(powerSum y 1 (2^s*7^k)))=0) :
    2^(s+1)*7^(k+1) ∣ q^3-1 ∨ 2^(s+1)*7^(k+1) ∣ q^3+1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (y^2-4) (by decide : 0<2)
  let a := (y+r)/2
  let b := (y-r)/2
  have inv : a*b=1 := by unfold a b;field_simp;linear_combination -hr
  have sum : a+b=y := by unfold a b;field_simp;ring
  have ord := (terminal two seven inv s k).mp (by
    rw [pair_eq inv];rw [explicit sum.symm (by rw [inv,one_pow])] at ok;exact ok)
  let Q := q^3
  have v : a^Q+b^Q=a+b := by rw [←add_pow_char_pow,sum,fixed]
  have w : a^Q*b^Q=1 := by rw [←mul_pow,inv,one_pow]
  have eq : (a^Q-a)*(a^Q-b)=0 := by linear_combination a^Q*v-w+inv
  rw [←ord]
  rcases mul_eq_zero.mp eq with e|e
  · left;apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one inv)
    have qp := (Fact.out : q.Prime).pos
    rw [←pow_succ,Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)),one_mul]
    exact sub_eq_zero.mp e
  · right;apply orderOf_dvd_of_pow_eq_one
    change a^(Q+1)=1
    rw [pow_succ,sub_eq_zero.mp e,mul_comm,inv]

theorem malicious (hp : q.Prime) (gt : 2<q) (ne : q≠7) (dv : q ∣ n)
    (a b c : ZMod n) (v : Pass s k (word a b c)) :
    2^(s+1)*7^(k+1) ∣ q^3-1 ∨ 2^(s+1)*7^(k+1) ∣ q^3+1 := by
  let : Fact q.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod q)
  let g := (algebraMap (ZMod q) E).comp (ZMod.castHom dv (ZMod q))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E q]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have se : (7:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=7),Ne,CharP.cast_eq_zero_iff E q]
    exact fun h => ne (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one)
  let : NeZero (7:E) := ⟨se⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 7
  obtain ⟨u,t⟩ := component z hz ne
  have relz : eval₂ g (z+z^6) (rel n)=0 := by simpa [rel,cubic] using u
  let f := AdjoinRoot.lift g (z+z^6) relz
  have r := congrArg f v
  unfold f at r
  rw [mapSum,map_one,map_neg,AdjoinRoot.lift_root] at r
  have fix (x : ZMod n) : g x^(q^3)=g x := by
    have h : g x^q=g x := by simp [g,←map_pow,ZMod.pow_card]
    rw [pow_succ,pow_mul,pow_two,pow_mul,h,h,h]
  apply descend two se _ (s:=s) (k:=k) (y:=f (word a b c))
  · unfold f;rw [r,neg_neg];exact u
  · simp only [f,word,map_add,map_mul,map_pow,AdjoinRoot.lift_of,AdjoinRoot.lift_root,
        add_pow_char_pow,mul_pow,fix,t,pow_right_comm (z+z^6) 2 (q^3)]
end BitRace.Gauss
