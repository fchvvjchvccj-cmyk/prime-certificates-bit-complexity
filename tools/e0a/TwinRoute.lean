import TwinGlobal

/-! 在局部域中把两个可能的零因子分别变成整除约束。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover
variable {K : Type*} [Field K]

theorem target {x v : K} {r k a : ℕ} (u : x*v=1) (rp : r.Prime)
    (odd : (-1:K) ≠ 1) (ok : D (D (x+v) (2^a)) (k*r)=0)
    (unit : D (D (x+v) (2^a)) k ≠ 0) : 2^(a+2)*r ∣ orderOf x := by
  rw [compose u,zeroTrace u,show 2*(2^a*(k*r))=2^(a+1)*(k*r) by ring,pow_mul] at ok
  obtain ⟨e,d,h⟩ := force odd ok
  have ne : ¬ e ∣ k := by
    intro ek
    have hh : orderOf x ∣ 2^(a+2)*k := by rw [h]; exact Nat.mul_dvd_mul_left _ ek
    have z : (x^(2^(a+1)*k))^2=1 := by
      rw [← pow_mul,show 2^(a+1)*k*2=2^(a+2)*k by ring]
      exact orderOf_dvd_iff_pow_eq_one.mp hh
    rcases sq_eq_one_iff.mp z with pos|neg
    · rw [← pow_mul,← mul_assoc,pow_mul,pos,one_pow] at ok
      exact odd ok.symm
    · apply unit
      rw [compose u,zeroTrace u,show 2*(2^a*k)=2^(a+1)*k by ring]
      exact neg
  rw [h]
  exact Nat.mul_dvd_mul_left _ (peel rp d ne)

theorem other {x v : K} {j a s : ℕ} (u : x*v=1) (odd : (-1:K) ≠ 1)
    (bad : 2^s ∣ 2*(2^a*j)) (ok : D (D (x+v) (2^a)) j=0) :
    2*2^s ∣ orderOf x := by
  obtain ⟨b,h⟩ := bad
  rw [compose u,zeroTrace u,h,pow_mul] at ok
  obtain ⟨e,_,d⟩ := force odd ok
  rw [d,pow_succ,mul_comm 2]
  exact dvd_mul_right _ _

theorem route {p s a k r j : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (t : K) (stable : t^p=t) (two : (2:K)≠0)
    (rp : r.Prime) (bad : 2^s ∣ 2*(2^a*j))
    (ok : D (D t (2^a)) (k*r)*D (D t (2^a)) j=0)
    (unit : D (D t (2^a)) k≠0) :
    Signed (2^(a+2)*r) p ∨ Signed (2*2^s) p := by
  obtain ⟨x,v,u,rfl⟩ := root t two
  have odd : (-1:K) ≠ 1 := by intro h; exact two (by linear_combination -h)
  have pass (m : ℕ) (d : m ∣ orderOf x) : Signed m p :=
    (sign u stable).imp (dvd_trans d) (dvd_trans d)
  rcases mul_eq_zero.mp ok with h|h
  · exact Or.inl (pass _ (target u rp odd h unit))
  · exact Or.inr (pass _ (other u odd bad h))

theorem choose {n s a k r j c : ℕ}
    (pos : 1<n) (big : 4≤2^s) (split : n+1=2^s*(2*c+1))
    (rp : r.Prime) (bad : 2^s ∣ 2*(2^a*j))
    (t : ZMod n)
    (ok : D (D t (2^a)) (k*r)*D (D t (2^a)) j=0)
    (unit : IsUnit (D (D t (2^a)) k)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Signed (2^(a+2)*r) p := by
  apply select (by omega) (wrong big split)
  intro p pr pn
  have : Fact p.Prime := ⟨pr⟩
  let L := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom pn (ZMod p)
  let g := algebraMap (ZMod p) L
  have pn2 : ¬2 ∣ n := by
    have ps : 0<s := by by_contra! h; rw [show s=0 by omega,pow_zero] at big; omega
    have hd := dvd_mul_of_dvd_left (dvd_pow_self 2 ps.ne') (2*c+1)
    rw [← split] at hd
    omega
  have two : (2:L) ≠ 0 := by
    intro h
    have z : ((2:ℕ):L)=0 := by simpa using h
    have d := (CharP.cast_eq_zero_iff L p _).mp z
    exact pn2 (((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one) ▸ pn)
  have un := unit.map (g.comp f)
  have ht := congrArg (g.comp f) ok
  simp only [map_mul,map_zero,(mapTrace _ _ _).1] at ht un
  exact route (g (f t)) (by rw [← map_pow,ZMod.pow_card]) two rp bad ht un.ne_zero

end BitRace.TwinTrace
