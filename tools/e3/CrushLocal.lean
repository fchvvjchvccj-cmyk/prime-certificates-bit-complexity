import HiddenLocal

namespace BitRace.Crush
variable {K : Type} [Field K] {n q C D : ℕ}

def Witness (n C D : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n →
    ∃ e d : ℕ, 1<e ∧ 1<d ∧ e ∣ C ∧ d ∣ D ∧ e ∣ q-1 ∧ (d ∣ q-1 ∨ d ∣ q+1)

theorem residual {x : K} {f m : ℕ} (_hf : f≠0)
    (top : x^(f*m)=1) (drop : x^f≠1) (pos : 0 < m) :
    ∃ e : ℕ, 1<e ∧ e ∣ m ∧ e ∣ orderOf x := by
  refine ⟨orderOf (x^f),?_,orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,top]),?_⟩
  · have h := orderOf_dvd_of_pow_eq_one (show (x^f)^m=1 by rw [← pow_mul,top])
    have p := Nat.pos_of_dvd_of_pos h pos
    have a := pow_orderOf_eq_one (x^f)
    by_contra! l
    rw [show orderOf (x^f)=1 by omega,pow_one] at a
    contradiction
  · exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow])

theorem constLeft (nz : (728:K)≠0) : (3:K)^6 ≠ 1 := by
  intro h
  apply nz
  linear_combination h

theorem constRight {x y : K} (unit : x*y=1) (tr : x+y=10)
    (nz : (92198400:K)≠0) : x^8≠1 := by
  intro h
  have e : x^8+y^8=2 := by
    have a : y^8=1 := by
      have z := congrArg (fun v : K => v^8) unit
      simpa only [mul_pow,h,one_mul,one_pow] using z
    rw [h,a];ring
  rw [← Hidden.traceD unit,tr] at e
  apply nz
  norm_num [Hidden.D] at e ⊢
  linear_combination e

theorem recover [Fact q.Prime] [CharP K q] (b : 1<n)
    (left : n-1=6*C) (right : n+1=8*D)
    (nz : (3:K)≠0) (a : (728:K)≠0) (z : (92198400:K)≠0)
    (u v : K) (t : u+v=6) (m : u*v=3) (fr : u^n=v) (fr' : v^n=u) :
    ∃ e d : ℕ, 1<e ∧ 1<d ∧ e ∣ C ∧ d ∣ D ∧ e ∣ q-1 ∧ (d ∣ q-1 ∨ d ∣ q+1) := by
  have g : u*v≠0 := m ▸ nz
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp g
  have pow3 : (3:K)^(6*C)=1 := by
    rw [← left]
    apply mul_right_cancel₀ nz
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤n),one_mul,← m,mul_pow,fr,fr',mul_comm]
  have u3 : (3:K)^(q-1)=1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ,Nat.sub_add_cancel (Fact.out (p:=q.Prime)).pos,one_mul]
    simpa only [map_pow,map_ofNat] using congrArg (ZMod.castHom (dvd_refl q) K) (ZMod.pow_card (3 : ZMod q))
  have unit : (u/v)*(v/u)=1 := by field_simp
  have tr : u/v+v/u=10 := by
    field_simp
    linear_combination (u+v+6)*t-12*m
  have p : (u/v)^(8*D)=1 := by rw [← right,pow_succ,div_pow,fr,fr'];field_simp
  have stable : (u/v+v/u)^q=u/v+v/u := by
    rw [tr]
    simpa only [map_pow,map_ofNat] using congrArg (ZMod.castHom (dvd_refl q) K) (ZMod.pow_card (10 : ZMod q))
  obtain ⟨e,ee,ec,eo⟩ := residual (by decide) pow3 (constLeft a) (by omega)
  obtain ⟨d,dd,dc,di⟩ := residual (by decide) p (constRight unit tr z) (by omega)
  exact ⟨e,d,ee,dd,ec,dc,eo.trans (orderOf_dvd_of_pow_eq_one u3),
    (Hidden.sign unit stable).imp (di.trans ·) (di.trans ·)⟩
end BitRace.Crush
