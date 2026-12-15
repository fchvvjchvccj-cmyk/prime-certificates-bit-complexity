import RaceJacOrbit

/-! 同一坐标上的带符号幂碰撞。六边形格点的存在性在笔记中证明。 -/
namespace BitRace.Jac
open Polynomial
variable {F : Type} [Field F] {a b B : ℕ}

def window (B : ℕ) (x : ℤ) := -(B:ℤ) ≤ x ∧ x ≤ B

theorem hex {A C : ℤ} (ha : window B A) (hc : window B C) (hs : window B (A+C)) :
    max A 0 + max C 0 ≤ B ∧ max (-A) 0 + max (-C) 0 ≤ B := by
  unfold window at *
  omega

theorem difference {q r i j s t : ℕ} (hq : 1<q) (hr : 1<r) (co : Nat.Coprime q r)
    (dis : i≠s ∨ j≠t) : q^i*r^j≠q^s*r^t := by
  intro h
  have aux {u v w z : ℕ} (e : q^u*r^v=q^w*r^z) : u≤w := by
    have d : q^u ∣ q^w*r^z := by rw [←e]; exact dvd_mul_right ..
    exact (Nat.pow_dvd_pow_iff_le_right hq).mp (((co.pow_left u).pow_right z).dvd_of_dvd_mul_right d)
  have eq := le_antisymm (aux h) (aux h.symm)
  rw [eq] at h
  have e := Nat.eq_of_mul_eq_mul_left (pow_pos (show 0<q by omega) s) h
  have eq' := (pow_right_strictMono₀ hr).injective e
  exact dis.elim (fun d => d eq) (fun d => d eq')

theorem cap {I : Type} [Fintype I] (f : I → F) (inj : Function.Injective f)
    (sa : a≤B) (sb : b≤B) (ne : a≠b)
    (act : (∀ i, f i^a=f i^b) ∨ (∀ i, f i^a*f i^b=1)) :
    Fintype.card I ≤ 2*B := by
  by_contra! h
  rcases act with same|rev
  · have eq : (X:F[X])^a-X^b=0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
      · intro i
        rw [eval_sub,eval_pow,eval_pow,eval_X,same,sub_self]
      exact lt_of_le_of_lt (natDegree_sub_le ..) (by rw [natDegree_X_pow,natDegree_X_pow]; omega)
    have e := congrArg natDegree (sub_eq_zero.mp eq)
    rw [natDegree_X_pow,natDegree_X_pow] at e
    exact ne e
  have eq : (X:F[X])^(a+b)-1=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro i
      rw [eval_sub,eval_pow,eval_X,eval_one,pow_add,rev,sub_self]
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by rw [natDegree_X_pow,natDegree_one]; omega)
  have e := congrArg natDegree (sub_eq_zero.mp eq)
  rw [natDegree_X_pow,natDegree_one] at e
  omega

theorem fiberBound {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (B : ℕ) (fib : ∀ j, (Finset.univ.filter (fun i => f i=j)).card ≤ B) :
    Fintype.card I ≤ B*Fintype.card J := by
  simpa using Finset.card_le_mul_card_image_of_maps_to
    (s:=Finset.univ) (t:=Finset.univ) (f:=f) (fun i _ => Finset.mem_univ _) B (fun j _ => fib j)

theorem normCollision {d V X W Z : ℕ} (nz : 0<Z) (lower : V^d ∣ Z)
    (upper : Z≤2^d*W*X) (bound : 2^d*W*X<V^d) : False :=
  (not_lt_of_ge (Nat.le_of_dvd nz lower)) (lt_of_le_of_lt upper bound)

theorem close {n M h D H L : ℕ} (valid : ¬n.Prime → M≤h*(D*H))
    (limit : H≤L) (enough : h*(D*L)<M) : n.Prime := by
  by_contra bad
  exact (not_lt_of_ge ((valid bad).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ limit)))) enough

#print axioms hex
#print axioms difference
#print axioms cap
#print axioms fiberBound
#print axioms normCollision
#print axioms close
end BitRace.Jac
