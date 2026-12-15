import BitRace.Replay.ShiftCore

/-! Equality at all h-th roots detects polynomial congruence when
the characteristic is coprime to h. -/
namespace BitRace.PowerClass.Shift
open Polynomial Finset
variable {n h a : ℕ} {K : Type} [Field K] {z : K}
    {F : Type} [Field F] {f g : F[X]}

theorem narrow (hi : 1 < h) (a : ℕ) (f : (ZMod n)[X]) :
    (perm h a f).natDegree < h := by
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans
    (by have := Nat.mod_lt (a*i) (by omega : 0 < h);omega)

theorem remainder (pos : 0 < h) (f : F[X]) :
    (f %ₘ (X^h-1)).natDegree < h := by
  have mon : ((X:F[X])^h-1).Monic := by simpa using monic_X_pow_sub_C (1:F) pos.ne'
  have deg : ((X:F[X])^h-1).natDegree=h := by simpa using natDegree_X_pow_sub_C (n:=h) (1:F)
  have no : ((X:F[X])^h-1)≠1 := by
    intro eq
    rw [eq,natDegree_one] at deg
    omega
  exact (natDegree_modByMonic_lt f mon no).trans_eq deg

theorem reduce (φ : F →+* K) (hz : z^h=1) (f : F[X]) :
    ((f %ₘ (X^h-1)).map φ).eval z = (f.map φ).eval z := by
  rw [modByMonic_eq_sub_mul_div,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
    eval_sub,eval_mul,eval_sub,eval_pow,eval_X,hz,eval_one,sub_self,zero_mul,sub_zero]

theorem zero_of_points (φ : F →+* K) (pos : 0 < h) (root : IsPrimitiveRoot z h)
    (size : f.natDegree < h) (all : ∀ x : K, x^h=1 → (f.map φ).eval x=0) :
    f=0 := by
  classical
  apply (Polynomial.map_eq_zero φ).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (nthRootsFinset h (1:K))
  · intro x hx
    exact all x ((mem_nthRootsFinset pos _).mp hx)
  · rw [root.card_nthRootsFinset]
    exact natDegree_map_le.trans_lt size

theorem dvd_of_points (φ : F →+* K) (pos : 0 < h) (root : IsPrimitiveRoot z h)
    (all : ∀ x : K, x^h=1 → (f.map φ).eval x=0) : X^h-1 ∣ f := by
  have mon : ((X:F[X])^h-1).Monic := by simpa using monic_X_pow_sub_C (1:F) pos.ne'
  apply (modByMonic_eq_zero_iff_dvd mon).mp
  exact zero_of_points φ pos root (remainder pos f) fun _ hx =>
    (reduce φ hx _).trans (all _ hx)

theorem eq_of_points (φ : F →+* K) (pos : 0 < h) (root : IsPrimitiveRoot z h)
    (left : f.natDegree < h) (right : g.natDegree < h)
    (all : ∀ x : K, x^h=1 → (f.map φ).eval x=(g.map φ).eval x) : f = g := by
  apply sub_eq_zero.mp
  apply zero_of_points φ pos root ((natDegree_sub_le f g).trans_lt (max_lt left right))
  intro x hx
  rw [Polynomial.map_sub,eval_sub,all x hx,sub_self]

end BitRace.PowerClass.Shift


/-! Build a binary-valued selector of one Frobenius orbit using
a single Bezout identity. Selection is only needed for existence. -/
namespace BitRace.PowerClass.Shift
open Polynomial Finset
variable {n h : ℕ} [Fact n.Prime] {P : (ZMod n)[X]}
    {K : Type} [Field K]

theorem picker (ok : Pass n h P) :
    ∃ f : (ZMod n)[X], f.natDegree < h ∧
      ∀ (K : Type) [Field K] (φ : ZMod n →+* K) (z : K), z^h=1 →
      ((P.map φ).eval z=0 → (f.map φ).eval z=1) ∧
      ((P.map φ).eval z≠0 → (f.map φ).eval z=0) := by
  have pr : n.Prime := Fact.out
  have pos : 0 < h := lt_trans Nat.zero_lt_one ok.1
  have unit : (h:ZMod n) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod n) n]
    exact pr.coprime_iff_not_dvd.mp ok.2.1
  have sep : ((X:(ZMod n)[X])^h-1).Separable := by
    simpa using separable_X_pow_sub_C (1:ZMod n) unit one_ne_zero
  have dv : P ∣ X^h-1 := ok.2.2.2.2.1.trans (cyclotomic.dvd_X_pow_sub_one _ _)
  obtain ⟨Q,e⟩ := dv
  rw [e] at sep
  obtain ⟨r,s,comb⟩ := sep.isCoprime
  refine ⟨(s*Q) %ₘ (X^h-1),remainder pos _,?_⟩
  intro K _ φ z hz
  rw [reduce φ hz,Polynomial.map_mul,eval_mul]
  have a := congrArg (fun g : (ZMod n)[X] => (g.map φ).eval z) e
  have b := congrArg (fun g : (ZMod n)[X] => (g.map φ).eval z) comb
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_one,
    eval_sub,eval_one,eval_mul,eval_pow,eval_X,hz,sub_self] at a
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    eval_add,eval_mul,eval_one] at b
  constructor
  · intro root
    rwa [root,mul_zero,zero_add] at b
  · intro nz
    rw [(mul_eq_zero.mp a.symm).resolve_left nz,mul_zero]

end BitRace.PowerClass.Shift
