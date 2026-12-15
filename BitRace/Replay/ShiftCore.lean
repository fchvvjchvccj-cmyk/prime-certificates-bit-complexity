import BitRace.OrbitBound

/-! An annihilator certificate in the cyclic polynomial ring.
All exponents in the actual tests are reduced modulo h. -/
namespace BitRace.PowerClass.Shift
open Finset Polynomial
variable {n h a p : ℕ} {K : Type} [Field K] {z : K} {f : (ZMod n)[X]}

noncomputable def perm (h a : ℕ) (f : (ZMod n)[X]) : (ZMod n)[X] :=
  ∑ i ∈ range (f.natDegree+1), C (f.coeff i) * X^(a*i%h)

structure Valid (n h : ℕ) (A : Finset ℕ) (f : (ZMod n)[X]) : Prop where
  high : 1 < h
  cop : n.Coprime h
  short : f.natDegree < h
  unit : ∃ i, IsUnit (f.coeff i)
  fixed : perm h (n%h) f = f
  block : ∀ a ∈ A, X^h-1 ∣ f * perm h a f

theorem fold (hz : z^h=1) (i : ℕ) : z^(i%h) = z^i := by
  calc
    _ = z^(i%h+h*(i/h)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem same (hz : z^h=1) {i j : ℕ} (eq : i ≡ j [MOD h]) : z^i=z^j := by
  rw [← fold hz i,← fold hz j,show i%h=j%h from eq]

theorem evaluation (φ : ZMod n →+* K) (hz : z^h=1) (a : ℕ) (f : (ZMod n)[X]) :
    ((perm h a f).map φ).eval z = (f.map φ).eval (z^a) := by
  conv_rhs => arg 2;arg 2;rw [f.as_sum_range_C_mul_X_pow]
  simp only [perm,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,fold hz,pow_mul]

variable {A : Finset ℕ}

theorem Valid.point (ok : Valid n h A f) (φ : ZMod n →+* K)
    (u : K) (hu : IsPrimitiveRoot u h) : ∃ x : K, x^h=1 ∧ (f.map φ).eval x ≠ 0 := by
  classical
  have pos : 0 < h := lt_trans Nat.zero_lt_one ok.high
  by_contra! all
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f.map φ)
    (nthRootsFinset h (1:K)) (fun x hx => all x ((mem_nthRootsFinset pos _).mp hx))
    (natDegree_map_le.trans_lt (ok.short.trans_eq hu.card_nthRootsFinset.symm))
  obtain ⟨i,unit⟩ := ok.unit
  have nz := (unit.map φ).ne_zero
  rw [← coeff_map,zero,coeff_zero] at nz
  contradiction

theorem Valid.keep (ok : Valid n h A f) (φ : ZMod n →+* K)
    (hz : z^h=1) (i : ℕ) : (f.map φ).eval (z^(n^i)) = (f.map φ).eval z := by
  induction i with
  | zero => rw [pow_zero,pow_one]
  | succ i ih =>
    have r : (z^(n^i))^h=1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
    have eq := evaluation φ r (n%h) f
    rw [ok.fixed,fold r n] at eq
    rw [pow_succ,pow_mul,← eq,ih]

theorem Valid.zeros (ok : Valid n h A f) (φ : ZMod n →+* K) (hz : z^h=1)
    (nz : (f.map φ).eval z ≠ 0) (ha : a ∈ A) : (f.map φ).eval (z^a) = 0 := by
  have r : ((X:K[X])^h-1).IsRoot z := by rw [IsRoot.def,eval_sub,eval_pow,eval_X,hz,eval_one,sub_self]
  have m := Polynomial.map_dvd φ (ok.block a ha)
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,Polynomial.map_mul] at m
  have eq := r.dvd m
  rw [IsRoot.def,eval_mul,evaluation φ hz] at eq
  exact (mul_eq_zero.mp eq).resolve_left nz

end BitRace.PowerClass.Shift


/-! The unknown prime factor acts by Frobenius. A short list of
forbidden exponent shifts can rule out every unwanted residue. -/
namespace BitRace.PowerClass.Shift
open Finset Polynomial
variable {n h p a : ℕ} {K : Type} [Field K] {A : Finset ℕ} {f : (ZMod n)[X]}

def Blocks (n h : ℕ) (A : Finset ℕ) :=
  ∀ x < h, x.Coprime h → ¬ Orbit n h x →
    ∃ a ∈ A, ∃ i < period x h, ∃ j < period n h, x^i ≡ a*n^j [MOD h]

theorem alive [Fact p.Prime] [CharP K p] (φ : ZMod n →+* K) (z : K)
    (nz : (f.map φ).eval z ≠ 0) (i : ℕ) : (f.map φ).eval (z^(p^i)) ≠ 0 := by
  induction i with
  | zero => simpa only [pow_zero,pow_one]
  | succ i ih =>
    rw [pow_succ,pow_mul,stable φ f]
    exact pow_ne_zero _ ih

theorem Valid.ban (ok : Valid n h A f) (pr : p.Prime) (dv : p ∣ n)
    (ha : a ∈ A) (i j : ℕ) : ¬ p^i ≡ a*n^j [MOD h] := by
  let : Fact p.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod p)
  let φ := ZMod.castHom dv K
  let : NeZero (h:K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact pr.coprime_iff_not_dvd.mp (ok.cop.of_dvd_left dv)⟩
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K h
  obtain ⟨z,hz,nz⟩ := ok.point φ u hu
  have r : (z^a)^h=1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  intro bad
  have hn := alive (p:=p) φ z nz i
  rw [same hz bad,pow_mul,ok.keep φ r j] at hn
  exact hn (ok.zeros φ hz nz ha)

theorem Valid.sound (ok : Valid n h A f) (cover : Blocks n h A) : Restricts n h := by
  refine ⟨ok.high,ok.cop,?_⟩
  intro p pr dv
  by_contra bad
  have c := ok.cop.of_dvd_left dv
  have live : ¬ Orbit n h (p%h) := by
    rintro ⟨i,hi,eq⟩
    exact bad ⟨i,hi,(Nat.mod_modEq p h).symm.trans eq⟩
  obtain ⟨a,ha,i,_,j,_,eq⟩ := cover (p%h) (Nat.mod_lt p (by have := ok.high;omega))
    (by show Nat.gcd (p%h) h = 1; rw [← Nat.gcd_rec, c.symm.gcd_eq_one]) live
  exact ok.ban pr dv ha i j (((Nat.mod_modEq p h).pow i).symm.trans eq)

end BitRace.PowerClass.Shift
