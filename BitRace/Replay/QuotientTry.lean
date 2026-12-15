import BitRace.Replay.QuotientDescend

/-! A perfect power over Z, and its translate by a candidate label. -/
namespace BitRace.PowerClass.Scalar
open Polynomial
variable {n h t c : ℕ} {Q : ℤ[X]}

def Resolvent (n h t : ℕ) (Q : ℤ[X]) :=
  Q.Monic ∧ Q.natDegree * period n h = h.totient ∧
    Q ^ period n h = LocalNorm.equation h (probe n h t)

theorem exists_resolvent (pos : 0 < h) (cop : n.Coprime h) (t : ℕ) :
    ∃ Q : ℤ[X], Resolvent n h t Q := by
  let : NeZero (h:Closure) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure h
  have e := product t pos cop hz
  have nonzero := live pos cop
  have mon := quotient_monic Closure n h t
  obtain ⟨P,ok,eq⟩ := integral mon nonzero e.symm
  have q : LocalNorm.reduce Closure P = quotient Closure n h t := by
    apply unique_root (ok.map _) mon nonzero
    rw [← Polynomial.map_pow,eq]
    exact e
  have d := quotient_degree t pos cop hz
  rw [← q,LocalNorm.reduce,ok.natDegree_map] at d
  exact ⟨P,ok,d,eq⟩

theorem translated (n h t c : ℕ) : LocalNorm.equation h (line n h t c) =
    taylor (c:ℤ) (LocalNorm.equation h (probe n h t)) := by
  let φ := (taylorAlgHom (c:ℤ)).toRingHom
  have fixed : φ.comp (C : ℤ →+* ℤ[X]) = C := Subsingleton.elim _ _
  have shift : φ X = X+C (c:ℤ) := by change (taylor (c:ℤ) X) = _;simp
  have step : (LocalNorm.line (probe n h t)).map φ = LocalNorm.line (line n h t c) := by
    rw [LocalNorm.line,LocalNorm.line,line,Polynomial.map_sub,map_C,shift,
      Polynomial.map_map,fixed,Polynomial.map_sub,map_C,map_add]
    ring
  have size : (line n h t c).natDegree = (probe n h t).natDegree := by
    have lo := natDegree_sub_le (probe n h t) (C (c:ℤ))
    have hi := natDegree_add_le (line n h t c) (C (c:ℤ))
    rw [natDegree_C] at lo hi
    unfold line at *
    rw [sub_add_cancel] at hi
    omega
  change _ = φ _
  rw [LocalNorm.equation,LocalNorm.equation,← resultant_map_map,step,map_cyclotomic,size]

theorem Resolvent.translated (ok : Resolvent n h t Q) (c : ℕ) :
    LocalNorm.equation h (line n h t c) = (taylor (c:ℤ) Q) ^ period n h := by
  rw [Scalar.translated,← ok.2.2,taylor_pow]

theorem first_power {A : Type} [CommRing A] (f : A[X]) (d : ℕ)
    (zero : f.coeff 0 = 0) :
    (f^d).coeff d = (f.coeff 1)^d := by
  obtain ⟨g,e⟩ := X_dvd_iff.mpr zero
  rw [e,mul_pow,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_X_mul,
    coeff_zero_eq_eval_zero,eval_pow,coeff_zero_eq_eval_zero]

end BitRace.PowerClass.Scalar


/-! The reduced test rejects non-roots and multiple roots of a
degree phi(h)/d polynomial modulo the original input. -/
namespace BitRace.PowerClass.Scalar
open Polynomial
variable {n h t c : ℕ} {Q : ℤ[X]}

def Simple (n c : ℕ) (Q : ℤ[X]) :=
  (n:ℤ) ∣ Q.eval (c:ℤ) ∧ n.Coprime (Q.derivative.eval (c:ℤ)).natAbs

theorem unit (a : ℤ) (n : ℕ) :
    n.Coprime a.natAbs ↔ IsUnit (a : ZMod n) := by
  rw [Nat.coprime_comm,← ZMod.isUnit_iff_coprime,Nat.cast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Int.cast_neg]
    exact ⟨fun u => by simpa using u.neg,fun u => u.neg⟩

theorem term_eq (ok : Resolvent n h t Q) (zero : (n:ℤ) ∣ Q.eval (c:ℤ)) :
    (((LocalNorm.equation h (line n h t c)).coeff (period n h):ℤ):ZMod n) =
      ((Q.derivative.eval (c:ℤ):ℤ):ZMod n) ^ period n h := by
  let φ := Int.castRingHom (ZMod n)
  let P := (taylor (c:ℤ) Q).map φ
  have at0 : P.coeff 0 = 0 := by
    unfold P
    rw [coeff_map,taylor_coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zero
  have e := first_power P (period n h) at0
  unfold P at e
  rw [← Polynomial.map_pow,coeff_map,coeff_map,taylor_coeff_one] at e
  rw [ok.translated]
  exact e

theorem unit_eq (ok : Resolvent n h t Q) (pos : 0 < period n h)
    (zero : (n:ℤ) ∣ Q.eval (c:ℤ)) :
    n.Coprime ((LocalNorm.equation h (line n h t c)).coeff (period n h)).natAbs ↔
      n.Coprime (Q.derivative.eval (c:ℤ)).natAbs := by
  rw [unit,unit,term_eq ok zero,isUnit_pow_iff pos.ne']

theorem constant (ok : Resolvent n h t Q) (c : ℕ) :
    (LocalNorm.equation h (line n h t c)).coeff 0 = (Q.eval (c:ℤ))^(period n h) := by
  rw [ok.translated,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,taylor_coeff_zero]

theorem accept_of_simple (ok : Resolvent n h t Q) (pos : 1 < h)
    (cop : n.Coprime h) (lo : c < n) (hit : Simple n c Q) :
    Accept n h t c := by
  have d := live (by omega : 0 < h) cop
  refine ⟨pos,cop,lo,?_,(unit_eq ok d hit.1).mpr hit.2⟩
  rw [constant ok]
  exact dvd_pow hit.1 d.ne'

theorem simple_of_accept (ok : Resolvent n h t Q) (pr : n.Prime) (pass : Accept n h t c) :
    Simple n c Q := by
  have d := live (by have := pass.1;omega : 0 < h) pass.2.1
  have z := pass.2.2.2.1
  rw [constant ok,Int.natCast_dvd,Int.natAbs_pow] at z
  have v := Int.natCast_dvd.mpr (pr.dvd_of_dvd_pow z)
  exact ⟨v,(unit_eq ok d v).mp pass.2.2.2.2⟩

end BitRace.PowerClass.Scalar
