import BitRace.Replay.LocalSparse

/-! The other cyclotomic factors can be removed using a single
sparse polynomial and X^h-1. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset
variable {h d : ℕ} {f : ℤ[X]}

noncomputable def proper (h : ℕ) := ∏ i ∈ h.properDivisors, cyclotomic i ℚ

theorem wrap_eq (hp : 0 < h) :
    reduce ℚ (cyclotomic h ℤ) * proper h = reduce ℚ (wrap h) := by
  have eq := prod_cyclotomic_eq_X_pow_sub_one hp ℚ
  rw [← Nat.cons_self_properDivisors hp.ne',prod_cons] at eq
  simpa [reduce,proper,wrap] using eq

theorem avoid_one (mem : d ∈ h.properDivisors) :
    IsCoprime (reduce ℚ (screen h)) (cyclotomic d ℚ) := by
  have pos := Nat.pos_of_mem_properDivisors mem
  rw [isCoprime_comm,(cyclotomic.irreducible_rat pos).coprime_iff_not_dvd]
  intro dv
  let : NeZero (d:ℂ) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ d
  have root : (cyclotomic d ℂ).IsRoot z := isRoot_cyclotomic_iff.mpr hz
  have map := Polynomial.map_dvd (algebraMap ℚ ℂ) dv
  have eq : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [map_cyclotomic,reduce,Polynomial.map_map,eq] at map
  exact proper_nonzero mem hz (root.dvd map)

theorem apart (h : ℕ) : IsCoprime (reduce ℚ (screen h)) (proper h) :=
  IsCoprime.prod_right fun _ mem => avoid_one mem

theorem triple (hp : 0 < h) (nz : f ≠ 0) (deg : f.natDegree < h.totient) (r : ℕ) :
    ∃ P Q R : ℚ[X], P*reduce ℚ f + Q*reduce ℚ (screen h) + R*reduce ℚ (wrap h)
      = reduce ℚ (X-C (r:ℤ)) ∧ P.natDegree < h ∧ Q.natDegree < h ∧ R.natDegree ≤ h := by
  let W := reduce ℚ (wrap h)
  let T := reduce ℚ (screen h)
  let c := reduce ℚ (cyclotomic h ℤ)
  obtain ⟨P,V,ok,side,_⟩ := bezout hp nz deg r
  obtain ⟨A,B,id'⟩ := apart h
  let u := V*c*A
  let Q := u%W
  let R := V*B+(u/W)*T
  have wrap' : W.natDegree = h := (rational_deg _).trans (wrap_degree _)
  have tw : T.natDegree < h := (rational_deg _).trans_lt (screen_degree hp)
  have dp := side.trans_le (Nat.totient_le h)
  have dq : Q.natDegree < h :=
    (natDegree_mod_lt u (show W.natDegree ≠ 0 by omega)).trans_eq wrap'
  have e : P*reduce ℚ f+Q*T+R*W = reduce ℚ (X-C (r:ℤ)) := by
    have div : Q + W*(u/W) = u := EuclideanDomain.mod_add_div _ _
    have main : c * proper h = W := wrap_eq hp
    change A*T+B*proper h=1 at id'
    change P*reduce ℚ f+V*c=reduce ℚ (X-C (r:ℤ)) at ok
    have repl : u*T + V*B*W = V*c := by
      unfold u
      linear_combination V*c*id' - V*B*main
    change P*reduce ℚ f+Q*T+(V*B+(u/W)*T)*W=_
    linear_combination ok + repl + T*div
  refine ⟨P,Q,R,e,dp,dq,?_⟩
  by_cases zero : R = 0
  · simp [zero]
  have big : W ≠ 0 := by intro bad;rw [bad,natDegree_zero] at wrap';omega
  have low : R*W = reduce ℚ (X-C (r:ℤ))-(P*reduce ℚ f + Q*T) := by rw [← e];ring
  have lim : (R*W).natDegree ≤ 2*h := by
    rw [low]
    refine (natDegree_sub_le _ _).trans (max_le ?_
      ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
    · rw [rational_deg,natDegree_X_sub_C];omega
    · exact natDegree_mul_le.trans (by rw [rational_deg];have := Nat.totient_le h;omega)
    · exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul zero big,wrap'] at lim
  omega

end BitRace.LocalNorm.Short


/-! Global height bound independent of the largest coefficient of
the cyclotomic polynomial. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset
variable {h p k H : ℕ} {P Q R : ℚ[X]} {f : ℤ[X]}
noncomputable def remainder (r : ℕ) (h : ℕ) (f : ℤ[X]) (P Q R : ℚ[X]) :=
  X-C (r:ℤ) - (down P*f+down Q*screen h+down R*wrap h)

theorem low_remainder (r : ℕ) (hp : 0 < h)
    (eq : P*reduce ℚ f + Q*reduce ℚ (screen h) + R*reduce ℚ (wrap h)
      = reduce ℚ (X-C (r:ℤ))) :
    Height (remainder r h f P Q R) (mass f + h + 2) := by
  have e : reduce ℚ (remainder r h f P Q R) = frac P*reduce ℚ f +
      frac Q*reduce ℚ (screen h)+frac R*reduce ℚ (wrap h) := by
    simp only [remainder,frac,reduce,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul] at *
    linear_combination -eq
  intro i
  have le : |(reduce ℚ (remainder r h f P Q R)).coeff i| ≤
      ((mass f+mass (screen h)+mass (wrap h):ℕ):ℚ) := by
    rw [e,coeff_add,coeff_add,Nat.cast_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (product_bound _ _ _) (product_bound _ _ _)))
      (product_bound _ _ _))
  rw [reduce,coeff_map,Int.coe_castRingHom] at le
  change |(((remainder r h f P Q R).coeff i : ℤ) : ℚ)| ≤ _ at le
  rw [← Int.cast_abs,← Nat.cast_natAbs] at le
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add le_rfl (cost hp)) (wrap_mass h))
  exact_mod_cast le

theorem degree_remainder (r : ℕ) (deg : f.natDegree < h)
    (dp : P.natDegree < h) (dq : Q.natDegree < h) (dr : R.natDegree ≤ h) :
    (remainder r h f P Q R).natDegree ≤ 2*h := by
  have p := (drop_deg P).trans_lt dp
  have q := (drop_deg Q).trans_lt dq
  have z := (drop_deg R).trans dr
  have low := screen_degree (show 0<h by omega)
  refine (natDegree_sub_le _ _).trans (max_le ?_
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)))
  · rw [natDegree_X_sub_C];omega
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by rw [wrap_degree];omega)

theorem agrees [Fact p.Prime] (pos : 0 < h)
    (z : ZMod p) (P Q R : ℚ[X]) (x : ZMod p) (mem : x ∈ primitiveRoots h (ZMod p))
    (hit : (reduce (ZMod p) f).eval x = 0) :
    (reduce (ZMod p) (remainder z.val h f P Q R)).eval x = x-z := by
  have root := (mem_primitiveRoots pos).mp mem
  have first := live_zero pos root
  have last : (reduce (ZMod p) (wrap h)).eval x = 0 := by
    simp [reduce,wrap,root.pow_eq_one]
  unfold reduce at hit first last ⊢
  simp only [remainder,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    eval_sub,eval_add,eval_mul,eval_X,eval_C,hit,first,last,mul_zero,add_zero,
    sub_zero,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem uniform [Fact p.Prime] (pos : 0 < h) (cop : h.Coprime p)
    {z : ZMod p} (root : IsPrimitiveRoot z h) (nz : f ≠ 0) (deg : f.natDegree < k)
    (cap : k ≤ h.totient) (height : Height f H) (hit : (reduce (ZMod p) f).eval z = 0) :
    ∃ w : ℤ[X], Pass p h w ∧ w.natDegree ≤ 2*h ∧
      Height w ((k+h.totient)*H+h+2) := by
  have d := deg.trans_le cap
  obtain ⟨P,Q,R,eq,dp,dq,dr⟩ := triple pos nz d z.val
  let u := remainder z.val h f P Q R
  have fine : Height u (mass f+h+2) := low_remainder _ pos eq
  obtain ⟨i,lt,ok⟩ := pick (g := u) pos cop root hit (agrees pos z P Q R)
  have size := d.trans_le (Nat.totient_le h)
  refine ⟨_,ok,mix_degree (degree_remainder z.val size dp dq dr) size i,?_⟩
  intro j
  have m := mix_height fine height lt.le j
  rw [add_mul]
  have := mass_le deg height
  omega

end BitRace.LocalNorm.Short
