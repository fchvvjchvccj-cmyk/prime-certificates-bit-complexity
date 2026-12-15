import BitRace.Replay.LocalRound
import BitRace.Replay.LocalRational
import BitRace.Replay.LocalTiny

/-! Avoid at most one scalar per unwanted primitive root. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {p h : ℕ} [Fact p.Prime] {z : ZMod p} {f g : ℤ[X]}

theorem outside (S : Finset (ZMod p)) (r : ZMod p) (inS : r ∈ S)
    (t : ZMod p → ZMod p) :
    ∃ i < S.card, ∀ x ∈ S, (i:ZMod p) = t x → x = r := by
  let T := (range S.card).image (fun i : ℕ => (i:ZMod p))
  have size : S.card ≤ p := by simpa only [ZMod.card] using card_le_univ S
  have inj : Set.InjOn (fun i : ℕ => (i:ZMod p)) ↑(range S.card) := by
    intro a ha b hb e
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt
      ((mem_range.mp ha).trans_le size) ((mem_range.mp hb).trans_le size)
  have count : ((S.erase r).image t).card < T.card := by
    have e : T.card = S.card := (card_image_of_injOn inj).trans (card_range _)
    rw [e]
    exact (card_image_le).trans_lt (card_erase_lt_of_mem inS)
  obtain ⟨a,ha,no⟩ := exists_mem_notMem_of_card_lt_card count
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine ⟨i,mem_range.mp hi,?_⟩
  intro x hx e
  by_contra different
  exact no (mem_image.mpr ⟨x,mem_erase.mpr ⟨different,hx⟩,e.symm⟩)

noncomputable def mix (f g : ℤ[X]) (i : ℕ) := g + C (i:ℤ)*f

theorem mix_eval (f g : ℤ[X]) (i : ℕ) (x : ZMod p) :
    (reduce (ZMod p) (mix f g i)).eval x =
      (reduce (ZMod p) g).eval x + i*(reduce (ZMod p) f).eval x := by
  simp [mix,reduce]

theorem pick (pos : 0 < h) (cop : h.Coprime p) (root : IsPrimitiveRoot z h)
    (hit : (reduce (ZMod p) f).eval z = 0)
    (data : ∀ x ∈ primitiveRoots h (ZMod p), (reduce (ZMod p) f).eval x = 0 →
        (reduce (ZMod p) g).eval x = x-z) :
    ∃ i < h.totient, Pass p h (mix f g i) := by
  let S := primitiveRoots h (ZMod p)
  let a (x : ZMod p) := (reduce (ZMod p) f).eval x
  let b (x : ZMod p) := (reduce (ZMod p) g).eval x
  have mem : z ∈ S := (mem_primitiveRoots pos).mpr root
  obtain ⟨i,bound,select⟩ := outside S z mem (fun x => -b x/a x)
  have bound' : i < h.totient := bound.trans_eq root.card_primitiveRoots
  let fun' (x : ZMod p) := (reduce (ZMod p) (mix f g i)).eval x
  have at_z : fun' z = 0 := by
    rw [show fun' z = _ from mix_eval f g i z,data z mem hit,hit]
    ring
  have uniq (x) (hx : x ∈ S) (zero : fun' x = 0) : x = z := by
    have e : b x + i*a x = 0 := (mix_eval f g i x).symm.trans zero
    by_cases is_zero : a x = 0
    · have eq : b x = x-z := data x hx is_zero
      rw [eq,is_zero,mul_zero,add_zero,sub_eq_zero] at e
      exact e
    · apply select x hx
      apply (eq_div_iff is_zero).mpr
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  have pair := (alone S fun').mpr ⟨z,mem,at_z,uniq⟩
  have eq : reduce (ZMod p) (equation h (mix f g i)) = values S fun' := spread _ root
  rw [← eq,reduce,coeff_map,coeff_map] at pair
  refine ⟨i,bound',pos,cop,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.1,
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr ?_⟩
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact pair.2

end BitRace.LocalNorm.Short


/-! Convert any nonzero short relation into an isolating relation.
There is no requirement that the given relation has a unique zero. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {p h H L k i : ℕ} {f g : ℤ[X]}

theorem mix_height (a : Height g L) (b : Height f H) (le : i ≤ h) :
    Height (mix f g i) (L+h*H) := by
  intro j
  rw [mix,coeff_add,coeff_C_mul]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (a j) ?_)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul le (b j)

theorem mix_degree (a : g.natDegree ≤ 2*h) (b : f.natDegree < h) (i : ℕ) :
    (mix f g i).natDegree ≤ 2*h := by
  refine (natDegree_add_le _ _).trans (max_le a ?_)
  exact (natDegree_C_mul_le _ _).trans (by omega)

theorem rest_degree (deg : f.natDegree < h.totient) (r : ℕ)
    {P Q : ℚ[X]} (dp : P.natDegree < h.totient) (dq : Q.natDegree ≤ h.totient) :
    (rest (X-C (r:ℤ)) f (cyclotomic h ℤ) P Q).natDegree ≤ 2*h.totient := by
  refine (natDegree_sub_le _ _).trans (max_le ?_
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
  · rw [natDegree_X_sub_C];omega
  · exact natDegree_mul_le.trans (Nat.add_le_add (drop_deg P) le_rfl |>.trans (by omega))
  · have bound := (drop_deg Q).trans dq
    exact natDegree_mul_le.trans (by rw [natDegree_cyclotomic];omega)

theorem right_value [Fact p.Prime] (cop : h.Coprime p) (pos : 0 < h)
    (z : ZMod p) (P Q : ℚ[X]) (x : ZMod p)
    (mem : x ∈ primitiveRoots h (ZMod p)) (hit : (reduce (ZMod p) f).eval x = 0) :
    (reduce (ZMod p) (rest (X-C (z.val:ℤ)) f (cyclotomic h ℤ) P Q)).eval x = x-z := by
  let : NeZero (h : ZMod p) := ⟨by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp cop.symm⟩
  have eq : (cyclotomic h (ZMod p)).eval x = 0 :=
    isRoot_cyclotomic_iff.mpr ((mem_primitiveRoots pos).mp mem)
  unfold reduce at hit ⊢
  simp only [rest,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    map_cyclotomic,eval_sub,eval_add,eval_mul,eval_X,eval_C,hit,eq,mul_zero,add_zero,
    sub_zero,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem isolate [Fact p.Prime] (pos : 0 < h) (cop : h.Coprime p)
    {z : ZMod p} (root : IsPrimitiveRoot z h) (nz : f ≠ 0) (deg : f.natDegree < k)
    (maxD : k ≤ h.totient) (height : Height f H) (hit : (reduce (ZMod p) f).eval z = 0) :
    ∃ w : ℤ[X], Pass p h w ∧ w.natDegree ≤ 2*h.totient ∧
      Height w ((k+h.totient)*H+mass (cyclotomic h ℤ)) := by
  have d := deg.trans_le maxD
  obtain ⟨P,Q,eq,dp,dq⟩ := bezout pos nz d z.val
  let g := rest (X-C (z.val:ℤ)) f (cyclotomic h ℤ) P Q
  have fine : Height g (mass f+mass (cyclotomic h ℤ)) := small_rest eq
  obtain ⟨i,lt,ok⟩ := pick (g := g) pos cop root hit (right_value cop pos z P Q)
  refine ⟨_,ok,mix_degree (rest_degree d z.val dp dq) d i,?_⟩
  intro j
  have m := mix_height fine height lt.le j
  rw [add_mul]
  have := mass_le deg height
  omega

end BitRace.LocalNorm.Short
