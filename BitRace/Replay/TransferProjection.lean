import BitRace.Replay.TransferSelector
import BitRace.Replay.TransferTrace

/-! From one certified simple root, compute a normalized weighted
trace that evaluates every polynomial constant on its chosen orbit. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Polynomial Finset
open scoped Classical
variable {p h t c : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {Q : ℤ[X]}

def Target (p h t c : ℕ) (z : K) :=
  IsPrimitiveRoot z h ∧
  ∀ y ∈ primitiveRoots h K, (LocalNorm.reduce K (probe p h t)).eval y = (c:K) ↔ y ∈ walk p h z

theorem mark (ok : Accept p h t c) [IsAlgClosed K] : ∃ z : K, Target p h t c z := by
  obtain ⟨hi,cop,_,a,b⟩ := ok
  have pos : 0 < h := by omega
  obtain ⟨u,root⟩ := exists_root (K := K) cop
  let f := line p h t c
  let S := primitiveRoots h K
  let g (x : K) := (LocalNorm.reduce K f).eval x
  have eq : LocalNorm.values S g = LocalNorm.reduce K (LocalNorm.equation h f) :=
    (LocalNorm.spread _ root).symm
  have zero : (LocalNorm.values S g).coeff 0 = 0 := by
    rw [eq,LocalNorm.reduce,coeff_map,Int.coe_castRingHom,CharP.intCast_eq_zero_iff K p]
    exact a
  have unit : (LocalNorm.values S g).coeff (period p h) ≠ 0 := by
    rw [eq,LocalNorm.reduce,coeff_map,Int.coe_castRingHom,Ne,CharP.intCast_eq_zero_iff K p,
      Int.natCast_dvd]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp b
  obtain ⟨z,mem,hz⟩ := (LocalNorm.at_zero S g).mp zero
  have rt := (mem_primitiveRoots pos).mp mem
  have full : walk p h z = zeros S g :=
    eq_of_subset_of_card_le (orbit_zero pos cop rt hz)
      ((at_most unit).trans_eq (length p pos rt).symm)
  refine ⟨z,rt,?_⟩
  intro y hy
  have r := (mem_primitiveRoots pos).mp hy
  rw [full,zeros,mem_filter,and_iff_right (show y ∈ S from hy)]
  rw [evaluate p t pos r]
  exact (eq_test p t c pos r).symm

noncomputable def weight (p h t c : ℕ) (Q : ℤ[X]) :=
  (divided Q c).comp (probe p h t)

noncomputable def divisor (p h c : ℕ) (Q : ℤ[X]) :=
  (period p h:ℤ)*Q.derivative.eval (c:ℤ)

omit [Fact p.Prime] in
theorem mask {z : K} (tag : Target p h t c z)
    (q : Resolvent p h t Q) (pass : Simple p c Q) (high : 0 < h)
    (x : K) (hx : x ∈ primitiveRoots h K) :
    (LocalNorm.reduce K (weight p h t c Q)).eval x =
      if x ∈ walk p h z then ((Q.derivative.eval (c:ℤ):ℤ):K) else 0 := by
  have r := (mem_primitiveRoots high).mp hx
  have val : ((Q.eval (c:ℤ):ℤ):K) = 0 := (CharP.intCast_eq_zero_iff K p _).mpr pass.1
  change ((divided Q c).comp (probe p h t) |>.map (Int.castRingHom K)).eval x = _
  rw [map_comp,eval_comp]
  change (LocalNorm.reduce K (divided Q c)).eval ((LocalNorm.reduce K (probe p h t)).eval x) = _
  rw [selected _ (all q high r) val,tag.2 x hx]
  split <;> rfl

omit [Fact p.Prime] in
theorem weighted_trace {z : K} (tag : Target p h t c z)
    (q : Resolvent p h t Q) (pass : Simple p c Q) (hi : 0 < h) (cop : p.Coprime h)
    (G : ℤ[X]) (w : K) (constant : ∀ x ∈ walk p h z, (LocalNorm.reduce K G).eval x = w) :
    (sumAt h (weight p h t c Q * G) : K) = (divisor p h c Q:K)*w := by
  rw [trace_eval tag.1 hi]
  calc
    _ = ∑ x ∈ primitiveRoots h K, if x ∈ walk p h z then
        ((Q.derivative.eval (c:ℤ):ℤ):K)*w else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [LocalNorm.reduce,Polynomial.map_mul,eval_mul]
      change (LocalNorm.reduce K (weight p h t c Q)).eval x * (LocalNorm.reduce K G).eval x = _
      rw [mask tag q pass hi x hx]
      split
      next yes => rw [constant x yes]
      · rw [zero_mul]
    _ = _ := by
      have eq : (primitiveRoots h K).filter (fun x => x ∈ walk p h z) = walk p h z := by
        ext x
        rw [mem_filter,and_iff_right_of_imp (fun h => inside hi cop tag.1 h)]
      rw [← sum_filter,eq,sum_const,length p hi tag.1,nsmul_eq_mul,divisor,
        Int.cast_mul,Int.cast_natCast,mul_assoc]

end BitRace.PowerClass.Scalar.Transfer


/-! A selected source label yields new labels by a finite
weighted trace; neither a root in an extension field nor its orbit
appears in the computation. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Polynomial Finset
open scoped Classical
variable {p n h t c v a s r : ℕ} {Q : ℤ[X]}

noncomputable def readback (n h t c : ℕ) (Q G : ℤ[X]) :=
  ((sumAt h (weight n h t c Q * G):ZMod n)*(divisor n h c Q:ZMod n)⁻¹).val

noncomputable def request (n h v a s : ℕ) : ℤ[X] :=
  (probe n v s).comp (X^((h/v)*a))

noncomputable def reuse (n h t c : ℕ) (Q : ℤ[X]) (v a s : ℕ) :=
  readback n h t c Q (request n h v a s)

theorem divisor_unit (hp : p.Prime) (hi : 1 < h) (cop : p.Coprime h)
    (low : h < p) (pass : Simple p c Q) :
    IsUnit (divisor p h c Q:ZMod p) := by
  have pos : 0 < h := by omega
  have small : period p h ≤ h :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr pos)
      ((returns pos cop).mpr (Nat.ModEq.pow_totient cop))).trans (Nat.totient_le h)
  rw [divisor,Int.cast_mul,Int.cast_natCast]
  have ok : IsUnit (period p h:ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (live pos cop) (small.trans_lt low))).symm
  exact ok.mul ((Scalar.unit _ _).mp pass.2)

variable {K : Type} [Field K] [Fact p.Prime] [CharP K p] {z : K}

theorem read_eq (tag : Target p h t c z) (q : Resolvent p h t Q)
    (pass : Simple p c Q) (hi : 1 < h) (cop : p.Coprime h) (low : h < p)
    (G : ℤ[X]) (cut : r < p)
    (constant : ∀ x ∈ walk p h z, (LocalNorm.reduce K G).eval x = (r:K)) :
    readback p h t c Q G = r := by
  let A := sumAt h (weight p h t c Q * G)
  let B := divisor p h c Q
  have e : (A:K) = B*(r:K) := weighted_trace tag q pass (by omega) cop G _ constant
  have dv : (p:ℤ) ∣ A-B*(r:ℤ) := by
    rw [← CharP.intCast_eq_zero_iff K p,Int.cast_sub,Int.cast_mul,Int.cast_natCast,e,sub_self]
  have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] at m
  have nonzero : (B:ZMod p) ≠ 0 := (divisor_unit Fact.out hi cop low pass).ne_zero
  change ((A:ZMod p)*(B:ZMod p)⁻¹).val = r
  rw [m,mul_comm (B:ZMod p),mul_assoc,mul_inv_cancel₀ nonzero,mul_one,ZMod.val_natCast,
    Nat.mod_eq_of_lt cut]

omit [Fact p.Prime] [CharP K p] in
theorem projected (hi : 0 < h) (_hv : 0 < v) (dv : v ∣ h) (ca : a.Coprime v)
    (root : IsPrimitiveRoot z h) : IsPrimitiveRoot (z^((h/v)*a)) v := by
  rw [pow_mul]
  exact (root.pow hi (Nat.div_mul_cancel dv).symm).pow_of_coprime _ ca

omit [Fact p.Prime] [CharP K p] in
theorem request_value (hi : 0 < h) (hv : 0 < v) (dv : v ∣ h) (ca : a.Coprime v)
    (root : IsPrimitiveRoot z h) (cop : p.Coprime h) (s : ℕ) :
    ∀ x ∈ walk p h z, (LocalNorm.reduce K (request p h v a s)).eval x =
      (label p v (z^((h/v)*a))).eval (s:K) := by
  have rr := projected hi hv dv ca root
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have member := step_in i hv (cop.of_dvd_right dv) rr
  have next := (mem_primitiveRoots hv).mp (inside hv (cop.of_dvd_right dv) rr member)
  rw [request,LocalNorm.reduce,map_comp,Polynomial.map_pow,map_X,eval_comp,eval_pow,
    eval_X,← pow_mul,mul_comm (p^i),pow_mul]
  change (LocalNorm.reduce K (probe p v s)).eval _ = _
  rw [evaluate p s hv next,label,shared hv (cop.of_dvd_right dv) rr member,label]

end BitRace.PowerClass.Scalar.Transfer


/-! One source simple root answers every divisor request at a
separating target seed, for every unit exponent. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Finset Polynomial
open scoped Classical
variable {p h t c v a s : ℕ} {Q : ℤ[X]}

theorem transport {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (source : Accept p h t c) (q : Resolvent p h t Q) (small : h < p)
    (hi : 1 < v) (dv : v ∣ h) (ca : a.Coprime v) (escape : (s:K) ∉ bad K p v) :
    Test p v s (reuse p h t c Q v a s) := by
  obtain ⟨z,tag⟩ := mark (K := K) source
  have hp : p.Prime := Fact.out
  have cop := source.2.1
  have up : v < p := (Nat.le_of_dvd (by have := source.1;omega : 0<h) dv).trans_lt small
  have low : 0 < h := by have := source.1;omega
  have root := projected low (by omega) dv ca tag.1
  obtain ⟨r,cut,eq,ok⟩ := certify hi (cop.of_dvd_right dv) root escape
  have e : reuse p h t c Q v a s = r := by
    apply read_eq tag q (simple_of_accept q hp source) source.1 cop small _ cut
    exact fun x hx => (request_value low (by omega) dv ca tag.1 cop s x hx).trans eq
  rw [e]
  exact from_prime hp up ok

def Covers (p h t c : ℕ) (Q : ℤ[X]) (s : ℕ) :=
  ∀ v : ℕ, 1 < v → v ∣ h → ∀ a : ℕ, a.Coprime v → Test p v s (reuse p h t c Q v a s)

theorem bulk {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (source : Accept p h t c) (q : Resolvent p h t Q)
    (big : 131072 ≤ p.size) (limit : h ≤ threshold p ^ 2)
    (good : (s:K) ∉ allBad K p) : Covers p h t c Q s := by
  have hi := source.1
  intro v hv dv a cop
  have bound := (Nat.le_of_dvd (by omega : 0 < h) dv).trans limit
  apply transport (K := K) source q (limit.trans_lt (threshold_small big)) hv dv cop
  intro hit
  have mem : v ∈ moduli p := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,bound⟩,hv,source.2.1.of_dvd_right dv⟩
  exact good (mem_biUnion.mpr ⟨v,mem,hit⟩)

theorem same_value {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (source : Accept p h t c) (q : Resolvent p h t Q) (small : h < p)
    (escape : (s:K) ∉ bad K p h) :
    Test p h s (reuse p h t c Q h 1 s) :=
  transport source q small source.1 (dvd_refl _) (Nat.coprime_one_left h) escape

end BitRace.PowerClass.Scalar.Transfer
