import BitRace.Replay.StretchSparse
import Mathlib.Algebra.Polynomial.Inductions

/-! A packet proves a monic shape without assuming a coefficient field.
The implicit leading one cannot be forged by a zero divisor. Ordinary
coefficients may be zero after reduction; they do not change degree. -/
namespace BitRace.PowerClass.Stretch.Sparse
open Polynomial
variable {n : ℕ}

def width : Tape → ℕ
  | .top g => nat g
  | .more g _ r => nat g + width r

def slots : Tape → ℕ
  | .top _ => 1
  | .more _ _ r => slots r + 1

noncomputable def read (n : ℕ) : Tape → (ZMod n)[X]
  | .top g => X^(nat g - 1)
  | .more g v r => (read n r * X + C (nat v : ZMod n)) * X^(nat g - 1)

theorem monic [Nontrivial (ZMod n)] (p : Tape) :
    (read n p).Monic ∧ (read n p).natDegree+1=width p := by
  induction p with
  | top g =>
    rw [read,width,natDegree_X_pow]
    exact ⟨monic_X_pow _,Nat.sub_add_cancel (nat_pos g)⟩
  | more g v r ih =>
    have lead : (read n r * X + C (nat v : ZMod n)).Monic := by
      apply (ih.1.mul monic_X).add_of_left
      apply degree_lt_degree
      rw [natDegree_C,natDegree_mul_X ih.1.ne_zero]
      omega
    rw [read,width,natDegree_mul_X_pow _ lead.ne_zero,natDegree_add_C,natDegree_mul_X ih.1.ne_zero]
    have := nat_pos g
    exact ⟨lead.mul (monic_X_pow _),by omega⟩

theorem sound_check [Nontrivial (ZMod n)] {bits : Bits} (hit : scan .row bits=.ok) :
    ∃ p : Tape, bits=packet p ∧ (read n p).Monic ∧ (read n p).natDegree+1=width p := by
  obtain ⟨p,e⟩ := sound hit
  exact ⟨p,e,monic p⟩

theorem write (m : ℕ) (pos : 0 < m) : ∃ g, nat g=m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases unit : m=1
    · exact ⟨[],unit.symm⟩
    obtain ⟨g,eq⟩ := ih (m/2) (by omega) (by omega)
    refine ⟨decide (m%2=1)::g,?_⟩
    rw [nat,eq]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

def Clean (n : ℕ) : Tape → Prop
  | .top _ => True
  | .more _ v p => nat v<n ∧ Clean n p

theorem zero_prefix (n : ℕ) (p : Tape) :
    ∃ q : Tape, read n q = read n p * X ∧ slots q = slots p ∧ (Clean n p → Clean n q) := by
  cases p with
  | top g =>
    obtain ⟨h,eq⟩ := write (nat g+1) (by omega)
    refine ⟨.top h,?_,rfl,id⟩
    rw [read,read,eq,show nat g+1-1=nat g-1+1 by have := nat_pos g;omega,pow_succ]
  | more g v r =>
    obtain ⟨h,eq⟩ := write (nat g+1) (by omega)
    refine ⟨.more h v r,?_,rfl,id⟩
    rw [read,read,eq,show nat g+1-1=nat g-1+1 by have := nat_pos g;omega,pow_succ,mul_assoc]

noncomputable def count (p : (ZMod n)[X]) : ℕ :=
  ∑ i ∈ Finset.range (p.natDegree+1), if p.coeff i=0 then 0 else 1

theorem tail_count {p : (ZMod n)[X]} (pos : 0 < p.natDegree) :
    count p = count p.divX + if p.coeff 0 = 0 then 0 else 1 := by
  simp only [count,natDegree_divX_eq_natDegree_tsub_one,Nat.sub_add_cancel pos,coeff_divX]
  rw [Finset.sum_range_succ']

theorem tail_monic {p : (ZMod n)[X]} (m : p.Monic) (pos : 0 < p.natDegree) :
    p.divX.Monic := by
  rw [Monic,leadingCoeff,coeff_divX,natDegree_divX_eq_natDegree_tsub_one,Nat.sub_add_cancel pos]
  exact m

theorem encode [NeZero n] [Nontrivial (ZMod n)] (p : (ZMod n)[X]) (m : p.Monic) :
    ∃ q : Tape, read n q=p ∧ slots q=count p ∧ Clean n q := by
  by_cases c : p.natDegree=0
  · have : p=1 := eq_one_of_monic_natDegree_zero m c
    subst p
    exact ⟨.top [],by simp [read,nat],by simp [slots,count],trivial⟩
  have pos : 0<p.natDegree := by omega
  have small : p.divX.natDegree < p.natDegree := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  obtain ⟨r,hr,ar,cr⟩ := encode p.divX (tail_monic m pos)
  have rebuild := divX_mul_X_add p
  rw [tail_count pos]
  by_cases z : p.coeff 0 = 0
  · obtain ⟨s,hs,eq,f⟩ := zero_prefix n r
    rw [z,map_zero,add_zero] at rebuild
    exact ⟨s,by rw [hs,hr,rebuild],by rw [eq,ar,ite_eq_left z,Nat.add_zero],f cr⟩
  · have gt : 0 < (p.coeff 0).val := by
      by_contra! bad
      apply z
      have zero : (p.coeff 0).val=0 := by omega
      simpa only [zero,Nat.cast_zero] using (ZMod.natCast_zmod_val (p.coeff 0)).symm
    obtain ⟨v,eq⟩ := write _ gt
    refine ⟨.more [] v r,?_,by rw [slots,ar,ite_eq_right z],⟨by rw [eq];exact ZMod.val_lt _,cr⟩⟩
    rw [read,hr,eq,ZMod.natCast_zmod_val,rebuild,nat,Nat.sub_self,pow_zero,mul_one]
termination_by p.natDegree

theorem low_bits (g : Bits) : 2^g.length ≤ nat g := by
  induction g with
  | nil => exact le_rfl
  | cons x g ih => rw [List.length_cons,pow_succ,nat];omega

theorem economy {d : ℕ} (q : Tape) (clean : Clean n q) (fit : width q < 2^d) :
    charge q ≤ 2*(d+n.size)*slots q := by
  induction q with
  | top g =>
    have a : g.length<d := (Nat.lt_size.mpr (low_bits g)).trans_le (Nat.size_le.mpr fit)
    rw [charge,slots,mul_one]
    omega
  | more g v r ih =>
    rw [width] at fit
    have a : g.length<d := (Nat.lt_size.mpr (low_bits g)).trans_le (Nat.size_le.mpr (by omega))
    have c : v.length<n.size := Nat.lt_size.mpr ((low_bits v).trans clean.1.le)
    have rest := ih clean.2 (by omega)
    rw [charge,slots,Nat.mul_succ]
    omega

end BitRace.PowerClass.Stretch.Sparse
