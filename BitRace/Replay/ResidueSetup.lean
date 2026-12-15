import BitRace.BriefRace

/-! A finite coefficient box for the residue class 1 modulo F.
The 17 coordinates give more choices than eight Taylor residues. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {n a F x j i : ℕ}

def stride (n : ℕ) := (n.size+63)/64
def radix (a : ℕ) := 2^a
def edge (a j : ℕ) := radix a ^ (j+1)
def high (a j : ℕ) := radix a ^ (18+j)
def width (a j i : ℕ) := (8*(18+j)-i*(j+1))*a-5

abbrev Box (a j : ℕ) := (i : Fin 17) → Fin (2 ^ width a j i)
abbrev Slots (n : ℕ) := (i : Fin 8) → Fin (n ^ (8-i.val))

theorem bound (n : ℕ) : n < radix (stride n)^64 := by
  rw [radix,← pow_mul]
  exact Nat.size_le.mp (by unfold stride; omega)

theorem room (hj : j < 14) (hi : i < 17) : i*(j+1)+24 ≤ 8*(18+j) := by
  nlinarith

theorem width_exact (ha : 11 ≤ a) (hj : j < 14) (hi : i < 17) :
    width a j i + i*((j+1)*a)+5 = 8*(18+j)*a := by
  have h := room hj hi
  have t := Nat.mul_le_mul_right a h
  rw [add_mul,mul_assoc i] at t
  rw [width,Nat.sub_mul,mul_assoc i]
  omega

theorem scale (ha : 11 ≤ a) (hj : j < 14) (hi : i < 17) :
    2^width a j i * edge a j ^ i * 32 = high a j ^ 8 := by
  unfold edge high radix
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,show (32:ℕ) = 2^5 by rfl,← pow_add]
  congr 1
  rw [show a*((j+1)*i) = i*((j+1)*a) by ring, width_exact ha hj hi]
  ring

theorem span (ha : 11 ≤ a) (hj : j < 14) :
    (∑ i : Fin 17, width a j i) + 85 = 2312*a := by
  have h := sum_congr (s₁ := (univ : Finset (Fin 17))) rfl
    (fun i _ => width_exact ha hj i.isLt)
  have t : ∑ i : Fin 17, i.val = 136 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) 17,sum_range_id]
  simp only [sum_add_distrib,← sum_mul,t,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have e : 17*8*(18+j)*a=2312*a+136*((j+1)*a) := by ring
  omega

theorem more (ha : 11 ≤ a) (hj : j < 14) (hn : n < radix a ^ 64) :
    Fintype.card (Slots n) < Fintype.card (Box a j) := by
  simp only [Box,Slots,Fintype.card_pi,Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
  have sh : (∑ i : Fin 8, (8-i.val)) = 36 := by decide +kernel
  rw [sh]
  refine lt_of_le_of_lt (Nat.pow_le_pow_left hn.le 36) ?_
  rw [radix,← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by have := span ha hj;omega)

end BitRace.ClassBox


/-! The coefficient box yields a nonzero short integral polynomial,
using only a pigeonhole argument on its first eight translated coefficients. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {n a j : ℕ}

def Small (a j : ℕ) (P : ℤ[X]) : Prop :=
  (∑ i ∈ range 17, (P.coeff i).natAbs * edge a j ^ i) < high a j ^ 8

def Ticket (n r a j : ℕ) (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ 16 ∧ Small a j P ∧
    ∀ i < 8, (n : ℤ)^(8-i) ∣ (taylor (r:ℤ) P).coeff i

noncomputable def build (u : Box a j) : ℤ[X] :=
  ∑ i : Fin 17, C ((u i).val : ℤ) * X^i.val

theorem pick (u : Box a j) (i : Fin 17) :
    (build u).coeff i.val = (u i).val := by
  rw [build,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro k _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => ne (Fin.ext e.symm))]
  · simp

theorem distinct : Function.Injective (build (a := a) (j := j)) := by
  intro u v h
  funext i
  apply Fin.ext
  have same := congrArg (fun P : ℤ[X] => P.coeff i.val) h
  rw [pick,pick] at same
  exact_mod_cast same

theorem degree (u : Box a j) : (build u).natDegree ≤ 16 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (show i.val ≤ 16 by omega)

theorem small (ha : 11 ≤ a) (hj : j < 14) (u v : Box a j) :
    Small a j (build u-build v) := by
  let f (i : ℕ) := ((build u-build v).coeff i).natAbs * edge a j ^ i
  have h (i) (hi : i ∈ range 17) : f i * 32 ≤ high a j ^ 8 := by
    have hi' := mem_range.mp hi
    have eq : (build u-build v).coeff i =
        ((u ⟨i,hi'⟩).val : ℤ) - (v ⟨i,hi'⟩).val := by
      rw [coeff_sub,pick u ⟨i,hi'⟩,pick v ⟨i,hi'⟩]
    rw [← scale ha hj hi']
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    rw [eq]
    have l : (u ⟨i,hi'⟩).val < 2^width a j i := (u ⟨i,hi'⟩).isLt
    have r : (v ⟨i,hi'⟩).val < 2^width a j i := (v ⟨i,hi'⟩).isLt
    omega
  have t := sum_le_sum h
  rw [← sum_mul,sum_const,card_range,smul_eq_mul] at t
  have pos : 0 < high a j ^ 8 := by unfold high radix;positivity
  change ∑ i ∈ range 17, f i < _
  omega

noncomputable def residue (m : ℕ) (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x%m).toNat, (Int.toNat_lt (Int.emod_nonneg x (by omega))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

noncomputable def mark (hn : 0 < n) (r : ℕ) (u : Box a j) : Slots n :=
  fun i => residue _ (pow_pos hn _) ((taylor (r:ℤ) (build u)).coeff i)

theorem available (ha : 11 ≤ a) (hj : j < 14) (pos : 0 < n)
    (hn : n < radix a ^ 64) (r : ℕ) : ∃ P, Ticket n r a j P := by
  obtain ⟨u,v,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt (mark pos r) (more ha hj hn)
  refine ⟨build v - build u,sub_ne_zero.mpr (fun eq => ne (distinct eq.symm)),
    (natDegree_sub_le _ _).trans (max_le (degree _) (degree _)),small ha hj _ _,?_⟩
  intro i hi
  rw [map_sub,coeff_sub,← Int.modEq_iff_dvd]
  have m := congrArg Fin.val (congrFun h ⟨i,hi⟩)
  change (((taylor (r:ℤ) (build u)).coeff i)%(↑(n^(8-i)) : ℤ)).toNat =
    (((taylor (r:ℤ) (build v)).coeff i)%(↑(n^(8-i)) : ℤ)).toNat at m
  rw [Nat.cast_pow] at m
  have nz : (n:ℤ)^(8-i) ≠ 0 := by positivity
  have l := Int.emod_nonneg ((taylor (r:ℤ) (build u)).coeff i) nz
  have e := Int.emod_nonneg ((taylor (r:ℤ) (build v)).coeff i) nz
  unfold Int.ModEq
  omega

end BitRace.ClassBox


/-! Every divisor of the prescribed form in this bin forces an
ordinary integer root. No assumption of primality for the divisor. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {n a j F r p x : ℕ} {P : ℤ[X]}

theorem offset (data : F*r+1 = n) (shape : F*x+1 = p) (dv : p ∣ n) :
    (p:ℤ) ∣ (x:ℤ)-r := by
  have e : (x:ℤ) - r = x*(n:ℤ) - r*(p:ℤ) := by
    rw [← data,← shape]
    push_cast
    ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr dv) _)
    (dvd_mul_left _ _)

theorem Ticket.vanish (ticket : Ticket n r a j P) (dv : p ∣ n)
    (dz : (p:ℤ) ∣ (x:ℤ)-r) : (p:ℤ)^8 ∣ P.eval (x:ℤ) := by
  rw [← taylor_eval_sub (r:ℤ),eval_eq_sum_range]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i < 8
  · have h := dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr dv) (8-i)) (ticket.2.2.2 i hi)
    have e := mul_dvd_mul h (pow_dvd_pow_of_dvd dz i)
    rwa [← pow_add,Nat.sub_add_cancel hi.le] at e
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (le_of_not_gt hi)).trans
      (pow_dvd_pow_of_dvd dz i)) _

theorem Ticket.low (ticket : Ticket n r a j P) (hx : x ≤ edge a j) :
    (P.eval (x:ℤ)).natAbs < high a j ^ 8 := by
  rw [eval_eq_sum_range' (n := 17) (by have := ticket.2.1;omega)]
  refine lt_of_le_of_lt ((Int.natAbs_sum_le _ _).trans ?_) ticket.2.2.1
  apply sum_le_sum
  intro i _
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)

theorem Ticket.root (ticket : Ticket n r a j P) (data : F*r+1 = n)
    (big : radix a ^ 18 ≤ F) (shape : F*x+1 = p) (dv : p ∣ n)
    (lo : radix a ^ j ≤ x) (hi : x ≤ edge a j) : P.IsRoot (x:ℤ) := by
  have up : high a j ≤ p := by
    rw [high,pow_add]
    exact (Nat.mul_le_mul big lo).trans (by omega)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (ticket.vanish dv (offset data shape dv))
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  exact (ticket.low hi).trans_le (Nat.pow_le_pow_left up _)

end BitRace.ClassBox
