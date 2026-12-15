import BitRace.Replay.PackShift
import BitRace.Replay.PackClock
import BitRace.Replay.PackCenter
import BitRace.Replay.PackBasis

/-! The short vector fixes its own constant term. A common
offset is enough even for this larger coefficient. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset Polynomial
variable {n h L : ℕ} [NeZero h]

noncomputable def signed (w : Short.U h → ℤ) (j : ZMod h) : ℤ :=
  ∑ i : Short.U h, ((if (i:ZMod h) = j then w i else 0) - (if j = 0 then w i else 0))

theorem balance (w : Short.U h → ℤ) : ∑ j, signed w j = 0 := by
  unfold signed
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_sub_distrib]
  simp

theorem max_entry (w : Short.U h → ℤ) (small : ∀ i, (w i).natAbs ≤ L) (j : ZMod h) :
    (signed w j).natAbs ≤ h*L := by
  unfold signed
  refine (Int.natAbs_sum_le _ _).trans ?_
  have count : Fintype.card (Short.U h) ≤ h := by
    change Fintype.card (ZMod h)ˣ ≤ h
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_le h
  refine (sum_le_sum (g:=fun _ => L) ?_).trans ?_
  · intro i _
    have t := small i
    split_ifs <;> omega
  · rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ count

theorem encoded (w : Short.U h → ℤ) (n : ℕ) :
    pol (fun i => (signed w i:ZMod n)) = Short.vec h (fun i => (w i:ZMod n)) := by
  have pos : 0 < h := NeZero.pos _
  rw [← readback (Short.vec h (fun i => (w i:ZMod n))) (by
    refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_C_mul_X_pow_le _ _).trans ?_) (by simp)
    have e : Short.slot i < h := ZMod.val_lt _
    omega)]
  congr 1
  funext i
  rw [Short.vec,finsetSum_coeff,signed,Int.cast_sum]
  apply sum_congr rfl
  intro u _
  simp only [coeff_sub,coeff_C_mul_X_pow,coeff_C,Short.slot,Int.cast_sub,Int.cast_ite,
    Int.cast_zero]
  simp only [show i.val = (u:ZMod h).val ↔ (u:ZMod h)=i from
        (ZMod.val_injective _).eq_iff.trans eq_comm,ZMod.val_eq_zero]

def bias (U : ℕ) (s : ZMod h → ℤ) (i : ZMod h) : ℕ := (s i + U).toNat

theorem unbiased (w : Short.U h → ℤ) (small : ∀ i, (w i).natAbs ≤ L)
    (n : ℕ) :
    let x := bias (h*L) (signed w)
    Flat (h*L) x ∧ pol (centred n (h*L) x) = Short.vec h (fun i => (w i:ZMod n)) := by
  let x := bias (h*L) (signed w)
  have exact' (i) : (x i:ℤ) = signed w i + ↑(h*L:ℕ) := by
    have v := max_entry w small i
    unfold x bias
    rw [Int.toNat_of_nonneg (by omega)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    change x i ≤ _
    have a := exact' i
    have b := max_entry w small i
    omega
  · change ∑ i, x i=h*(h*L)
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simp only [exact',sum_add_distrib,balance,zero_add,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_mul]
  · rw [← encoded w n]
    congr 1
    funext i
    have a := congrArg (Int.cast : ℤ → ZMod n) (exact' i)
    rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast] at a
    change (x i:ZMod n)-(↑(h*L:ℕ):ZMod n)=_
    exact sub_eq_iff_eq_add.mpr a

end BitRace.PowerClass.Shift.Packed


/-! Coefficient width to physical slots. Arithmetic availability
of valid packed data does not provide a low-cost constructor. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset Polynomial
variable {n h U B b L : ℕ}

def width (h b : ℕ) := 2*b+3*h.size+3

theorem space (h b : ℕ) :
    h*(2*(h*2^b))^2+1 < 2^width h b := by
  have cmp : h*(2*(h*2^b))^2 < 2^(2*b+3*h.size+2) := by
    have p := Nat.pow_lt_pow_left (Nat.lt_size_self h) (by decide : 3 ≠ 0)
    have t := Nat.mul_lt_mul_of_pos_left p (show 0 < 4*(2^b)^2 by positivity)
    rw [pow_add,pow_add,mul_comm 2 b,pow_mul,mul_comm 3 h.size,pow_mul]
    nlinarith only [t]
  unfold width
  rw [show 2*b+3*h.size+3=2*b+3*h.size+2+1 by omega,pow_succ 2 (2*b+3*h.size+2)]
  have two : 2 ≤ 2^(2*b+3*h.size+2) :=
    (show 2^1 ≤ 2^(2*b+3*h.size+2) from Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem assemble [NeZero h] [Nontrivial (ZMod n)] {A : Finset ℕ} {x : ZMod h → ℕ}
    (v : Valid n h A (pol (centred n U x))) (unit : ∀ a ∈ A, a.Coprime h)
    (mass : Flat U x) (big : h*(2*U)^2+1 < B) : Checked n h U B A x := by
  refine ⟨v.high,v.cop,mass,big,?_,v.fixed,?_⟩
  · obtain ⟨i,yes⟩ := v.unit
    have low : i < h := by
      by_contra! fail
      exact yes.ne_zero (coeff_eq_zero_of_natDegree_lt ((short_pol _).trans_le fail))
    refine ⟨(i:ZMod h),?_⟩
    have eq := of_slot (centred n U x) (i:ZMod h)
    rw [ZMod.val_natCast_of_lt low] at eq
    exact eq ▸ yes
  · intro a ha
    exact ⟨unit a ha,(block x mass big (unit a ha)).mp (v.block a ha)⟩

theorem packed [Fact h.Prime] [Nontrivial (ZMod n)] (cp : n.Coprime h)
    (v : Short.Slim cp b L) :
    ∃ A x, Blocks n h A ∧ Checked n h (h*2^b) (2^width h b) A x ∧ A.card ≤ L := by
  obtain ⟨D,w,cap,sz,ban,ok⟩ := v
  let u (i : Short.U h) := w (Short.proj cp i)
  have small (i) : (u i).natAbs ≤ 2^b := (Nat.size_le.mp (sz _)).le
  obtain ⟨mass,read⟩ := unbiased u small n
  rw [show Short.vec h (Short.codes n w ∘ Short.proj cp) =
    Short.vec h (fun i => (u i:ZMod n)) from rfl,← read] at ok
  refine ⟨_,_,ban,assemble ok ?_ mass (space h b),card_image_le.trans cap⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ZMod.val_coe_unit_coprime i

theorem full_power [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    {r : ℕ} (pos : 0 < r) (idx : Lower.index n h=2^r) :
    let b := (n.size+1)/2
    ∃ A x, Blocks n h A ∧ Checked n h (h*2^b) (2^width h b) A x ∧ A.card ≤ 1 := by
  let : Fact n.Prime := ⟨hp⟩
  exact packed cp (Short.half hp cp pos idx)

theorem broad [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    (large : 3 ≤ n.size) :
    let b := (2*n.size+2)/3
    ∃ A x, Blocks n h A ∧ Checked n h (h*2^b) (2^width h b) A x ∧
      A.card ≤ (Lower.index n h).primeFactors.card := by
  let : Fact n.Prime := ⟨hp⟩
  exact packed cp (Short.general hp cp large)

end BitRace.PowerClass.Shift.Packed
