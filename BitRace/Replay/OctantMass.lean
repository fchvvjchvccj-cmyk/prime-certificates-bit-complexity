import BitRace.Replay.OctantCodec

/-! 固定前筛之前的选中字精确计数。 -/
namespace BitRace.Octant

open EF.Criterion EF.Criterion.MulDigit LargeOrder Replay Finset StackSaving

variable {K n d : ℕ} {f : Target K} {t : Tree}

theorem prepend_value (z : Bits) (m : ℕ) :
    prepend z m = 2^z.length*m + prepend z 0 := by
  induction z with
  | nil => simp [prepend]
  | cons a z ih =>
    rw [prepend,prepend,Nat.bit_val,Nat.bit_val,ih,List.length_cons,pow_succ]
    ring

theorem suffix (i : Digit 3) (w : Bits) :
    digit 3 (OrderSample.base (tape 3 i ++ w)) = i := by
  have all : ∀ j : Digit 3, prepend (tape 3 j) 0 = j.val := by decide +kernel
  apply Fin.ext
  rw [OrderSample.base,prepend_append,prepend_value,LargeOrder.length,all]
  change (2^3*prepend w 1+i.val)%2^3 = i.val
  have hi := i.isLt
  omega

theorem exposes (z : Bits) (hz : 3 ≤ z.length) :
    z = tape 3 (digit 3 (OrderSample.base z)) ++ z.drop 3 := by
  let map (i : Digit 3) : List.Vector Bool 3 := ⟨tape 3 i,LargeOrder.length _⟩
  have onto : Function.Bijective map := by
    apply (Fintype.bijective_iff_injective_and_card map).mpr
    refine ⟨fun _ _ eq => tape_inj 3 (congrArg Subtype.val eq),?_⟩
    rw [Fintype.card_congr (Equiv.vectorEquivFin Bool 3), Fintype.card_fun]
    simp
  obtain ⟨i,hi⟩ := onto.2 ⟨z.take 3,by simp [hz]⟩
  have he : tape 3 i ++ z.drop 3 = z := by
    rw [show tape 3 i = z.take 3 from congrArg Subtype.val hi,List.take_append_drop]
  have found := suffix i (z.drop 3)
  rw [he] at found
  rw [found,he]

def chosen (f : Target K) (n : ℕ) (t : Tree) := t.leaves.filter fun z => pick f n z = true

theorem count (f : Target K) (n : ℕ) (hd : 3 ≤ d)
    (leaf : ∀ z : Bits, z ∈ t.leaves ↔ z.length = d) :
    (chosen f n t).card = 2^(d-3) := by
  let append (w : List.Vector Bool (d-3)) := tape 3 (f (digit K n)) ++ w.val
  have inj : Function.Injective append := fun _ _ eq => Subtype.ext (List.append_cancel_left eq)
  have same : chosen f n t = univ.image append := by
    ext z
    constructor
    · intro mem
      obtain ⟨hz,p⟩ := mem_filter.mp mem
      have len := (leaf z).mp hz
      have eq := exposes z (by omega)
      rw [pick,decide_eq_true_eq] at p
      rw [p] at eq
      exact mem_image.mpr ⟨⟨z.drop 3,by simp [len]⟩,mem_univ _,eq.symm⟩
    · intro mem
      obtain ⟨w,_,rfl⟩ := mem_image.mp mem
      refine mem_filter.mpr ⟨(leaf _).mpr ?_,?_⟩
      · rw [show append w = _ ++ w.val from rfl,List.length_append,LargeOrder.length,w.property]
        omega
      · exact decide_eq_true (suffix _ _)
  rw [same,card_image_of_injective _ inj,card_univ,
    Fintype.card_congr (Equiv.vectorEquivFin Bool (d-3)),Fintype.card_fun]
  simp

theorem equal_weight {A : Finset Bits} (len : ∀ z ∈ A, z.length = d) :
    A.sum weight = A.card / (2:ℚ)^d := by
  calc
    _ = ∑ _z ∈ A, (1:ℚ)/2^d := sum_congr rfl fun z hz => by rw [weight,len z hz]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

theorem eighth (f : Target K) (n : ℕ) (hd : 3 ≤ d)
    (leaf : ∀ z : Bits, z ∈ t.leaves ↔ z.length = d) :
    8*(chosen f n t).sum weight = 1 := by
  have len (z) (hz : z ∈ chosen f n t) := (leaf z).mp (mem_filter.mp hz).1
  rw [equal_weight len,count f n hd leaf,← mul_div_assoc,div_eq_iff (by positivity),one_mul]
  exact_mod_cast (show 8*2^(d-3) = 2^d by
    rw [show (8:ℕ) = 2^3 from rfl,← pow_add,Nat.add_sub_of_le hd])

end BitRace.Octant
