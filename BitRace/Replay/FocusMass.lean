import BitRace.Replay.FocusWord

/-! 每个已改写的字恰有 2^r 个等长原像，分母仍含所有原始随机位。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open StackSaving LargeOrder Finset

variable {K r b n : ℕ}


variable {A D : Finset Bits} {w : ℕ} {f : Pattern K r}

def expand (r : ℕ) (v : List.Vector Bool r × Bits) : Bits :=
  v.1.val ++ v.2.drop r

def copies (r : ℕ) (A : Finset Bits) := (univ ×ˢ A).image (expand r)

theorem reapply (f : Pattern K r) (n : ℕ) (v : List.Vector Bool r × Bits) :
    replace f n (expand r v) = replace f n v.2 := by
  have h : (expand r v).drop r = v.2.drop r := by
    unfold expand
    have len := v.1.property
    rw [List.drop_append_of_le_length (by omega)]
    simp [len]
  rw [replace,h]
  rfl

theorem exact_count (fixed : ∀ z ∈ A, replace f n z = z) :
    (copies r A).card = 2^r*A.card := by
  have inj : Set.InjOn (expand r) ↑((univ : Finset (List.Vector Bool r)) ×ˢ A) := by
    intro v hv u hu eq
    have same := congrArg (replace f n) eq
    rw [reapply,reapply,fixed _ (mem_product.mp hv).2,fixed _ (mem_product.mp hu).2] at same
    have len : v.1.val.length=u.1.val.length := v.1.property.trans u.1.property.symm
    exact Prod.ext (Subtype.ext (List.append_inj eq len).1) same
  rw [copies,card_image_of_injOn inj,card_product,card_univ,
    Fintype.card_congr (Equiv.vectorEquivFin Bool r),Fintype.card_fun]
  simp

theorem idem (f : Pattern K r) (n : ℕ) (z : Bits) :
    replace f n (replace f n z) = replace f n z :=
  reapply f n ((f (digit K n)),z)

theorem source (wide : r ≤ w) (len : ∀ z ∈ D, z.length = w) :
    D.card ≤ 2^r*(D.image (replace f n)).card := by
  have stable : ∀ z ∈ D.image (replace f n), replace f n z = z := by
    intro z h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact idem _ _ _
  rw [← exact_count stable]
  apply card_le_card
  intro z hz
  have hr := wide.trans_eq (len z hz).symm
  let u : List.Vector Bool r := ⟨z.take r,by simp [hr]⟩
  refine mem_image.mpr ⟨(u,replace f n z),
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩,?_⟩
  change z.take r ++ ((f (digit K n)).val ++ z.drop r).drop r = z
  have t := (f (digit K n)).property
  have drop : ((f (digit K n)).val ++ z.drop r).drop r = z.drop r := by
    rw [List.drop_append_of_le_length (by omega)]
    simp [t]
  rw [drop,List.take_append_drop]

theorem pull {k : ℕ} (wide : r ≤ w) (len : ∀ z ∈ D, z.length = w)
    (lost : k*2^r*(D.image (replace f n)).card < 2^w) :
    k*D.card < 2^w := by
  rw [mul_assoc] at lost
  exact lt_of_le_of_lt (Nat.mul_le_mul_left k (source wide len)) lost

end BitRace.Focus
