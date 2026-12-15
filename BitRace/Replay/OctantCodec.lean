import BitRace.CutRace

/-! 沿用原列宽。列标记后紧接三位，表示随机字低位相对模数最低块所选目标的编码。 -/
namespace BitRace.Octant

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open LargeOrder
variable {K n N : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}

abbrev Target (K : ℕ) := Digit K → Digit 3

def pick (f : Target K) (n : ℕ) (z : Bits) : Bool :=
  decide (digit 3 (OrderSample.base z) = f (digit K n))

def low (x : Digit K) : Digit 3 := digit 3 (x.val/8)

def rest (hk : 6 ≤ K) (x : Digit K) : Digit (K-3) :=
  ⟨8*(x.val/64)+x.val%8,by
    have lim := x.isLt
    conv at lim => rhs;rw [show K = 6+(K-6) by omega,pow_add]
    rw [show K-3 = 3+(K-6) by omega,pow_add]
    omega⟩

theorem join {x y : Digit K} (hk : 6 ≤ K) (a : low x = low y) (b : rest hk x = rest hk y) :
    x = y := by
  have h₁ := congrArg Fin.val a
  have h₂ := congrArg Fin.val b
  simp only [low,digit,rest] at h₁ h₂
  apply Fin.ext
  omega

def code (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K) (f : Target K)
    (p : Column (MulDigit.width K) × Digit K) : Column (wide K) :=
  ⟨tape 3 ((Equiv.swap (f (e.symm p.1).2.2.1) 0) (low p.2)) ++
    (tape (K-3) (rest hk p.2) ++ p.1.val),by
      simp only [List.length_append,LargeOrder.length,p.1.property,wide,MulDigit.width]
      omega⟩

theorem inj (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K) (f : Target K) :
    Function.Injective (code e hk f) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ eq
  have h := congrArg Subtype.val eq
  simp only [code] at h
  obtain ⟨a,b⟩ := List.append_inj h (by rw [LargeOrder.length,LargeOrder.length])
  obtain ⟨r,t⟩ := List.append_inj b (by rw [LargeOrder.length,LargeOrder.length])
  have cd : c = d := Subtype.ext t
  subst d
  exact Prod.ext rfl (join hk ((Equiv.swap _ _).injective (tape_inj 3 a)) (tape_inj _ r))

noncomputable def codec (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K) (f : Target K) :
    Mont.Ext K :=
  Equiv.ofBijective (code e hk f) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj e hk f,Fintype.card_congr (ext_exists K).some⟩)

theorem marked_low (hk : 6 ≤ K) (z : Bits) :
    low (digit K (Marked.base z)) = digit 3 (OrderSample.base z) := by
  apply Fin.ext
  have h : 64 ∣ 2^K := pow_dvd_pow 2 hk
  have eq := Nat.mod_mod_of_dvd (Marked.base z) h
  simp only [low,digit,Marked.base] at eq ⊢
  omega

def view (f : Target K) (n : ℕ) (z : Bits) : Bits :=
  tape 3 ((Equiv.swap (f (digit K n)) 0) (digit 3 (OrderSample.base z)))

theorem view_length (f : Target K) (n : ℕ) (z : Bits) : (view f n z).length = 3 :=
  LargeOrder.length _

theorem visible (f : Target K) (n : ℕ) (z : Bits) :
    view f n z = [false,false,false] ↔ pick f n z = true := by
  have zero : tape 3 0 = [false,false,false] := by decide +kernel
  rw [view,← zero,pick,decide_eq_true_eq]
  constructor
  · intro eq
    apply (Equiv.swap (f (digit K n)) 0).injective
    rw [Equiv.swap_apply_left]
    exact tape_inj _ eq
  · intro eq
    rw [eq,Equiv.swap_apply_left]

theorem first (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K)
    (f : Target K) (hn : 0 < N) (n : ℕ) (z : Bits) :
    ∃ a : Bits, stack (Frame.ready e (codec e hk f) N n (Marked.base z)) [] =
      true :: (view f n z ++ a) := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [Frame.ready,sheet_cons,stack,layout,List.cons_append,List.append_assoc]
    change ∃ a : Bits, true :: ((code e hk f
      (e (lane K 0 0 n (Marked.base z) 0),digit K (Marked.base z))).val ++ _) =
        true :: (view f n z ++ a)
    simp only [code,Equiv.symm_apply_apply,lane,marked_low hk,view,List.append_assoc]
    exact ⟨_,rfl⟩

end BitRace.Octant
