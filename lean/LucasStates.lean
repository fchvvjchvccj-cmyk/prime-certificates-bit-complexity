import LucasThin

/-! 比较两个程序的完整内部地址类型。固定相同外部后继。
    此处计入未必可达的地址，不把类型大小解释为最小自动机下界。 -/

namespace BitRace.EF.Criterion.LucasStates

open Sweep LucasSweep LucasPair LucasBridge LucasCache LucasThin MulDigit

variable {K w : ℕ} {A : Type}

abbrev Short (A : Type) (h : ℕ) := {l : List A // l.length ≤ h}

private theorem empty [Fintype (Short A 0)] : Fintype.card (Short A 0) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a b
  apply Subtype.ext
  rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero a.property),
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b.property)]

theorem more [Fintype A] (h : ℕ) [Fintype (Short A h)] [Fintype (Short A (h+1))] :
    Fintype.card (Short A (h+1)) ≤ Fintype.card A * Fintype.card (Short A h) + 1 := by
  let f : Short A (h+1) → Option (A × Short A h)
    | ⟨[],_⟩ => none
    | ⟨a::l,hl⟩ => some (a,⟨l,by simpa using hl⟩)
  have hf : Function.Injective f := by
    rintro ⟨_|⟨a,l⟩,ha⟩ ⟨_|⟨b,r⟩,hb⟩ he <;> simp_all [f]
  simpa only [Fintype.card_option,Fintype.card_prod] using Fintype.card_le_of_injective f hf

theorem buf (w : ℕ) : Fintype.card (Buffer w) + 1 ≤ 2^(w+1) := by
  induction w with
  | zero =>
    have h : Fintype.card (Buffer 0) ≤ 1 := empty (A := Bool)
    omega
  | succ w ih =>
    have h : Fintype.card (Buffer (w+1)) ≤ 2*Fintype.card (Buffer w)+1 := by
      simpa only [Fintype.card_bool] using more (A := Bool) w
    rw [pow_succ _ (w+1)]
    omega

private theorem col (w : ℕ) : Fintype.card (Column w) = 2^w := by
  have h : Fintype.card (Column w) = Fintype.card (Fin w → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool w)
  simp [h]

theorem two (K : ℕ) : Fintype.card (Slot K 2) ≤ 3*(2^bits K)^2 := by
  have h₀ : Fintype.card (Slot K 0) ≤ 1 := empty (A := Col K)
  have h₁ : Fintype.card (Slot K 1) ≤ 2^bits K * Fintype.card (Slot K 0)+1 := by
    rw [← col]
    exact more (A := Col K) 0
  have h₂ : Fintype.card (Slot K 2) ≤ 2^bits K * Fintype.card (Slot K 1)+1 := by
    rw [← col]
    exact more (A := Col K) 1
  have hp : 1 ≤ 2^bits K := Nat.one_le_pow _ _ (by decide)
  have h := h₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₀) _)
  nlinarith only [h₂,Nat.mul_le_mul_left (2^bits K) h,hp]

private theorem io (K : ℕ) : Fintype.card (IOState K) ≤ 24*(2^bits K)^2 := by
  have h := buf (span K 2)
  rw [show span K 2+1 = bits K*2+3 by unfold span; omega,pow_add,pow_mul] at h
  simp only [IOState,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

private def pcEquiv (A : Type) (w : ℕ) : PC A w ≃ A × PC Unit w where
  toFun
    | .enter d a => (a,.enter d ())
    | .check d a => (a,.check d ())
    | .rd d a c => (a,.rd d () c)
    | .wr d a c => (a,.wr d () c)
    | .done a => (a,.done ())
  invFun
    | (a,.enter d _) => .enter d a
    | (a,.check d _) => .check d a
    | (a,.rd d _ c) => .rd d a c
    | (a,.wr d _ c) => .wr d a c
    | (a,.done _) => .done a
  left_inv a := by cases a <;> rfl
  right_inv a := by obtain ⟨a,p⟩ := a; cases p <;> rfl

theorem pc [Fintype A] (w : ℕ) :
    Fintype.card (PC A w) = Fintype.card A * Fintype.card (PC Unit w) := by
  rw [Fintype.card_congr (pcEquiv A w),Fintype.card_prod]

theorem core_size (K : ℕ) : 2^bits K ≤ Fintype.card (Core K) := by
  let f : Triple K → Core K := fun ⟨x,y,z,h⟩ => ⟨false,x,y,0,h,z⟩
  have hf : Function.Injective f := by
    rintro ⟨x,y,z,h⟩ ⟨a,b,c,d⟩ he
    simp [f] at he
    simp [he]
  obtain ⟨d⟩ := LucasSweep.codec_exists K
  rw [← col,← Fintype.card_congr d]
  exact Fintype.card_le_of_injective _ hf

theorem state_size (K : ℕ) :
    (2^bits K)^2 * Fintype.card (Core K) ≤ Fintype.card (LucasPair.State K) := by
  let f : (Core K × Col K) × Core K → LucasPair.State K :=
    fun ⟨⟨p,c⟩,q⟩ => .lag p c (some q)
  have hf : Function.Injective f := by
    rintro ⟨⟨p,c⟩,q⟩ ⟨⟨a,b⟩,r⟩ he
    simp [f] at he
    simp [he]
  have h := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_prod,Fintype.card_prod,col] at h
  rw [sq]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (core_size K))).trans h

theorem thin_size (K : ℕ) : Fintype.card (Thin K) = 2^(2*K+1) := by
  simp only [Thin,Digit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ,two_mul,pow_add,mul_assoc]

/-- 给两套地址使用相同的列读写指令和后继，内部地址上界中显式计入所有阶段。 -/
private theorem estimate {I U C A Z F D : ℕ}
    (hc : 1 ≤ C) (ha : C ≤ A) (hz : C^2*A ≤ Z) (hf : 1 ≤ F)
    (hi : I ≤ 24*C^2) (hu : U ≤ 3*C^2) :
    I + (U*(A+1)+(D*Z+U*A)*F) ≤ (D+33)*Z*F := by
  have h₁ : U*A ≤ 3*Z := by
    nlinarith only [Nat.mul_le_mul_right A hu,Nat.mul_le_mul_left 3 hz]
  have h₂ : U ≤ U*A := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : C^2 ≤ C^2*A := Nat.le_mul_of_pos_right _ (by omega)
  have ht : I + U*(A+1) ≤ 30*Z := by rw [mul_add,mul_one]; omega
  have h₄ : 30*Z ≤ 30*Z*F := Nat.le_mul_of_pos_right _ hf
  nlinarith only [ht,h₄,Nat.mul_le_mul_right F h₁]

abbrev prior (K : ℕ) :=
  (Buffer (span K 1) ⊕ (Bool × Buffer (span K 1))) ⊕
    (Slot K 1 × (Option (Core K) ⊕ (Mode × Node K)))

set_option maxHeartbeats 1000000 in
/-- 新程序内部地址数至多是旧一列程序的 2^(-(K-1)) 倍。
    比较完整类型，外部后继不计入倍数。 -/
theorem ratio (K : ℕ) (hk : 3 ≤ K) :
    2^(K-1)*Fintype.card (Inner K) ≤ Fintype.card (prior K) := by
  let F := Fintype.card Mode * Fintype.card (Look K) * Fintype.card (PC Unit (bits K))
  let Z := Fintype.card (LucasPair.State K)
  have hf : 1 ≤ F := by
    have h₁ : 0 < Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
    have h₂ : 0 < Fintype.card (Look K) := Fintype.card_pos_iff.mpr ⟨(none,none)⟩
    have h₃ : 0 < Fintype.card (PC Unit (bits K)) := Fintype.card_pos_iff.mpr ⟨.done ()⟩
    change 0 < F
    unfold F
    positivity
  have left : Fintype.card (Inner K) ≤ (Fintype.card (Thin K)+33)*Z*F := by
    have h := estimate (Nat.one_le_pow _ _ (by decide : 0 < 2)) (core_size K) (state_size K)
      hf (io K) (two K) (D := Fintype.card (Thin K))
    simp only [Z,F,LucasThin.Inner,IOState,Stored,Look,Thin,pc (A := Stored K),Fintype.card_sum,Fintype.card_prod,
      Fintype.card_option] at h ⊢
    ring_nf at h ⊢
    exact h
  have right : 2^bits K*Z*F ≤ Fintype.card (prior K) := by
    have h : 2^bits K ≤ Fintype.card (Slot K 1) := by
      simpa using LucasCache.bank_size (bits K) 1
    simp only [prior,Node,Fintype.card_sum,Fintype.card_prod,pc (A := LucasPair.State K × Look K)]
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    simp only [F,Z,Look,Fintype.card_prod]
    exact le_of_eq (by ring)
  have factor : 2^(K-1)*(Fintype.card (Thin K)+33) ≤ 2^bits K := by
    rw [thin_size]
    have h : 33 ≤ 2^(2*K+1) := by
      exact le_trans (by decide : 33 ≤ 2^7) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show bits K = K-1 + (2*K+1+1) by unfold bits; omega,pow_add 2 (K-1),pow_succ 2 (2*K+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans (Nat.mul_le_mul_left _ left)
  rw [← mul_assoc _ _ F,← mul_assoc _ _ Z]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ factor)).trans right

end BitRace.EF.Criterion.LucasStates
