import RaceFoldWidth

/-! 任意单射编码均可。允许固定非零缩放，也允许把十二次单位根一并判为失败。 -/
namespace BitRace.PlusTrace.Fold
open Solo Finset

variable {p w D g h : ℕ} {c : Job} [Fact p.Prime]

structure Code (w g : ℕ) (m : ℕ → ℕ) : Prop where
  inj : Function.Injective m
  fits : ∀ i, i < 2^w → m i ∈ Icc 1 (2^(w+g))

theorem mapped {d : ℕ} (hb : 36≤p.size) (hd : 0<d) (hs : d.size≤D)
    (hf : Fits p.size D w g h) (u : ZMod p) (hu : u≠0)
    {m : ℕ → ℕ} (enc : Code w g m)
    (S : Finset ℕ) (sub : S ⊆ range (2^w))
    (bad : ∀ i ∈ S, ((m i:ZMod p)*u)^d=1) : scale p*S.card ≤ 2^w := by
  rw [←card_image_of_injective S enc.inj]
  apply rate hb hd hs hf u hu
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact enc.fits i (mem_range.mp (sub hi))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact bad i hi

theorem either (hb : 36≤p.size) (hc : Valid p c)
    (hf : Fits p.size (c.E.size+4) w g h) (u : ZMod p) (hu : u≠0)
    {m : ℕ → ℕ} (enc : Code w g m) (S : Finset ℕ) (sub : S ⊆ range (2^w))
    (bad : ∀ i ∈ S, ((m i:ZMod p)*u)^c.E=1 ∨ ((m i:ZMod p)*u)^12=1) :
    scale p*S.card ≤ 2^w := by
  have he : (c.E*12).size ≤ c.E.size+4 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self c.E
    omega
  apply mapped hb (Nat.mul_pos hc.period (by decide)) he hf u hu enc S sub
  intro i hi
  rcases bad i hi with h₁ | h₂
  · rw [pow_mul,h₁,one_pow]
  · rw [mul_comm c.E 12,pow_mul,h₂,one_pow]

/-- 最低 g 位固定，最高允许取到区间右端点。 -/
theorem residue (w g r : ℕ) (hl : 0<r) (hr : r≤2^g) :
    Code w g (fun i => i*2^g+r) where
  inj := by
    intro i j he
    exact Nat.mul_right_cancel (by positivity : 0<(2:ℕ)^g) (Nat.add_right_cancel he)
  fits := by
    intro i hi
    rw [mem_Icc,pow_add]
    have := Nat.mul_le_mul_right (2^g) (show i+1≤2^w from hi)
    rw [add_mul,one_mul] at this
    omega

omit [Fact p.Prime] in
/-- 即使原实现先读 f 位再丢弃，失败数仍按保留下来的高位计价。 -/
theorem discard {S : Finset ℕ} (f : ℕ) (hs : scale p*S.card ≤ 2^w)
    (T : Finset ℕ) (ht : ∀ i ∈ T, i/2^f ∈ S) : scale p*T.card ≤ 2^(w+f) := by
  have he : T.card ≤ (S ×ˢ range (2^f)).card := by
    apply card_le_card_of_injOn (fun i => (i/2^f,i%2^f))
    · intro i hi
      exact mem_product.mpr ⟨ht i hi,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
    · intro i _ j _ hij
      obtain ⟨ha,hb⟩ := Prod.mk.inj hij
      exact (Nat.div_add_mod i (2^f)).symm.trans (by rw [ha,hb,Nat.div_add_mod])
  rw [card_product,card_range] at he
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ he).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hs)

end BitRace.PlusTrace.Fold
