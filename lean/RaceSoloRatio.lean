import RaceSoloTail

/-! 失败集落在一个乘法子群内。小区间中，两个数的模比值与公因数唯一确定点对。 -/
namespace BitRace.PlusTrace.Solo
open Finset Polynomial
variable {p X K A : ℕ} {c : Job} [Fact p.Prime]

def code (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) :=
  ((v.1 : ZMod p) / v.2,v.1.gcd v.2)

theorem inj (hx : X^2<p) :
    Set.InjOn (code p) (↑(Icc 1 X ×ˢ Icc 1 X)) := by
  rintro ⟨a,b⟩ hu ⟨d,e⟩ hv he
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := (show (1≤a ∧ a≤X) ∧ 1≤b ∧ b≤X by
    simpa only [mem_coe,mem_product,mem_Icc] using hu)
  obtain ⟨⟨hd,hd'⟩,hf,hf'⟩ := (show (1≤d ∧ d≤X) ∧ 1≤e ∧ e≤X by
    simpa only [mem_coe,mem_product,mem_Icc] using hv)
  have hl : X<p := by nlinarith
  have hn : (b:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hb (hb'.trans_lt hl)
  have hm : (e:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hf (hf'.trans_lt hl)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hs := (div_eq_div_iff hn hm).mp h₁
  have h : ((a*e:ℕ):ZMod p)=((b*d:ℕ):ZMod p) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm (b:ZMod p)];exact hs
  have heq := congrArg ZMod.val h
  rw [sq] at hx
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mul_le_mul ha' hf').trans_lt hx),
    Nat.mod_eq_of_lt ((Nat.mul_le_mul hb' hd').trans_lt hx)] at heq
  obtain ⟨rfl,rfl⟩ := recover ha hd heq h₂
  rfl

theorem pairs (h : Valid p c) (hx : X^2<p) (hk : 0<K) :
    (bad p c X).card^2 ≤ c.E*K+X^2/K := by
  let B := bad p c X
  let S := (B ×ˢ B) \ thick X K
  have hl : X<p := by nlinarith
  have sub : B ⊆ Icc 1 X := filter_subset _ _
  have hm : Set.MapsTo (code p) (↑S)
      (↑(nthRootsFinset c.E (1:ZMod p) ×ˢ Icc 1 K)) := by
    rintro ⟨a,b⟩ hv
    obtain ⟨hab,hh⟩ := mem_sdiff.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := ((bad_spec h hl).mp ha).2
    have hb' := ((bad_spec h hl).mp hb).2
    refine mem_product.mpr ⟨(mem_nthRootsFinset h.period _).mpr ?_,
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (sub ha)).1,?_⟩⟩
    · simp only [code,div_pow,ha',hb',div_one]
    · exact le_of_not_gt fun ht => hh (thick_mem (sub ha) (sub hb) ht)
  have hi : Set.InjOn (code p) (↑S) := by
    apply (inj hx).mono
    intro v hv
    exact product_subset_product sub sub (mem_sdiff.mp hv).1
  have hh := card_le_card_of_injOn _ hm hi
  rw [card_product,exactRoots h,Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hu : B ×ˢ B ⊆ S ∪ thick X K := by
    intro v hv
    by_cases hv' : v ∈ thick X K
    · exact mem_union_right _ hv'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hv'⟩)
  rw [sq,← card_product]
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add hh (thick_bound X hk)))

theorem dense (h : Valid p c) (hx : X^2<p) (ha : 0<A)
    (hl : (2*A^2)^2*c.E ≤ X^2) : A*(bad p c X).card ≤ X := by
  let K := 2*A^2
  have hk : 0<K := by unfold K;positivity
  have hp := Nat.mul_le_mul_left K (pairs h hx hk)
  rw [mul_add] at hp
  have hh := Nat.mul_div_le (X^2) K
  have he : K*(c.E*K) ≤ X^2 := by rw [mul_left_comm,←sq,mul_comm];exact hl
  have hn : K*(bad p c X).card^2 ≤ 2*X^2 := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow]
  unfold K at hn
  rw [mul_assoc] at hn
  exact Nat.le_of_mul_le_mul_left hn (by decide)

end BitRace.PlusTrace.Solo
