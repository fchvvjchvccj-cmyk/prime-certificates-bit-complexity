import BitRace.Replay.PowerRange

/-! A single exponent containing each local subgroup index also
works after the alignment checks. -/
namespace BitRace.PowerClass.Lower
open Finset
variable {n h e k x a : ℕ}

noncomputable def index (n h : ℕ) := h.totient / period n h

theorem index_eq (hi : 1 < h) (cop : n.Coprime h) :
    (Subgroup.zpowers (ZMod.unitOfCoprime n cop)).index = index n h := by
  let : NeZero h := ⟨by omega⟩
  let g := ZMod.unitOfCoprime n cop
  have eq := (Subgroup.zpowers g).index_mul_card
  rw [Nat.card_zpowers,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at eq
  rw [index,unit_period cop,← eq,Nat.mul_div_cancel _ (orderOf_pos g)]

theorem index_pos (hi : 1 < h) (cop : n.Coprime h) : 0 < index n h := by
  have ph : 0 < h := by omega
  have d := live ph cop
  exact Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr ph)
    ((returns ph cop).mpr (Nat.ModEq.pow_totient cop))) d

theorem basic (hi : 1 < h) (cop : n.Coprime h) (multiple : index n h ∣ e) :
    Covers n h e := by
  classical
  let : NeZero h := ⟨by omega⟩
  let g := ZMod.unitOfCoprime n cop
  refine ⟨hi,cop,?_⟩
  intro x _ prime
  let u := ZMod.unitOfCoprime x prime
  have h1 : u^index n h ∈ Subgroup.zpowers g := by
    rw [← index_eq hi cop]
    exact Subgroup.pow_index_mem _ _
  obtain ⟨v,ev⟩ := multiple
  have h2 : u^e ∈ Subgroup.zpowers g := by
    rw [ev,pow_mul]
    exact Subgroup.pow_mem _ h1 v
  have ord : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_,orderOf_pos g,pow_orderOf_eq_one g⟩
  obtain ⟨i,mem,eq⟩ := mem_image.mp (ord.mem_zpowers_iff_mem_range_orderOf.mp h2)
  have same := congrArg (fun w : (ZMod h)ˣ => (w:ZMod h)) eq.symm
  simp only [u,g,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at same
  exact ⟨i,(mem_range.mp mem).trans_eq (unit_period cop).symm,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp same⟩

theorem extend (ok : Covers n h e) (dv : e ∣ k) : Covers n h k := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro x odd cop
  obtain ⟨a,rfl⟩ := dv
  rw [mul_comm,pow_mul]
  exact ok.2.2 (x^a) odd.pow (cop.pow_left _)

theorem overlap (a : Covers n h e) (b : Covers n k e)
    (compatible : ∀ x : ℕ, Odd x → x.Coprime (Nat.lcm h k) →
      ∀ i j, x^e ≡ n^i [MOD h] → x^e ≡ n^j [MOD k] →
        i ≡ j [MOD Nat.gcd (period n h) (period n k)]) :
    Covers n (Nat.lcm h k) e := by
  have hi := a.1
  have kj := b.1
  have ph : 0 < h := by omega
  have pk : 0 < k := by omega
  refine ⟨hi.trans_le (Nat.le_of_dvd (Nat.lcm_pos ph pk) (Nat.dvd_lcm_left _ _)),
    (a.2.1.mul_right b.2.1).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
  intro x odd cop
  obtain ⟨i,_,l⟩ := a.2.2 x odd (cop.of_dvd_right (Nat.dvd_lcm_left _ _))
  obtain ⟨j,_,r⟩ := b.2.2 x odd (cop.of_dvd_right (Nat.dvd_lcm_right _ _))
  exact assemble ph pk a.2.1 b.2.1 l r (compatible x odd cop _ _ l r)

end BitRace.PowerClass.Lower
