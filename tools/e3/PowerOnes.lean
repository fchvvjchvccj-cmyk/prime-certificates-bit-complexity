import tools.e3.PowerReach

/-! 把奇合数指数的费马同余提升成全一数的强测试，并传递小因子排除界。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def ones (b : ℕ) := 2^b-1

theorem formula (b : ℕ) : ones b = rep 1 b := by
  have h := one (by decide : 0 < 1) b
  simp at h
  unfold ones
  omega

theorem size_ones (b : ℕ) : (ones b).size=b := by
  cases b with
  | zero => rfl
  | succ b =>
    have pos : 0 < (2:ℕ)^b := by positivity
    unfold ones
    rw [pow_succ]
    apply le_antisymm
    · apply Nat.size_le.mpr
      rw [pow_succ];omega
    · exact Nat.lt_size.mpr (by omega)

theorem odd_ones (pos : 0 < b) : Odd (ones b) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  unfold ones
  rw [pow_succ']
  have : 0 < (2:ℕ)^b := by positivity
  exact ⟨2^b-1,by omega⟩

theorem not_prime (lo : 1 < b) (bad : ¬ b.Prime) : ¬ (ones b).Prime := by
  rw [formula]
  exact fun h => bad (necessary (by decide) lo h).1

theorem period_ones (b : ℕ) : 2^b ≡ 1 [MOD ones b] :=
  ((Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^b)).mpr dvd_rfl).symm

theorem raised (lo : 1 < b) (h : 2^(b-1) ≡ 1 [MOD b]) :
    Odd (2^(b-1)-1) ∧ ones b - 1 = (2^(b-1)-1)*2 ∧
      2^(2^(b-1)-1) ≡ 1 [MOD ones b] := by
  have pos : 0 < b-1 := by omega
  have hb : 1 ≤ 2^(b-1) := Nat.one_le_pow _ _ (by decide)
  have dv := (Nat.modEq_iff_dvd' hb).mp h.symm
  refine ⟨odd_ones pos,?_,?_⟩
  · unfold ones
    have e : 2^b=2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
    omega
  · obtain ⟨i,e⟩ := dv
    rw [e,pow_mul]
    simpa using (period_ones b).pow i

theorem transfer (lo : 0 < b) (clean : ∀ x, 0 < x → x ≤ r → x.Coprime b)
    (pos : 0 < n) (small : n ≤ r) : n.Coprime (ones b) := by
  apply Nat.coprime_of_dvd
  intro p hp dv pn
  have lim := Nat.le_of_dvd pos dv
  have cp := Nat.Coprime.of_dvd_right pn (Nat.coprime_two_left.mpr (odd_ones lo))
  have ord (j : ℕ) : orderOf (2 : ZMod p) ∣ j ↔ 2^j ≡ 1 [MOD p] := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one]
  have a := (ord (p-1)).mpr (Nat.ModEq.pow_card_sub_one_eq_one hp cp)
  have c := (ord b).mpr ((period_ones b).of_dvd pn)
  have h := clean (p-1) (by have := hp.one_lt;omega) (by omega)
  have o := Nat.dvd_gcd a c
  rw [h.gcd_eq_one] at o
  have e := (ord 1).mp o
  rw [pow_one] at e
  exact hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp e.symm)

theorem all_bits (b : ℕ) : (ones b).bits = List.replicate b true := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have e : ones (b+1)=2*ones b+1 := by
      unfold ones
      rw [pow_succ']
      have : 0 < (2:ℕ)^b := by positivity
      omega
    rw [e,Nat.bit1_bits,ih,List.replicate_succ]

theorem escapes (lo : Rad < b) (odd : Odd b) : ¬ Power.rejects (ones b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [formula,← rep_eq 0 t,raw_test,test,List.length_replicate,ite_eq_right (by omega),exact_iff]
  have nt : t ≠ 1 := by unfold Rad at lo;omega
  have even : t%Rad%2=0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ Rad)]
    obtain ⟨i,e⟩ := odd
    omega
  have ok : allow .first 0 t := by
    simp only [allow,ite_eq_right nt,orbit,Bool.and_eq_true]
    rw [ite_eq_left (show (tag t).2=true from decide_eq_true (by omega))]
    exact ⟨decide_eq_true even,decide_eq_true ⟨0,rfl⟩⟩
  have mem : 0 ∈ List.replicate t (0:ℕ) := List.mem_replicate.mpr ⟨by unfold Rad at lo;omega,rfl⟩
  rw [goal,List.length_replicate]
  rintro (⟨a,pos,h,_⟩|⟨a,h,bad⟩)
  · have := h 0 mem;omega
  · rw [← h 0 mem] at bad
    exact bad ok

end BitRace.Replay.Composite.ShapeTest.Power
