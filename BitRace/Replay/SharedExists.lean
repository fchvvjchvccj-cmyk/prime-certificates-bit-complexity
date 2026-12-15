import BitRace.Replay.SharedCheck

/-! Every sufficiently large prime and every eligible local divisor
admit a shared diagram. No efficient orbit search is assumed. -/
namespace BitRace.ShortSeeds.Shared
open BitRace.Relations Finset

variable {n F : ℕ}

theorem uniform (hp : n.Prime) (hb : 131072 ≤ n.size) :
    ∃ g : ZMod n, orderOf g = n-1 ∧ g ≠ 0 ∧
      ∀ t ∈ seeds n, ∃ i : ℕ, 0 < i ∧ i < n ∧ g^i = t := by
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,all⟩ := IsCyclic.exists_monoid_generator (α := (ZMod n)ˣ)
  have eq := orderOf_eq_card_of_forall_mem_powers all
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at eq
  refine ⟨g,by rw [orderOf_units,eq],g.ne_zero,?_⟩
  intro t ht
  obtain ⟨pr,le⟩ := EF.Criterion.Smooth.mem_pool.mp ht
  have lt := le.trans_lt (Fourth.small hb)
  let u := ZMod.unitOfCoprime t (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pr.pos lt)).symm
  obtain ⟨m,hm⟩ := all u
  change g^m = u at hm
  apply Table.index hp.one_lt (ZMod.pow_card_sub_one_eq_one g.ne_zero)
  exact ⟨m,by rw [← Units.val_pow_eq_pow_val,hm];exact ZMod.coe_unitOfCoprime _ _⟩

theorem available (hp : n.Prime) (hb : 131072 ≤ n.size)
    (fac : F ∣ n-1) (size : n ≤ F^4) : ∃ l, ∃ x : Labels n F l, check n F l x = true := by
  classical
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,ord,nz,get⟩ := uniform hp hb
  have eq : g^(n-1) = 1 := by rw [← ord,pow_orderOf_eq_one]
  choose! l data using get
  have short : Short n l := fun t h => ⟨(data _ h).1,(data _ h).2.1⟩
  let x : Labels n F l := fun i => (g^i.val).val
  have result (t) (h : t ∈ pool n.size (goals n F l)) : read x t = (g^t).val := by
    simp only [read,x,ptr,vertex_val h]
  have three : n.Coprime (read x 3) := by
    rw [result _ (small_mem _ _ (by decide) (by decide)),hp.coprime_iff_not_dvd,
      ← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact pow_ne_zero _ nz
  have test : n.Coprime (∏ p ∈ F.primeFactors, (read x ((n-1)/p)-1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p ht
    have pr := Nat.prime_of_mem_primeFactors ht
    have dv := (Nat.mem_primeFactors.mp ht).2.1.trans fac
    have pos : 0 < n-1 := by have := hp.one_lt;omega
    have high := Nat.div_pos (Nat.le_of_dvd pos dv) pr.pos
    have low := Nat.div_lt_self pos pr.one_lt
    have gp : 0 < (g ^ ((n-1)/p)).val :=
      Nat.pos_of_ne_zero fun h => pow_ne_zero _ nz ((ZMod.val_eq_zero _).mp h)
    rw [result _ (projected n l ht),hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub gp,Nat.cast_one,ZMod.natCast_zmod_val,sub_eq_zero,← orderOf_dvd_iff_pow_eq_one,ord]
    exact Nat.not_dvd_of_pos_of_lt high low
  refine ⟨l,x,?_⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,filter_eq_self]
  refine ⟨⟨⟨hp.two_le,size,fac,?_,Nat.coprime_mul_iff_right.mpr ⟨three,test⟩⟩,?_⟩,?_⟩
  · rw [result _ (terminal _ _ _),eq,ZMod.val_one]
  · intro j
    have h := (indices (bound (F := F) short) j).2.2
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    simp only [x,graph,ZMod.natCast_zmod_val,← pow_add,h]
  · intro t ht
    obtain ⟨pos,lt,val⟩ := data t ht
    have small := (EF.Criterion.Smooth.mem_pool.mp ht).2.trans_lt (Fourth.small hb)
    exact ⟨pos,lt,by rw [result _ (prime_slot F l ht),val,ZMod.val_natCast_of_lt small]⟩

theorem equivalence (hb : 131072 ≤ n.size) (fac : F ∣ n-1) (size : n ≤ F^4) :
    n.Prime ↔ ∃ l, ∃ x : Labels n F l, check n F l x = true :=
  ⟨fun hp => available hp hb fac size,fun ⟨_,_,h⟩ => checked hb h⟩

end BitRace.ShortSeeds.Shared
