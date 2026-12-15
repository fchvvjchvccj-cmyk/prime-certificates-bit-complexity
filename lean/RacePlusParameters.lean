import RacePlusCubic

/-! 有限域仅用于计数。用二次扩域中范数为一的生成元，构造
    (p+1)/4 个各不相同的成功参数，不要求控制器构造该扩域。 -/

namespace BitRace.PlusTrace

open Finset Polynomial

variable {p s u k : ℕ}

theorem descend (hp : p.Prime) [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]
    {v : L} (hv : v^p = v) : ∃ a : ZMod p, algebraMap (ZMod p) L a = v := by
  classical
  let f := algebraMap (ZMod p) L
  let P := (X^p-X : L[X])
  have hn : P ≠ 0 := X_pow_sub_X_ne_zero hp.one_lt
  have hr (t : L) (ht : t^p = t) : t ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [P,ht]
  have hs : univ.image f ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    apply hr
    rw [← map_pow,ZMod.pow_card]
  have he := eq_of_subset_of_card_le hs (by
    rw [card_image_of_injective _ f.injective,card_univ,ZMod.card]
    apply (Multiset.toFinset_card_le _).trans
    exact (card_roots' P).trans_eq (natDegree_X_pow_sub_X hp.one_lt))
  have hm := hr _ hv
  rw [← he] at hm
  obtain ⟨a,_,ha⟩ := mem_image.mp hm
  exact ⟨a,ha⟩

theorem many (hp : p.Prime) (hn : p+1=4*k) :
    ∃ f : Fin k → ZMod p, Function.Injective f ∧ ∀ i, (pair (f i) k).1 = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p 2
  have h₀ := hp.two_le
  have hk : 0 < k := by omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hcard : orderOf g = (p-1)*(p+1) := by
    rw [hg,Nat.card_units,GaloisField.card p 2 (by decide)]
    have h := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have h₂ : 1 ≤ p^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel h₂,congrArg (fun t : ℕ => t*p) h]
  let w := g^(p-1)
  let x : L := w.val
  have hx : orderOf x = 4*k := by
    rw [show x = (w : L) from rfl,orderOf_units]
    unfold w
    rw [orderOf_pow_of_dvd (by omega) (by rw [hcard];exact dvd_mul_right _ _),
      hcard,Nat.mul_div_cancel_left _ (by omega),hn]
  have hw := pow_orderOf_eq_one x
  rw [hx] at hw
  have hneg : x^(2*k) = -1 := by
    have he : (x^(2*k))^2 = 1 := by rw [← pow_mul,show 2*k*2=4*k by omega,hw]
    refine (sq_eq_one_iff.mp he).resolve_left ?_
    intro h
    have ht := Nat.le_of_dvd (by omega : 0 < 2*k) (orderOf_dvd_of_pow_eq_one h)
    omega
  let v (i : Fin k) := x^(2*i.val+1)
  have hunit (i : Fin k) : v i * (v i)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ w.ne_zero)
  have hf (i : Fin k) : (v i)^p = (v i)⁻¹ := by
    have he : v i ^ (p+1) = 1 := by
      unfold v
      rw [← pow_mul,mul_comm,pow_mul,hn,hw,one_pow]
    apply mul_left_cancel₀ (pow_ne_zero _ w.ne_zero : v i ≠ 0)
    rw [hunit,mul_comm,← pow_succ,he]
  have hdesc (i : Fin k) : ∃ a : ZMod p, algebraMap (ZMod p) L a = v i+(v i)⁻¹ := by
    apply descend hp
    rw [add_pow_char,inv_pow,hf,inv_inv,add_comm]
  choose f hf' using hdesc
  refine ⟨f,?_,?_⟩
  · intro i j he
    have hs := congrArg (algebraMap (ZMod p) L) he
    rw [hf',hf'] at hs
    have h : (v i-v j)*(v i-(v j)⁻¹) = 0 := by
      linear_combination v i*hs - hunit i + hunit j
    rcases mul_eq_zero.mp h with h|h
    · have hh (a b : Fin k) (hv : v a = v b) : b.val ≤ a.val := by
        by_contra! hab
        have hnz : v a ≠ 0 := pow_ne_zero _ w.ne_zero
        have ht : x^(2*b.val+1-(2*a.val+1)) = 1 := by
          apply mul_left_cancel₀ hnz
          rw [mul_one]
          unfold v at *
          rw [← pow_add,Nat.add_sub_of_le (by omega),hv]
        have := Nat.le_of_dvd (by omega : 0 < 2*b.val+1-(2*a.val+1))
          (orderOf_dvd_of_pow_eq_one ht)
        omega
      exact Fin.ext (le_antisymm (hh j i (sub_eq_zero.mp h).symm) (hh i j (sub_eq_zero.mp h)))
    · have ht := hunit j
      rw [← sub_eq_zero.mp h] at ht
      unfold v at ht
      rw [← pow_add] at ht
      have := Nat.le_of_dvd (by omega : 0 < 2*j.val+1+(2*i.val+1))
        (orderOf_dvd_of_pow_eq_one ht)
      omega
  · intro i
    let φ := algebraMap (ZMod p) L
    apply φ.injective
    rw [map_zero,(pair_map φ _ _).1]
    change (pair (algebraMap (ZMod p) L (f i)) k).1 = 0
    rw [hf',pair_eq (hunit i)]
    change v i ^ k + ((v i)⁻¹)^k = 0
    have hv : v i ^ (2*k) = -1 := by
      unfold v
      rw [← pow_mul,mul_comm,pow_mul,hneg]
      exact (show Odd (2*i.val+1) from ⟨_,rfl⟩).neg_one_pow
    have hnz : v i ≠ 0 := pow_ne_zero _ w.ne_zero
    apply mul_right_cancel₀ (pow_ne_zero k hnz)
    have ht : (v i)⁻¹ ^ k * v i ^ k = 1 := by rw [← mul_pow,mul_comm,hunit,one_pow]
    rw [add_mul,ht,← pow_add,← two_mul,hv,zero_mul,neg_add_cancel]

theorem parameters (hp : p.Prime) (hn : p+1=2^(s+2)*u) :
    ∃ f : Fin (2^s*u) → Fin p, Function.Injective f ∧ ∀ i, Gate p (f i).val s u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hi,hf⟩ := many (k := 2^s*u) hp (by rw [hn,pow_add];ring)
  refine ⟨fun i => ⟨(f i).val,ZMod.val_lt _⟩,?_,?_⟩
  · intro i j he
    apply hi
    have hh : (f i).val = (f j).val := congrArg Fin.val he
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun z : ℕ => (z : ZMod p)) hh
  · intro i
    change (pair ((f i).val : ZMod p) (2^s*u)).1 = 0
    rw [ZMod.natCast_zmod_val]
    exact hf i

end BitRace.PlusTrace
