import BitRace.SeedRace

/-! If the larger prime factor is exceptionally large, two-seed
products do not wrap. A degree bound at that factor is then decisive. -/
namespace BitRace.ShortSeeds.Fiber
open Finset

variable {T n p q : ℕ}

def products (T : ℕ) := ((Icc 1 T) ×ˢ (Icc 1 T)).image (fun a => a.1*a.2)

theorem range_prod {m : ℕ} (h : m ∈ products T) : 0 < m ∧ m ≤ T^2 := by
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp h
  obtain ⟨u,v⟩ := mem_product.mp mem
  exact ⟨Nat.mul_pos (mem_Icc.mp u).1 (mem_Icc.mp v).1,
    (Nat.mul_le_mul (mem_Icc.mp u).2 (mem_Icc.mp v).2).trans_eq (sq _).symm⟩

theorem table_size (T : ℕ) :
    T^2 ≤ ShortOrder.maxDiv (T^2+1) * (products T).card := by
  classical
  let S := (Icc 1 T) ×ˢ (Icc 1 T)
  have size : S.card = T^2 := by simp [S,sq]
  let f (a : ℕ × ℕ) := a.1*a.2
  refine (le_of_eq size.symm).trans ?_
  apply card_le_mul_card_image_of_maps_to (f := f)
    (fun a h => mem_image.mpr ⟨a,h,rfl⟩)
  intro m hm
  obtain ⟨mp,ml⟩ := range_prod hm
  have bound : m.divisors.card ≤ ShortOrder.maxDiv (T^2+1) :=
    Finset.le_sup (f := fun i => i.divisors.card) (mem_range.mpr (by omega))
  refine le_trans ?_ bound
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨⟨a.2,(mem_filter.mp ha).2.symm⟩,mp.ne'⟩
  · intro a ha b hb eq
    obtain ⟨mem,h⟩ := mem_filter.mp ha
    have other := (mem_filter.mp hb).2
    have pos : 0 < a.1 := (mem_Icc.mp (mem_product.mp mem).1).1
    have same : a.1*a.2 = b.1*b.2 := h.trans other.symm
    rw [← eq] at same
    exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left pos same)

theorem many (hT : 0 < T) : T^14 ≤ 2^153*(products T).card^8 := by
  obtain ⟨m,h,eq⟩ := exists_mem_eq_sup (range (T^2+1))
    (nonempty_range_iff.mpr (by omega)) (fun i => i.divisors.card)
  have up : ShortOrder.maxDiv (T^2+1)^8 ≤ 2^153*T^2 := by
    rw [ShortOrder.maxDiv,eq]
    exact (ShortOrder.tau_eighth _).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp h)))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < T^2)
  calc
    _ = (T^2)^8 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (table_size T) 8
    _ = ShortOrder.maxDiv (T^2+1)^8*(products T).card^8 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ up
    _ = _ := by ring

theorem product_roots (pr : q.Prime) (gt : 1 < p) (size : T^2 < q)
    (flat : ∀ m ∈ products T, (m:ZMod q)^(p-1) = 1) :
    (products T).card ≤ p-1 := by
  let : Fact q.Prime := ⟨pr⟩
  let f (m : ↥(products T)) := (m.val:ZMod q)
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      ((range_prod a.property).2.trans_lt size) ((range_prod b.property).2.trans_lt size))
  by_contra! lt
  have eq : (Polynomial.X^(p-1) : Polynomial (ZMod q)) = 1 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro z
      simpa [f] using flat z.val z.property
    · simp [lt]
  have deg := congrArg Polynomial.natDegree eq
  simp at deg
  omega

theorem unequal (eq : n = p*q) (gt : 1 < p) (pr : q.Prime)
    (size : T^2 < q) (hT : 0 < T) (ok : Rich n T) : T^14 ≤ 2^153*(p-1)^8 := by
  refine (many hT).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (product_roots pr gt size ?_) _))
  let : Fact q.Prime := ⟨pr⟩
  intro m hm
  have sm := range_prod hm
  have nz : (m:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt sm.1 (sm.2.trans_lt size)
  have main : (m:ZMod q)^(n-1) = 1 := by
    obtain ⟨g,law,seed⟩ := ok
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp mem
    let φ := ZMod.castHom (show q ∣ n from ⟨p,eq.trans (mul_comm _ _)⟩) (ZMod q)
    have one (i) (h : i ∈ Icc 1 T) : (i:ZMod q)^(n-1) = 1 := by
      have h₀ := power law (seed i (mem_Icc.mp h).1 (mem_Icc.mp h).2)
      simpa only [map_pow,map_natCast,map_one] using congrArg φ h₀
    simp only [Nat.cast_mul,mul_pow,one a ha,one b hb,mul_one]
  have rep : n-1 = (q-1)*p+(p-1) := by
    rw [eq,Nat.sub_mul,one_mul,mul_comm q p]
    have := Nat.le_mul_of_pos_right p pr.pos
    omega
  rwa [rep,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow,one_mul] at main

end BitRace.ShortSeeds.Fiber
