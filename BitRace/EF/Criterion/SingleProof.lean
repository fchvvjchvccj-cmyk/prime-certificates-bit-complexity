import BitRace.EF.Criterion.SingleScale
import BitRace.EF.Criterion.SingleRows

/-! 单模数的降阶版。保留完全幂排除，正平移行内部同时检查所有小素因子。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Polynomial Finset Hexagon

variable {F : Type} [Field F] {n r u p m w : ℕ}

/-- 阶检查使用任意下限，不再固定为输入位数的平方。 -/
theorem length_bounds (e : u*p = n) (hr : 0 < r)
    (h : Long n r w) (cop : r.Coprime n) :
    w < (points u p r).card ∧ (points u p r).card ≤ r := by
  have lo := long_size hr h cop
  let f (i : Fin (w+1)) := n^i.val % r
  have sub : univ.image f ⊆ points u p r := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(i.castLE lo,i.castLE lo),mem_univ _,?_⟩
    change u^i.val * p^i.val % r = n^i.val % r
    rw [← mul_pow,e]
  have lower := card_le_card sub
  rw [card_image_of_injective _ (distinct h cop),card_univ,Fintype.card_fin] at lower
  refine ⟨lower,?_⟩
  apply le_trans _ (card_range r).le
  apply card_le_card
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hr)

theorem contradiction_of_shifts [Fact p.Prime] [CharP F p]
    (hb : 8 ≤ n.size) (hu : 2 ≤ u) (hp : 2 ≤ p) (e : u*p = n) (hr : 0 < r)
    (hs : shifts n.size r < p) (h : Long n r (limit n.size)) (cop : r.Coprime n)
    (hc : ∀ i, 1 ≤ i → i ≤ shifts n.size r → Plus n r i)
    (inj : Function.Injective (exponent u p (k := r)))
    {z : F} (hz : IsPrimitiveRoot z r) : False := by
  let t := (points u p r).card
  let m := shifts n.size t
  obtain ⟨hl,ht⟩ := length_bounds e hr h cop
  have hm : m < t := (room hb hl).2
  have le : m ≤ shifts n.size r := shifts_mono _ ht
  have good (i : ℕ) (hi : i ≤ m) : Positive F r i u := by
    by_cases h₀ : i = 0
    · intro x _
      simp [h₀]
    exact plus_cofactor e (hc i (by omega) (hi.trans le))
  have unique := many_root hr (le.trans_lt hs) hm good hz
  have fit : scale n.size t ≤ r := (Nat.le_add_right _ _).trans ((hm.le).trans ht)
  obtain ⟨x,y,ne,eq,hx,hy⟩ := meet hu hp e cop rfl rfl fit
  have big : 2^(2*scale n.size t) < Fintype.card (Choice m) := plentiful hb hl
  have ev (v : Choice m) (a : Grid r) :
      (X ^ exponent u p a : Polynomial F).eval (atRoot z v) =
      (many F v).eval (z ^ exponent u p a) := by
    rw [eval_pow,eval_X]
    exact (many_eval hz.pow_eq_one v fun i hi =>
      ((good i hi).pow _).mul (plus_prime.pow _)).symm
  have pol : (X ^ exponent u p x : Polynomial F) = X ^ exponent u p y := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ unique _ (by
      rw [natDegree_X_pow,natDegree_X_pow]
      exact max_lt (hx.trans big) (hy.trans big))
    intro v
    rw [ev v x,ev v y,(primitive_eq hr hz).mpr eq]
  exact inj.ne ne (by simpa only [natDegree_X_pow] using congrArg natDegree pol)

def scan (n r m : ℕ) := (List.range m).all (fun j => inspect n r (j+1))

theorem scan_iff (hn : 2 ≤ n) (hr : 0 < r) (hm : m < n) :
    scan n r m = true ↔
      ∀ i, 1 ≤ i → i ≤ m → (1+(i : ZMod n))^(n-1) = 1 ∧ Plus n r i := by
  rw [scan,List.all_eq_true]
  constructor
  · intro h i hi hs
    have ht := h (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hi] at ht
    exact (row hn hr (by omega)).mp ht
  · intro h j hj
    have := List.mem_range.mp hj
    exact (row hn hr (by omega)).mpr (h (j+1) (by omega) (by omega))

theorem large_factor (hn : 2 ≤ n)
    (ok : ∀ i, 1 ≤ i → i ≤ m → (1+(i : ZMod n))^(n-1) = 1) :
    m+1 < n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp' := hp.two_le
  let : Fact n.minFac.Prime := ⟨hp⟩
  by_contra! lt
  have hi := ok (n.minFac-1) (by omega) (by omega)
  have hd := congrArg (ZMod.castHom (Nat.minFac_dvd n) (ZMod n.minFac)) hi
  rw [map_pow,map_add,map_one,map_natCast,Nat.cast_sub (by omega),Nat.cast_one,
    CharP.cast_eq_zero,zero_sub,add_neg_cancel,zero_pow (by omega)] at hd
  exact zero_ne_one hd

theorem via_second (hn : 2 ≤ n) (hb : 8 ≤ n.size) (hr : 0 < r) (hrn : r < n)
    (h : Long n r (limit n.size)) (cop : r.Coprime n)
    (second : ¬ n.Prime → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ n.minFac)
    (win : scan n r (shifts n.size r) = true) : n.Prime := by
  have hr' : limit n.size < r := long_size hr h cop
  have small := (room hb hr').2
  have ok := (scan_iff hn hr (small.trans hrn)).mp win
  have big := large_factor hn (fun i hi hs => (ok i hi hs).1)
  by_contra composite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  obtain ⟨q,hq,hdq,hne⟩ := second composite
  let u := n / p
  have hu : q ∣ u := (Nat.dvd_div_iff_mul_dvd hd).mpr
    ((Nat.coprime_primes hp hq |>.mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hdq)
  have e : u*p = n := Nat.div_mul_cancel hd
  have up : 0 < u := Nat.pos_of_mul_pos_right (e.symm ▸ (show 0 < n by omega))
  have h₂ := hq.two_le.trans (Nat.le_of_dvd up hu)
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  have hnz : ¬ p ∣ r := hp.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left hd)
  have : NeZero (r : E) := ⟨fun eq => hnz ((CharP.cast_eq_zero_iff E p r).mp eq)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  exact contradiction_of_shifts hb h₂ hp.two_le e hr (Nat.lt_of_succ_lt big)
    h cop (fun i hi hs => (ok i hi hs).2) (grid_inj h₂ hp hq hu hne r) hz

theorem reduced_iff (hn : 2 ≤ n) (hb : 8 ≤ n.size) (hr : 0 < r) (hrn : r < n)
    (h : Long n r (limit n.size)) (cop : r.Coprime n) :
    NotPower n ∧ scan n r (shifts n.size r) = true ↔ n.Prime := by
  have hr' : limit n.size < r := long_size hr h cop
  have small := (room hb hr').2
  constructor
  · rintro ⟨np,ok⟩
    exact via_second hn hb hr hrn h cop (fun composite => other_prime hn composite
      (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) np) ok
  · intro hp
    rw [scan_iff hn hr (small.trans hrn)]
    let : Fact n.Prime := ⟨hp⟩
    refine ⟨prime_notPower hp, fun a _ ha => ⟨ZMod.pow_card_sub_one_eq_one ?_,plus_of_prime hp _ _⟩⟩
    rw [← Nat.cast_one,← Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

end BitRace.EF.Criterion.Single
