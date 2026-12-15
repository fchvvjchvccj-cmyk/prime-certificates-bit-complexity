import BitRace.EF.Criterion.SingleOrbit
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Cyclic

/-! 复用原有循环卷积。只计算一次 n-1 次幂，既检查系数和，又完成最后一次乘法。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Polynomial Finset

variable {n r i : ℕ}

def inspect (n r i : ℕ) : Bool :=
  let x := lin n r (n-i) 1
  let y := vecPow n x (n-1)
  decide ((∑ t : Fin r, y.get t) % n = 1) &&
    decide (Vector.ofFn (conv n y.get x) = Vector.ofFn (lin n r (n-i) n))

theorem predecessor (hn : 2 ≤ n) (hr : 0 < r) (hi : i < n) :
    red n r (poly n (power n (lin n r (n-i) 1) (n-1))) =
    red n r ((X + C (i : ZMod n))^(n-1)) := by
  have hn' : 0 < n := by omega
  rw [red_power hn' hr,red_lin hn' hr,pow_one,Nat.cast_sub hi.le,
    CharP.cast_eq_zero,zero_sub,map_neg,sub_neg_eq_add,map_pow]

theorem predecessor_sum (hn : 2 ≤ n) (hr : 0 < r) (hi : i < n) :
    ((∑ t : Fin r, power n (lin n r (n-i) 1) (n-1) t : ℕ) : ZMod n) =
    (1 + (i : ZMod n))^(n-1) := by
  have hd := AdjoinRoot.mk_eq_mk.mp (predecessor hn hr hi)
  have he := map_dvd (evalRingHom 1) hd
  simp only [coe_evalRingHom,eval_sub,eval_pow,eval_X,one_pow,eval_one,sub_self,zero_dvd_iff,
    sub_eq_zero,eval_add,eval_C] at he
  simpa only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,Nat.cast_sum]
    using he

theorem row (hn : 2 ≤ n) (hr : 0 < r) (hi : i < n) :
    inspect n r i = true ↔ (1 + (i : ZMod n))^(n-1) = 1 ∧ Plus n r i := by
  have hn' : 0 < n := by omega
  rw [inspect,vecPow_eq]
  have aux (f : Row r) : (Vector.ofFn f).get = f := save_eq f
  simp only [aux,Bool.and_eq_true,decide_eq_true_eq,vec_eq]
  rw [← predecessor_sum hn hr hi,Plus,← AdjoinRoot.mk_eq_mk]
  apply and_congr
  · exact ⟨fun he => by rw [← ZMod.natCast_mod,he,Nat.cast_one],fun he => by
      have h := congrArg ZMod.val he
      rwa [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < n)] at h⟩
  · let x := lin n r (n-i) 1
    let y := power n x (n-1)
    have left : red n r (poly n (conv n y x)) = red n r ((X + C (i : ZMod n))^n) := by
      unfold y x
      rw [red_conv n hr,predecessor hn hr hi,red_lin hn' hr,pow_one,Nat.cast_sub hi.le,
        CharP.cast_eq_zero (ZMod n) n,zero_sub,map_neg,sub_neg_eq_add,← map_mul,← pow_succ,
        Nat.sub_add_cancel (by omega)]
    have right : red n r (poly n (lin n r (n-i) n)) = red n r (X^n+C (i : ZMod n)) := by
      rw [red_lin hn' hr,Nat.cast_sub hi.le,CharP.cast_eq_zero,zero_sub,map_neg,sub_neg_eq_add]
    change conv n y x = _ ↔ red n r _ = red n r _
    rw [← left,← right]
    refine ⟨fun eq => by rw [eq],unique_row hn hr _ _ ?_ (lin_lt hn' _ _)⟩
    intro t
    rw [conv,save_eq]
    exact Nat.mod_lt _ hn'

def allRows (n r : ℕ) := (List.range (n.size*r.sqrt-1)).all (fun j => inspect n r (j+1))

theorem reach (hn : 2 ≤ n) (hr : 1 < r) (hrn : r < n)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) :
    1 ≤ n.size*r.sqrt ∧ n.size*r.sqrt < n := by
  have hs : 0 < n.size := Nat.lt_size.mpr (by simp; omega)
  have hs' : 0 < r.sqrt := Nat.le_sqrt.mpr (by omega)
  exact ⟨Nat.mul_pos hs hs',(degree_room (long_size (by omega) h cop)).trans hrn⟩

theorem rows_iff (hn : 2 ≤ n) (hr : 1 < r) (hrn : r < n)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) :
    allRows n r = true ↔
      ∀ i, 1 ≤ i → i < n.size*r.sqrt → (1+(i : ZMod n))^(n-1) = 1 ∧ Plus n r i := by
  have hh := (reach hn hr hrn h cop).2
  rw [allRows,List.all_eq_true]
  constructor
  · intro H i hi hs
    have ht := H (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hi] at ht
    exact (row hn (by omega) (by omega)).mp ht
  · intro H j hj
    have := List.mem_range.mp hj
    exact (row hn (by omega) (by omega)).mpr (H (j+1) (by omega) (by omega))

theorem no_trial (hn : 2 ≤ n) (hr : 1 < r) (hrn : r < n)
    (h : Long n r (n.size^2)) (cop : r.Coprime n)
    (ok : allRows n r = true) : n.size*r.sqrt < n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp' := hp.two_le
  let : Fact n.minFac.Prime := ⟨hp⟩
  by_contra! lt
  have hi := ((rows_iff hn hr hrn h cop).mp ok (n.minFac-1) (by omega) (by omega)).1
  have hd := congrArg (ZMod.castHom (Nat.minFac_dvd n) (ZMod n.minFac)) hi
  rw [map_pow,map_add,map_one,map_natCast,Nat.cast_sub (by omega),Nat.cast_one,
    CharP.cast_eq_zero,zero_sub,add_neg_cancel,zero_pow (by omega)] at hd
  exact zero_ne_one hd

theorem criterion (hn : 2 ≤ n) (hr : 1 < r) (hrn : r < n)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) :
    NotPower n ∧ allRows n r = true ↔ n.Prime := by
  rw [rows_iff hn hr hrn h cop]
  constructor
  · rintro ⟨np,ok⟩
    have big := no_trial hn hr hrn h cop ((rows_iff hn hr hrn h cop).mpr ok)
    exact sufficient hn np hr big.le cop h (fun a h₁ h₂ => (ok a h₁ h₂).2)
  · intro hp
    let : Fact n.Prime := ⟨hp⟩
    have bound := (reach hn hr hrn h cop).2
    refine ⟨prime_notPower hp, fun a _ ha => ⟨ZMod.pow_card_sub_one_eq_one ?_, plus_of_prime hp _ _⟩⟩
    rw [← Nat.cast_one,← Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

end BitRace.EF.Criterion.Single
