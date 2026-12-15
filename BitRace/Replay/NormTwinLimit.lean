import BitRace.Replay.NormTwinMachine
import BitRace.Replay.NormShared

/-! 命中的精确时钟及无界合数族。识别成功不能直接接受。 -/
namespace BitRace.NormOrbit.Twin
open Phase

theorem tailPrice (r : ℕ) :
    price down r (List.replicate r false ++ last) = 3*r+10 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    change price down r (List.replicate r false ++ last) + 3 = _
    omega

theorem upPrice (i : Fin 18) (k r : ℕ) (g : GoodGap (i.val+r)) :
    price (up i) k (List.replicate r false ++ true::tail (k+r)) = 3*r+3*(k+r)+18 := by
  induction r generalizing i k with
  | zero =>
    have eq : i.val=12 ∨ i.val=0 := by simpa [GoodGap,Nat.mod_eq_of_lt i.isLt] using g
    rw [List.replicate_zero,List.nil_append,price,step,ite_eq_left eq]
    change price down k (List.replicate k false ++ last) + 2 + 2 + 2 + 2 = _
    rw [tailPrice];omega
  | succ r ih =>
    let j : Fin 18 := ⟨(i.val+1)%18,by omega⟩
    have t : GoodGap (j.val+r) := by
      simp only [j,GoodGap,Nat.mod_add_mod]
      rwa [show i.val+1+r=i.val+(r+1) by omega]
    rw [List.replicate_succ,List.cons_append,show k+(r+1)=k+1+r by omega]
    change price (up j) (k+1) (List.replicate r false ++ true::tail (k+1+r)) + 3 = _
    rw [ih _ _ t];omega

theorem hitPrice {n : ℕ} (ok : hit n=true) :
    price start 0 n.bits+10=3*n.size := by
  obtain ⟨r,h,g⟩ := (parses n.bits).mp ok
  rw [←Nat.size_eq_bits_len,h]
  have len : (word r).length=2*r+12 := by simp [word,tail,last];omega
  rw [len]
  change price (up 4) 0 (List.replicate r false ++ true::tail r) + 2 + 2 + 2 + 2 + 10 = _
  have e := upPrice 4 0 r g
  rw [zero_add] at e
  omega

theorem composites (b : ℕ) :
    ∃ n : ℕ, b<n.size ∧ hit n=true ∧ 11 ∣ n ∧ ¬n.Prime := by
  let j := 90*b+18
  have good : GoodGap j := by unfold j GoodGap;omega
  have lo : 4≤j := by unfold j;omega
  have small : 11<value j := by
    have : 16≤2^j := Nat.pow_le_pow_right (by decide : 0<2) lo
    unfold value;omega
  have d : 11 ∣ value j := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have e : (2:ZMod 11)^j=2^18 := by
      rw [show j=90*b+18 by rfl,pow_add,pow_mul,show (2:ZMod 11)^90=1 by decide,one_pow,one_mul]
    unfold value
    push_cast
    rw [e]
    decide
  refine ⟨value j,?_,(recognize _).mpr ⟨j,lo,good,rfl⟩,d,?_⟩
  · rw [exactBits good lo,Nat.size_pow]
    unfold j;omega
  · intro pr
    have := (Nat.dvd_prime pr).mp d
    omega

end BitRace.NormOrbit.Twin
