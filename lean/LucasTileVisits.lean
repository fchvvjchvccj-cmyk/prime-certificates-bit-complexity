import LucasTiles
import LucasVisits

/-! 同一批蒙哥马利幂输入在每个窗口边界上的分类。
分界较低时用输入的中间数位分类，较高时改用输出的中间数位。 -/
namespace BitRace.EF.Criterion.LucasTileVisits
open Sweep LucasSweep LucasCut Finset
open LucasLocal (Policy Reach)
open LucasTiles (encode)
variable {Q : Type} {K H m n L E T J : ℕ}
variable (d : Codec K) (e : Codec (K*H)) (p : Policy Q (LucasTiles.width K H))

def bands (B m i : ℕ) := if i ≤ m then B^(m-i) else B^(i-m)

private theorem restore {B x y i : ℕ} (lo : m ≤ i)
    (a : x/B^m % B^(i-m) = y/B^m % B^(i-m)) (b : x/B^i = y/B^i) :
    x/B^m = y/B^m := by
  have h := Nat.mod_add_div (x/B^m) (B^(i-m))
  rw [a,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le lo,b] at h
  have g := Nat.mod_add_div (y/B^m) (B^(i-m))
  rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le lo] at g
  exact h.symm.trans g

variable [NeZero H] [Fintype Q]

/-- 即使每次可提前折返且每次起始状态免费，也必须支付这笔窗口通信费用。
J 为免费驻留的窗口个数，允许各分界使用不同的传递次数阈值。 -/
theorem joint (hL : 0 < L) (he : 2 ≤ E) (hm : (2^(K*H))^m = 32*L)
    (hr : 4*n+4 = (2^(K*H))^(m*E))
    (ok : Powers (fun l r => Reach p J T (l.map (encode d e)) (r.map (encode d e))) e (m*E) n E)
    (t : ℕ → ℕ) :
    4*((bits K+1)*H)*(∑ i ∈ Ico J (m*E),
      (L-bands (2^(K*H)) m i*(Fintype.card Q+1)^(t i))*(t i+1)) ≤ L*T := by
  let B := 2^(K*H)
  let x := fun j : Fin L => 4*base j
  have hR : B^(m*E) = (32*L)^E := by rw [pow_mul,show B^m = _ from hm]
  obtain ⟨_,_,_,hn,hf⟩ := family hL he (hr.trans hR)
  have hmod : B^(m*E) ≡ 4 [MOD n] := by rw [← hr];simp [Nat.ModEq]
  choose z hz heq hw using fun j : Fin L =>
    ok (x j) (base j) (hf j).1 (by rw [show (2^(K*H))^(m*E) = _ from hR];exact (hf j).2.2)
  choose qs paid finish using hw
  have hv (j : Fin L) : z j ≡ 4*base j^E [MOD n] := (heq j).trans (hmod.mul_right _)
  have sep (j k : Fin L) (eq : z j/B^m = z k/B^m) : j=k := by
    rw [show B^m = _ from hm] at eq
    rcases lt_trichotomy j k with h|h|h
    · exact (separate he hn j k h (hz j) (hz k) (hv j) (hv k) eq).elim
    · exact h
    · exact (separate he hn k j h (hz k) (hz j) (hv k) (hv j) eq.symm).elim
  let src := fun j => (ready e (m*E) (x j) n).map (encode d e)
  have hx (j : Fin L) : x j < B^m := by rw [show B^m = _ from hm];exact (hf j).2.1
  rw [← LucasTiles.width_eq]
  apply LucasVisits.joint p src qs (bands B m) t (fun j => by simp [src,LucasCache.size]) paid
  intro i hi
  have hi' := (mem_Ico.mp hi).2.le
  have small (j : Fin L) : z j/B^i < B^(m*E-i) := by
    rw [Nat.div_lt_iff_lt_mul (by unfold B;positivity),← pow_add,Nat.sub_add_cancel hi']
    have := hz j
    unfold B
    omega
  have output (j k : Fin L)
      (g : (LucasLocal.run p J (qs j) (src j)).2.drop i =
        (LucasLocal.run p J (qs k) (src k)).2.drop i) : z j/B^i = z k/B^i := by
    unfold src at g
    rw [finish,finish,← List.map_drop,← List.map_drop,dropReady,dropReady] at g
    exact ready_inj e (small j) (small k) (List.map_injective_iff.mpr (LucasTiles.injective d e) g)
  rw [bands]
  split
  next lo =>
    have bound (j : Fin L) : x j/B^i < B^(m-i) := by
      rw [Nat.div_lt_iff_lt_mul (by unfold B;positivity),← pow_add,Nat.sub_add_cancel lo]
      exact hx j
    refine ⟨fun j => ⟨x j/B^i,bound j⟩,?_⟩
    intro j k h
    have h' : x j/B^i = x k/B^i := congrArg Fin.val h
    constructor
    · unfold src
      rw [← List.map_drop,← List.map_drop,dropReady,dropReady,h']
    · intro g
      have eq := congrArg (fun a => a/B^(m-i)) (output j k g)
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le lo] at eq
      exact sep j k eq
  next hi =>
    refine ⟨fun j => ⟨z j/B^m % B^(i-m),Nat.mod_lt _ (by unfold B;positivity)⟩,?_⟩
    intro j k h
    have zero (a : Fin L) : x a/B^i = 0 := Nat.div_eq_of_lt
      ((hx a).trans_le (Nat.pow_le_pow_right (by unfold B;positivity) (by omega)))
    constructor
    · unfold src
      rw [← List.map_drop,← List.map_drop,dropReady,dropReady,zero,zero]
    · exact fun g => sep j k (restore (by omega) (congrArg Fin.val h) (output j k g))

/-- 三列为一个窗口，十个窗口的平方。阈值按距离递减，
同一组 2^70 个输入给出九个有效分界的合计下界。 -/
theorem sample (d : Codec 5) (e : Codec (5*3)) (p : Policy Q (LucasTiles.width 5 3))
    (states : Fintype.card Q+1 ≤ 2^15)
    (ok : Powers (fun l r => Reach p 0 T (l.map (encode d e)) (r.map (encode d e)))
      e 10 (2^148-1) 2) : 5096 ≤ T := by
  let level (i : ℕ) := min i (10-i)-1
  have h := joint d e p (by decide : 0 < 2^70) (by decide : 2 ≤ 2)
    (by decide : (2^(5*3))^5 = 32*2^70) (by decide : 4*(2^148-1)+4 = (2^(5*3))^(5*2)) ok level
  let weight (q i : ℕ) := (2^70-bands (2^(5*3)) 5 i*q^(level i))*(level i+1)
  have hs : (∑ i ∈ Ico 0 10, weight (2^15) i) ≤ ∑ i ∈ Ico 0 10, weight (Fintype.card Q+1) i := by
    apply sum_le_sum
    intro i _
    unfold weight
    gcongr
  have value : 5095*2^70 < 4*((bits 5+1)*3)*(∑ i ∈ Ico 0 10, weight (2^15) i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ,weight,bands,level,bits]
  have hh := value.trans_le ((Nat.mul_le_mul_left _ hs).trans h)
  omega

end BitRace.EF.Criterion.LucasTileVisits
