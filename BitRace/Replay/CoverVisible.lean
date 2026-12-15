import BitRace.Replay.DuoLocal
import RaceCoverTest

/-! 已知部分与余因子可有公因子。只在总乘积非零的某个素幂分量上读阶。
    主幂使该分量中每个差值在模素数下降后仍能正确分辨是否为零。 -/

namespace BitRace.PlusTrace.Cover.Free
open Duo.Free

variable {R S P : Type} [CommRing R] [DecidableEq R] [CommRing S] [Field P]
  {k q n m r a : ℕ} {x : R} {l : List ℕ}


theorem local_order (f : R →+* S) (g : S →+* P) (unit : LocalMap g)
    (hm : (m:P) ≠ 0) (root : x^m=1)
    (h : ∀ q ∈ l, Nat.Prime q) (hk : 0<k) (lo : k ∣ orderOf (g (f x)))
    (hi : orderOf (g (f x)) ∣ k*l.prod) (live : f (walk x k l).2 ≠ 0) :
    (walk x k l).1=orderOf (g (f x)) := by
  induction l generalizing k with
  | nil =>
    rw [List.prod_nil,mul_one] at hi
    exact Nat.dvd_antisymm lo hi
  | cons q l ih =>
    have hp := h q (by simp)
    have ht : ∀ d ∈ l, Nat.Prime d := fun d hd => h d (by simp [hd])
    rw [List.prod_cons] at hi
    simp only [walk,EuclidStrip.binary_eq] at live ⊢
    split
    next z =>
      rw [ite_eq_left z] at live
      have val := congrArg g (congrArg f (sub_eq_zero.mp z))
      rw [map_pow,map_one,map_pow,map_one] at val
      exact ih ht hk lo (orderOf_dvd_iff_pow_eq_one.mpr val) live
    next z =>
      rw [ite_eq_right z,map_mul,map_sub,map_pow,map_one] at live
      have hn : ¬orderOf (g (f x)) ∣ k*l.prod := by
        intro gap
        have fixed : f x^(k*l.prod)=1 := by
          apply power_one unit _ hm
          · rw [← pow_mul,mul_comm,pow_mul,← map_pow,root,map_one,one_pow]
          · rw [map_pow,orderOf_dvd_iff_pow_eq_one.mp gap]
        exact live (by rw [fixed,sub_self,zero_mul])
      exact ih ht (Nat.mul_pos hk hp.pos) (promote hp hk lo hi hn) (by rwa [mul_assoc])
        (fun e => live (by rw [e,mul_zero]))

theorem visible (hn : 1<n) (h : Part n r l) {x : ZMod n}
    (root : x^l.prod=1) (live : (walk x 1 l).2 ≠ 0) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ (walk x 1 l).1 ∣ p-1 := by
  obtain ⟨p,j,hp,hj,dv,yes⟩ := component (by omega : 0<n) live
  have down : p ∣ p^j := dvd_pow_self _ hj.ne'
  have pn := down.trans dv
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom dv (ZMod (p^j))
  let g := ZMod.castHom down (ZMod p)
  have atm : ((n-1:ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_sub hn.le,(ZMod.natCast_eq_zero_iff _ _).mpr pn,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hm : (l.prod : ZMod p) ≠ 0 := by
    rw [h.split,Nat.cast_mul] at atm
    exact fun e => atm (by rw [e,mul_zero])
  have root' : g (f x)^l.prod=1 := by rw [← map_pow,← map_pow,root,map_one,map_one]
  have pos : g (f x) ≠ 0 := by
    have hl : l.prod ≠ 0 := fun e => hm (by rw [e,Nat.cast_zero])
    intro eq
    rw [eq,zero_pow hl] at root'
    exact zero_ne_one root'
  have eq := local_order f g (local_cast hp g (CharP.cast_eq_zero _ p)) hm root h.prime
    (by decide : 0<1) (one_dvd _) (by rw [one_mul]; exact orderOf_dvd_iff_pow_eq_one.mpr root') yes
  exact ⟨p,hp,pn,eq.symm ▸ ZMod.orderOf_dvd_card_sub_one pos⟩

end BitRace.PlusTrace.Cover.Free
