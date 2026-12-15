import RaceStripReplay
import LucasSweep

/-! 固定块宽的三轨排程。即使免费处理最高位及所有乘二，
    仍有任意大素数使标准二进制链的平方部分单独越过冻结预算。 -/
namespace BitRace.PlusTrace.EuclidStrip.Bill
open BitRace.EF.Criterion.LucasSweep

theorem limit {b K N S : ℕ} (hk : 0<K) (hfit : b ≤ K*N) (hs : b ≤ S+4)
    (hb : K+288 ≤ 18*b) : CM.V b < total K N S ∧ CM.U b < total K N S := by
  have hl : 2*K+432 ≤ 36*S := by omega
  have hc : K<18*b := by omega
  have hp : 0<b := by omega
  have he := Nat.mul_le_mul_right (b^2) hl
  have hh := Nat.mul_lt_mul_of_pos_right hc (show 0<24*b by positivity)
  have hx := Nat.mul_le_mul_left (36*S) (Nat.pow_le_pow_left hfit 2)
  have ht : K*(2*b^2+24*b) < K*(3*total K N S) := by
    rw [total,bill_eq]
    have hh₁ : 0 ≤ S*K*(8*N^2+4*N+1) := Nat.zero_le _
    nlinarith only [he,hh,hx,hh₁]
  have hu := Nat.lt_of_mul_lt_mul_left ht
  have : CM.U b < total K N S := by have := CM.U_upper b;omega
  exact ⟨(CM.V_le_U _).trans_lt this,this⟩

theorem digits {n : ℕ} (hb : 5 ≤ n.size) : n.size ≤ (((n-1)/6).size-1)+4 := by
  have ht : 2^(n.size-4+3) ≤ n := Nat.lt_size.mp (by omega)
  rw [pow_add] at ht
  have hx : 0 < (2:ℕ)^(n.size-4) := by positivity
  have he : n.size-4 < ((n-1)/6).size := Nat.lt_size.mpr (by omega)
  omega

theorem reaches {n : ℕ} (h : n%216=19) (hb : 18 ≤ n.size) :
    Lift.depth n.size (n-1)=2 ∧ Batch.Gate.direct n=none ∧
    EuclidStrip.decideAll n=EuclidStrip.applyRoot n 0 ((n+1)/4) 2 := by
  have h₁ : 2 ≤ Lift.depth n.size (n-1) :=
    Nat.le_findGreatest (P := fun i => 3^i ∣ n-1) (by omega) (by norm_num;omega)
  have hj : Lift.depth n.size (n-1)=2 := by
    by_contra he
    have ht : 27 ∣ n-1 :=
      (pow_dvd_pow (3:ℕ) (by omega : 3 ≤ Lift.depth n.size (n-1))).trans (Lift.depth_dvd _ _)
    omega
  have hd : Batch.Gate.direct n=none := by
    simp [Batch.Gate.direct,show ¬n<4 by omega,show n%2≠0 by omega,show n%3≠0 by omega]
  have hs : Route.ones (((n+1)/4)-1).bits = 0 := by
    let a := (n+1)/8
    have he : (n+1)/4-1=Nat.bit false a := by rw [Nat.bit_val];simp;unfold a;omega
    rw [he,Nat.bits_append_bit _ _ (by simp;unfold a;omega)]
    rfl
  have hn : 2^17 ≤ n := Nat.lt_size.mp (by omega)
  have hh : ¬n<46656 := by omega
  refine ⟨hj,hd,?_⟩
  simp [EuclidStrip.decideAll,hj,show n%4=3 by omega,hs,early,useStrip,hh]

theorem family (L K : ℕ) (hk : 0<K) :
    ∃ p>L, p.Prime ∧ p%216=19 ∧ Lift.depth p.size (p-1)=2 ∧
      Batch.Gate.direct p=none ∧ EuclidStrip.decideAll p=EuclidStrip.applyRoot p 0 ((p+1)/4) 2 ∧
      ∀ N S : ℕ, p.size ≤ K*N → ((p-1)/6).size-1 ≤ S →
        CM.V p.size < total K N S ∧ CM.U p.size < total K N S := by
  obtain ⟨p,hp,pr,hh⟩ := Nat.forall_exists_prime_gt_and_modEq (L+2^(K+18))
    (by decide : (216:ℕ)≠0) (by decide : Nat.Coprime 19 216)
  have h : p%216=19 := hh
  have hb : K+18 < p.size := Nat.lt_size.mpr (by omega)
  obtain ⟨hj,hd,he⟩ := reaches h (by omega)
  refine ⟨p,(Nat.le_add_right _ _).trans_lt hp,pr,h,hj,hd,he,?_⟩
  intro N S hfit hs
  have := digits (by omega : 5 ≤ p.size)
  exact limit hk hfit (by omega) (by omega)

end BitRace.PlusTrace.EuclidStrip.Bill
