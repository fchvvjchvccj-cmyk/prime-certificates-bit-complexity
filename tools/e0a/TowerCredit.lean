import BitRace.Replay.TowerSix
import RaceCreditMix

/-! 独立接统一制证第十六轮。六次分圆上界包含次高位可能贡献的额外一分。 -/
namespace BitRace.Tower.Six
open OrbitEnd.Credit

variable {t q k d s : ℕ} {L : List Packet}

theorem length (t : ℕ) : (num t).size=6*t+1 := by
  have h := Nat.one_le_pow (6*t) 2 (by decide)
  have lo : 6*t < (num t).size := Nat.lt_size.mpr (by rw [num,pow_succ];omega)
  have hi : (num t).size ≤ 6*t+1 := Nat.size_le.mpr (by rw [num,pow_succ];omega)
  omega

theorem points (ht : 2≤t) (hq : q.Prime) (dv : q^k ∣ num t-1) :
    (seed (q^k)).points ≤ 4*t := by
  have bound := cap ht hq dv
  have up : 4≤2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have tight : 3*((2^t)^2+2^t+1) ≤ 4*(2^t)^2 := by nlinarith
  have small : ((2^t)^2+2^t+1)^2 < 2^(4*t+1) := by
    rw [pow_succ 2 (4*t),mul_comm 4 t,pow_mul]
    have pos : 0<(2^t)^4 := by positivity
    nlinarith only [Nat.pow_le_pow_left tight 2,pos]
  have lo : 2^(seed (q^k)).points ≤ (q^k)^2 :=
    Packet.lower (a:=seed (q^k)) (show 0<q^k from pow_pos hq.pos _)
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lo.trans_lt ((Nat.pow_le_pow_left bound 2).trans_lt small))
  omega

theorem need (ht : 2≤t) (hq : q.Prime) (dv : q^k ∣ num t-1)
    (score : (num t).size*d ≤ total (seed (q^k)::L)) :
    (6*t+1)*d ≤ 4*t+total L := by
  rw [length,total,List.map_cons,List.sum_cons] at score
  exact score.trans (Nat.add_le_add_right (points ht hq dv) _)

theorem example_gap (hq : q.Prime) (dv : q^k ∣ num 36788-1)
    (score : (num 36788).size*1 ≤ total (seed (q^k)::L)) : 73577≤total L := by
  have h := need (by decide : 2≤36788) hq dv score
  omega

theorem firstAnchor (s : ℕ) : Anchor (2^(2^s)+1) (2^(s+1)) := by
  let n := 2^(2^s)+1
  have h : 2≤2^(2^s) := Nat.pow_le_pow_right (by decide : 0<2) Nat.one_le_two_pow
  have hi : 2<n := by unfold n;omega
  have dv : 2^(s+1) ∣ n-1 := by
    rw [show n-1=2^(2^s) by unfold n;omega]
    exact pow_dvd_pow _ Nat.lt_two_pow_self
  have neg : (2:ZMod n)^(2^s) = -1 := by
    have z := ZMod.natCast_self n
    change (↑(2^(2^s)+1:ℕ):ZMod n)=0 at z
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  apply root hi.le Nat.prime_two dv (2:ZMod n)
  · rw [neg]
    intro e
    have z : (↑(2:ℕ):ZMod n)=0 := by
      rw [Nat.cast_ofNat,show (2:ZMod n)=1+1 by ring]
      exact (congrArg (fun a : ZMod n => a+1) e.symm).trans (neg_add_cancel _)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hi ((ZMod.natCast_eq_zero_iff _ _).mp z)
  · rw [neg];simp

end BitRace.Tower.Six
