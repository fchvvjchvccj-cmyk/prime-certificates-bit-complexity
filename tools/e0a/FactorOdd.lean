import BitRace.Replay.NormOddBound
import FactorCredit
import RaceCreditMix

/-! 不必逐例分解 n−1。用位长减一的奇因子限制主素数幂。 -/
namespace BitRace.OrbitEnd.Credit.OddLength
open BitRace.OddBound

variable {q k r t d : ℕ} {L : List Packet}

theorem points (ht : 2≤t) (hr : 5≤r) (o : Odd r) (hq : q.Prime)
    (dv : q^k ∣ num r t-1) : (seed (q^k)).points ≤ 2*(t*(r-1))+1 := by
  have h := cap ht hr o hq dv
  have low : 2^(seed (q^k)).points ≤ (q^k)^2 :=
    Packet.lower (a:=seed (q^k)) (show 0<q^k from pow_pos hq.pos _)
  have u := low.trans_lt (Nat.pow_lt_pow_left h (by decide : 2≠0))
  rw [←pow_mul] at u
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp u
  omega

def sample := num 13 5801
theorem width : sample.size=150827 := by
  exact le_antisymm (Nat.size_le.mpr (by decide +kernel))
    (Nat.lt_size.mpr (by decide +kernel : 2^150826 ≤ sample))
theorem factor : 25640591 ∣ sample := by decide +kernel
theorem pr : Nat.Prime 25640591 := by norm_num

theorem anchor (hq : q.Prime) (dv : q^k ∣ sample-1) :
    (seed (q^k)).points ≤ 139225 := by
  unfold sample at dv
  exact points (r:=13) (t:=5801) (by decide) (by decide) (by decide) hq dv

theorem gap (hd : 0<d) (hq : q.Prime) (dv : q^k ∣ sample-1) (valid : Good sample d L) :
    total (seed (q^k)::L)+11528*d < sample.size*d := by
  have lo := factorBound (by decide +kernel : 2 ≤ sample) hd pr factor valid
  rw [pow_mul] at lo
  have hi := lo.trans_le (Nat.pow_le_pow_left (by decide : 25640591^3 ≤ 2^74) d)
  rw [←pow_mul] at hi
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
  have a := anchor hq dv
  change (seed (q^k)).points+total L+11528*d < sample.size*d
  rw [width];omega

theorem initial (hq : q.Prime) (dv : q^k ∣ sample-1) (valid : Good sample 1 L) :
    total L≤49 ∧ total (seed (q^k)::L)+11553 ≤ sample.size := by
  have u := mersenneBound (by decide +kernel : sample+1=2^150827)
    (by decide +kernel) pr factor valid
  have a := anchor hq dv
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (u.trans_lt (by decide : (25640591-1)^2 < 2^50))
  change total L≤49 ∧ (seed (q^k)).points+total L+11553 ≤ sample.size
  rw [width];omega

end BitRace.OrbitEnd.Credit.OddLength
