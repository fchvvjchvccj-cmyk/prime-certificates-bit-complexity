import FactorCredit
import TowerCredit

/-! 结合 6t+1 位的分圆分块和一个素因子，限制单个主素数幂加任意有效包。 -/
namespace BitRace.OrbitEnd.Credit.Boundary
open BitRace.Tower.Six

variable {q k t p d : ℕ} {L : List Packet}

theorem limit (ht : 2≤t) (hd : 0<d) (hp : p.Prime) (hpv : p ∣ num t)
    (hq : q.Prime) (dv : q^k ∣ num t-1) (valid : Good (num t) d L) :
    total (seed (q^k)::L) < 4*t + 3*d*p.size := by
  have two : 2≤num t := Nat.lt_size.mp (by rw [BitRace.Tower.Six.length];omega : 1 < (num t).size)
  exact Nat.add_lt_add_of_le_of_lt (points ht hq dv) (scoreLimit two hd hp hpv valid)

def sample := num 24618

theorem width : sample.size=147709 := BitRace.Tower.Six.length 24618
theorem factor : 5908361 ∣ sample := by decide +kernel
theorem pr : Nat.Prime 5908361 := by norm_num

theorem gap (hd : 0<d) (hq : q.Prime) (dv : q^k ∣ sample-1) (valid : Good sample d L) :
    total (seed (q^k)::L)+49169*d < sample.size*d := by
  have lo := factorBound (by decide +kernel : 2 ≤ sample) hd pr factor valid
  rw [pow_mul] at lo
  have hi := lo.trans_le (Nat.pow_le_pow_left (by decide : 5908361^3 ≤ 2^68) d)
  rw [←pow_mul] at hi
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
  unfold sample at dv
  have cap := BitRace.Tower.Six.points (t:=24618) (by decide) hq dv
  change (seed (q^k)).points+total L+49169*d < sample.size*d
  rw [width];omega

theorem initial (hq : q.Prime) (dv : q^k ∣ sample-1) (valid : Good sample 1 L) :
    total L≤44 ∧ total (seed (q^k)::L)+49193 ≤ sample.size := by
  have u := mersenneBound (by decide +kernel : sample+1=2^147709)
    (by decide +kernel) pr factor valid
  unfold sample at dv
  have cap := BitRace.Tower.Six.points (t:=24618) (by decide) hq dv
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (u.trans_lt (by decide : (5908361-1)^2 < 2^45))
  change total L≤44 ∧ (seed (q^k)).points+total L+49193 ≤ sample.size
  rw [width];omega

end BitRace.OrbitEnd.Credit.Boundary
