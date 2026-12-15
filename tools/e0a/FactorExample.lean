import FactorCredit
import RaceCreditMix

/-! 素位长全一回归。每个素数幂都落入三个互素块之一，所有其余包共用小素因子。 -/
namespace BitRace.OrbitEnd.Credit.ShortFactor

def input := 2^147503 - 1
def small := 2*724067689613857*12869402001
def lower := (2^73751-1)/724067689613857
def upper := (2^73751+1)/12869402001

variable {q k d p n x y : ℕ} {L : List Packet}

theorem divisor : 295007 ∣ input := by decide +kernel
theorem prime : Nat.Prime 295007 := by norm_num
theorem size : input.size=147503 := by
  exact le_antisymm (Nat.size_le.mpr (by decide +kernel))
    (Nat.lt_size.mpr (by decide +kernel : 2^147502 ≤ input))

theorem split (hq : q.Prime) (cp : x.Coprime y) (dv : q^k ∣ x*y) :
    q^k ∣ x ∨ q^k ∣ y := by
  by_cases a : q ∣ x
  · exact .inl (((cp.of_dvd_left a).pow_left k).dvd_of_dvd_mul_right dv)
  exact .inr (((hq.coprime_iff_not_dvd.mpr a).pow_left k).dvd_of_dvd_mul_left dv)

theorem anchorCap (hq : q.Prime) (dv : q^k ∣ input-1) : (seed (q^k)).points ≤ 147434 := by
  have e : input-1=small*(lower*upper) := by decide +kernel
  rw [e] at dv
  have cap : q^k≤upper := by
    rcases split hq (by decide +kernel) dv with h|h
    · exact (Nat.le_of_dvd (by decide +kernel) h).trans (by decide +kernel)
    rcases split hq (by decide +kernel) h with t|t
    · exact (Nat.le_of_dvd (by decide +kernel) t).trans (by decide +kernel)
    exact Nat.le_of_dvd (by decide +kernel) t
  have low : 2^(seed (q^k)).points≤(q^k)^2 :=
    Packet.lower (a:=seed (q^k)) (show 0<q^k from pow_pos hq.pos _)
  have hi := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((low.trans (Nat.pow_le_pow_left cap 2)).trans_lt (by decide +kernel : upper^2 < 2^147435))
  exact Nat.le_of_lt_succ hi

theorem others (hd : 0<d) (valid : Good input d L) : total L < 55*d := by
  have lim := factorBound (by decide +kernel : 2 ≤ input) hd prime divisor valid
  rw [pow_mul] at lim
  have u := lim.trans_le (Nat.pow_le_pow_left (by decide : 295007^3≤2^55) d)
  rw [←pow_mul] at u
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp u

theorem gap (hq : q.Prime) (dv : q^k ∣ input-1) (hd : 0<d) (valid : Good input d L) :
    total (seed (q^k)::L)+14*d < input.size*d := by
  have a := anchorCap hq dv
  have t := others hd valid
  change (seed (q^k)).points+total L+14*d < input.size*d
  rw [size];omega

theorem one (valid : Good input 1 L) : total L ≤ 36 := by
  have hi := mersenneBound (by decide +kernel : input+1=2^147503)
    (by decide +kernel) prime divisor valid
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (hi.trans_lt (by decide : (295007-1)^2 < 2^37)))

theorem shortfall (hq : q.Prime) (dv : q^k ∣ input-1) (valid : Good input 1 L) :
    total (seed (q^k)::L)+33 ≤ input.size := by
  change (seed (q^k)).points+total L+33 ≤ input.size
  have h := one valid
  have t := anchorCap hq dv
  rw [size];omega

end BitRace.OrbitEnd.Credit.ShortFactor
