import HighTable
import FactorOdd

/-! 将减一显式分成三个互素块。块无需是素数，任何单个素数幂只能落在一块内。 -/
namespace BitRace.OrbitEnd.Credit.High

variable {q k m a b c t : ℕ}

theorem splitPower (hq : q.Prime) (dvd : q^k ∣ a*b) (cp : Nat.Coprime a b) :
    q^k ∣ a ∨ q^k ∣ b := by
  by_cases x : q ∣ a
  · have y : ¬q ∣ b := fun y => hq.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd x y)
    exact .inl (((hq.coprime_iff_not_dvd.mpr y).pow_left k).dvd_of_dvd_mul_right dvd)
  exact .inr (((hq.coprime_iff_not_dvd.mpr x).pow_left k).dvd_of_dvd_mul_left dvd)

theorem triple (hq : q.Prime) (dvd : q^k ∣ m)
    (eq : m=a*b*c) (cop : Nat.Coprime a b ∧ Nat.Coprime (a*b) c)
    (size : (0<a ∧ a^2<2^t) ∧ (0<b ∧ b^2<2^t) ∧ (0<c ∧ c^2<2^t)) :
    (seed (q^k)).points < t := by
  rw [eq] at dvd
  obtain ⟨⟨pa,la⟩,⟨pb,lb⟩,⟨pc,lc⟩⟩ := size
  have lim : (q^k)^2 < 2^t := by
    rcases splitPower hq dvd cop.2 with u|u
    · rcases splitPower hq u cop.1 with v|v
      · exact (Nat.pow_le_pow_left (Nat.le_of_dvd pa v) 2).trans_lt la
      exact (Nat.pow_le_pow_left (Nat.le_of_dvd pb v) 2).trans_lt lb
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd pc u) 2).trans_lt lc
  have low : 2^(seed (q^k)).points ≤ (q^k)^2 :=
    Packet.lower (a:=seed (q^k)) (show 0<q^k from pow_pos hq.pos _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_lt lim)

namespace Table

def left := (2^75413-1) / ((2^5801-1)*8191)
def right := (2^75413+1) / ((2^5801+1)*2731*150827*2004175889)
def rest := (N-1)/(left*right)

theorem blocks : N-1=left*right*rest ∧ Nat.Coprime left right ∧
    Nat.Coprime (left*right) rest := by decide +kernel

theorem seedBound (hq : q.Prime) (dv : q^k ∣ N-1) :
    (seed (q^k)).points ≤ 139198 := by
  have x := triple (t:=139199) hq dv blocks.1 blocks.2 (by decide +kernel)
  omega

end Table
end BitRace.OrbitEnd.Credit.High
