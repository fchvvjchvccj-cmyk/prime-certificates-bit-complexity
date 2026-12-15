import tools.e3.GrowCRT

/-! 最小素因子精确为 p 的三幂族。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}

def First (n p : ℕ) : Prop := ∀ q < p, Nat.Prime q → ¬ q ∣ n

theorem First.skip (h : First n p) (lo : 1 < d) (lt : d < p) : ¬ d ∣ n := by
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd lo.ne'
  exact fun e => h q ((Nat.le_of_dvd (by omega) dv).trans_lt lt) hq (dv.trans e)

theorem grow (s : Seed p m) (gap : Gap p L)
    (ht : 131072 ≤ t) (lp : p < 2^t) (room : p^4*L ≤ 3^t) :
    ∃ n, t < n.size ∧ n ≤ 3^(3*t) ∧ Trap n p m ∧ First n p := by
  obtain ⟨u,hu,lt,dv,ex⟩ := initial s t
  let A := 3^(2*t)*(m*(m+1))
  let B := p*(p-1)
  have safe : ∀ q < p, Nat.Prime q → q ∣ A*B → ¬ q ∣ A*u+1 := by
    intro q l prime bad
    rcases prime.dvd_mul.mp bad with qA|qB
    · exact prime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left
        (qA.trans (dvd_mul_right A u)) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)))
    rcases prime.dvd_mul.mp qB with eq|qp
    · exact (l.ne ((Nat.prime_dvd_prime_iff_eq prime s.prime).mp eq)).elim
    exact fun e => prime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left qp s.unit.symm)
      (((ex.add_right 1).dvd_iff qp).mp e)
  obtain ⟨j,jl,hj⟩ := avoid gap _ _ safe
  let v := m*(m+1)*(u+B*j)
  let n := 3^(2*t)*v+1
  have eq : n=A*u+1+A*B*j := by unfold n v A;ring
  have prime := s.prime
  have big := s.big
  have hm := s.pos
  have l := s.lt
  have pos : 0 < v := by unfold v;positivity
  have small : v < 3^t := by
    have mid : u+B*j < B*L := by
      calc
        _ < B+B*j := Nat.add_lt_add_right lt _
        _ = B*(j+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ jl
    have le : m*(m+1)*B ≤ p^4 := by
      rw [show p^4 = p*p*(p*p) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) l.le)
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact (Nat.mul_lt_mul_of_pos_left mid (by positivity : 0 < m*(m+1))).trans_le
      (by rw [← mul_assoc];exact (Nat.mul_le_mul_right _ le).trans room)
  have bound : n ≤ 3^(3*t) := by
    rw [show 3*t=2*t+t by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left small (by positivity)
  have low : 2^t ≤ n := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : t ≤ 2*t)).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
  have sz := Nat.lt_size.mpr low
  refine ⟨n,sz,bound,?_,by rw [eq];exact hj⟩
  have pn : p ∣ n := by
    rw [eq]
    exact dvd_add dv (((dvd_mul_right p (p-1)).trans (dvd_mul_left B A)).trans (dvd_mul_right _ _))
  have comp : ¬ n.Prime := fun pr =>
    (lp.trans_le low).ne ((Nat.prime_dvd_prime_iff_eq prime pr).mp pn)
  have unit : (3^(2*t)*v).Coprime n := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have dm := (((dvd_mul_right m (m+1)).trans (dvd_mul_right _ (u+B*j))).trans
    (dvd_mul_left v (3^(2*t))))
  have wheel := Nat.Coprime.of_dvd_left dm unit
  have three := Nat.Coprime.of_dvd_left
    ((dvd_pow_self 3 (by omega : 2*t ≠ 0)).trans (dvd_mul_right _ _)) unit
  have odd := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left
    (s.small 2 (by decide) (by decide)) wheel)
  refine ⟨by omega,odd,comp,three,wheel,by exact dm,s.small,hm,prime,s.huge,pn,?_,t,v,rfl,small⟩
  rw [eq,show A*u+1+A*B*j-1=A*u+A*B*j by omega]
  have zero := Nat.modEq_zero_iff_dvd.mpr
    ((((dvd_mul_left (p-1) p).trans (dvd_mul_left B A)).trans (dvd_mul_right _ j)))
  exact ex.add zero

end BitRace.Replay.Composite.DuoStop.Growing
