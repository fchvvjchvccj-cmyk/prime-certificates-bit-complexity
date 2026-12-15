import tools.e3.DuoClose

/-! 精确边界是下一组的首个可能素因子。模八排除的指标无需在机器上试算。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def floor (b : ℕ) := 2*left b ((b.size+4)*b)+1

theorem hit_ones (b : ℕ) : rejects (ones b) ↔ refuses b := by
  rw [rejects,size_ones,ite_eq_left rfl]

theorem locate {p : ℕ} (big : 8 ≤ b) (hb : b.Prime)
    (hp : p.Prime) (dv : p ∣ ones b) :
    ∃ k, 1 ≤ k ∧ (p = 2*left b (k*b)+1 ∨ p = 2*right (k*b)+1) := by
  have odd := hb.odd_of_ne_two (by omega)
  obtain ⟨i,pos,e⟩ := FactorGate.prime_shape hp hb (by omega) dv
  have h := mod_eight hp odd dv
  rw [e] at h
  have pair := eligible odd h
  let k := (i+3)/4
  have step : i+gap (mode b)=4*k ∨ i=4*k := by
    have := low b
    unfold k
    omega
  refine ⟨k,by unfold k;omega,?_⟩
  rw [e]
  rcases step with l|r
  · left
    have a := congrArg (· * b) l
    rw [add_mul,mul_assoc] at a
    unfold left
    omega
  · right
    rw [r,mul_assoc]
    rfl

theorem prime_floor {p : ℕ} (big : 8 ≤ b) (miss : ¬ refuses b)
    (hp : p.Prime) (dv : p ∣ ones b) : floor b ≤ p := by
  have hb : b.Prime := not_not.mp (fun h => miss (.inl h))
  obtain ⟨k,pos,e⟩ := locate big hb hp dv
  have low := Nat.lt_size.mpr (show 2^3 ≤ b by omega)
  have le : b.size+4 ≤ k := by
    by_contra! fail
    apply miss
    refine .inr ⟨by unfold width;omega,k,pos,by omega,?_⟩
    rcases e with h|h
    · left;exact h ▸ dv
    · right;exact h ▸ dv
  unfold floor
  unfold left right at *
  have := Nat.mul_le_mul_right b le
  omega

theorem coprime_below (big : 8 ≤ b) (miss : ¬ refuses b)
    (pos : 0 < n) (lim : n < floor b) : n.Coprime (ones b) := by
  apply Nat.coprime_of_dvd
  intro p hp dv pn
  exact lim.not_ge ((prime_floor big miss hp pn).trans (Nat.le_of_dvd pos dv))

theorem exact_screen (pr : b.Prime) (big : 8 ≤ b) :
    rejects (ones b) ↔ ∃ p, Nat.Prime p ∧ p ∣ ones b ∧ p < floor b := by
  rw [hit_ones]
  constructor
  · rintro (bad|⟨_,k,lo,hi,dv⟩)
    · exact (bad pr).elim
    have a := Nat.mul_le_mul_right b lo
    have cap := Nat.mul_le_mul_right b (low b).2
    have upper := Nat.mul_le_mul_right b hi
    unfold floor left
    rw [Nat.succ_mul (b.size+3)]
    have take (n : ℕ) (dv : n ∣ ones b) (pos : 1 < n) (le : n ≤ 8*(k*b)+1) :
        ∃ p, Nat.Prime p ∧ p ∣ ones b ∧ p < 2*(4*((b.size+3)*b+b)-gap (mode b)*b)+1 := by
      obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd pos.ne'
      have small := Nat.le_of_dvd (by omega : 0 < n) div
      exact ⟨p,hp,div.trans dv,by omega⟩
    unfold pair left right at dv
    rcases dv with dv|dv <;> exact take _ dv (by omega) (by omega)
  · rintro ⟨p,hp,dv,lt⟩
    by_contra miss
    exact lt.not_ge (prime_floor big miss hp dv)

theorem improves (big : 8 ≤ b) : 4*(FactorGate.floor b - 1)+1 < floor b := by
  unfold floor FactorGate.floor left
  rw [show b.size+4=b.size+2+2 by omega,add_mul (b.size+2) 2 b]
  have := Nat.mul_le_mul_right b (low b).2
  omega

theorem preserves (big : 8 ≤ b) (old : FactorGate.rejects (ones b)) : rejects (ones b) := by
  by_cases hp : b.Prime
  · obtain ⟨p,h,dv,lt⟩ := (FactorGate.exact_screen hp big).mp old
    have := improves big
    exact (exact_screen hp big).mpr ⟨p,h,dv,by omega⟩
  · exact (hit_ones _).mpr (.inl hp)

end BitRace.Replay.Composite.DuoGate
