import BitRace.Replay.CharacterLeaf

/-! An auxiliary square synchronizes one parity bit of two local
periods. Any overlap already supplied by the common modulus is kept. -/
namespace BitRace.PowerClass.Sign
variable {n h k p u v i j : ℕ} {D E : ℤ}

structure Match (n h k : ℕ) (D E : ℤ) : Prop where
  left : Supports h D
  right : Supports k E
  first : jacobiSym D n = -1
  second : jacobiSym E n = -1

theorem Match.available (d : Match n h k D E) (hp : n.Prime) :
    ∃ w, Verified n (D*E) w := by
  apply receipt hp
  rw [jacobiSym.mul_left,d.first,d.second]
  decide

structure Bridge where
  left : ℤ
  right : ℤ
  payment : Pair

def charge (n h k : ℕ) : Option Bridge → Prop
  | none => True
  | some e => Match n h k e.left e.right ∧ Verified n (e.left*e.right) e.payment

def gain : Option Bridge → ℕ
  | none => 1
  | some _ => 2

def Connected (n h k : ℕ) (e : Option Bridge) :=
  charge n h k e ∧ Nat.gcd (period n h) (period n k) ∣
    Nat.lcm (period n (Nat.gcd h k)) (gain e)

theorem compatible {e : Option Bridge} (odd : Odd n) (hp : p.Prime) (dv : p ∣ n)
    (positive : 0 < h) (a : n.Coprime h) (l : p ≡ n^i [MOD h]) (r : p ≡ n^j [MOD k])
    (ok : Connected n h k e) :
    i ≡ j [MOD Nat.gcd (period n h) (period n k)] := by
  apply Nat.ModEq.of_dvd ok.2
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have c := a.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k positive) c).mp
      ((l.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (r.of_dvd (Nat.gcd_dvd_right _ _)))
  · cases e with
    | none => exact Nat.modEq_one
    | some e =>
      obtain ⟨data,sq⟩ := ok.1
      exact same_parity odd hp dv data.left data.right data.first data.second l r sq

theorem merge (odd : Odd n) (a : Restricts n h) (b : Restricts n k)
    {e : Option Bridge} (ok : Connected n h k e) : Restricts n (Nat.lcm h k) := by
  have ph := a.1
  have pk := b.1
  have ph' : 0 < h := by omega
  have pk' : 0 < k := by omega
  have high := Nat.lcm_pos ph' pk'
  refine ⟨ph.trans_le (Nat.le_of_dvd high (Nat.dvd_lcm_left _ _)),
    (a.2.1.mul_right b.2.1).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
  intro p hp dv
  obtain ⟨i,_,l⟩ := a.2.2 _ hp dv
  obtain ⟨j,_,r⟩ := b.2.2 _ hp dv
  exact assemble ph' pk' a.2.1 b.2.1 l r (compatible odd hp dv ph' a.2.1 l r ok)

theorem cheap (hp : n.Prime) (d : Match n h k D E)
    (small : Nat.gcd (period n h) (period n k) ∣ 2) :
    ∃ w, Connected n h k (some ⟨D,E,w⟩) := by
  obtain ⟨w,ok⟩ := d.available hp
  exact ⟨w,⟨d,ok⟩,small.trans (Nat.dvd_lcm_right _ _)⟩

end BitRace.PowerClass.Sign
