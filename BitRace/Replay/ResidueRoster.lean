import BitRace.Replay.ResidueSetup

/-! Fourteen overlapping bins account for every possible small
divisor in the target residue class. The roots here are only a
mathematical catalog; a separate certificate can exclude them. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {n a j F r p x t : ℕ}

theorem locate {R : ℕ} (hx : 0 < x) (fit : x < R^t) :
    ∃ i : Fin t, R^i.val ≤ x ∧ x < R^(i.val+1) := by
  induction t with
  | zero => rw [pow_zero] at fit;omega
  | succ t ih =>
    rcases lt_or_ge x (R^t) with lo|hi
    · obtain ⟨i,l,u⟩ := ih lo
      exact ⟨i.castSucc,l,u⟩
    · exact ⟨⟨t,by omega⟩,hi,fit⟩

theorem window (hn : n < radix a^64) (big : radix a^18 ≤ F)
    (shape : F*x+1 = p) (sq : p^2 ≤ n) : x < radix a^14 := by
  by_contra! ge
  have low : radix a ^ (18+14) ≤ p := by
    rw [pow_add]
    exact (Nat.mul_le_mul big ge).trans (by omega)
  have bad := (Nat.pow_le_pow_left low 2).trans sq
  rw [← pow_mul] at bad
  exact hn.not_ge bad

abbrev Bundle := Fin 14 → ℤ[X]
def SetUp (n r a : ℕ) (P : Bundle) := ∀ i : Fin 14, Ticket n r a i.val (P i)

theorem assemble (ha : 11 ≤ a) (pos : 0 < n) (hn : n < radix a ^ 64) (r : ℕ) :
    ∃ P, SetUp n r a P := by
  choose P ok using fun i : Fin 14 => available ha i.isLt pos hn r
  exact ⟨P,ok⟩

noncomputable def roster (P : Bundle) : Finset ℕ :=
  univ.biUnion fun i => (P i).roots.toFinset.image Int.toNat

variable {P : Bundle}

theorem SetUp.quota (ok : SetUp n r a P) : (roster P).card ≤ 224 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin 14, 16 := by
      apply sum_le_sum
      intro i _
      exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (ok i).2.1))
    _ = 224 := by simp

theorem SetUp.cover (ok : SetUp n r a P) (hn : n < radix a ^ 64)
    (big : radix a^18 ≤ F) (data : F*r+1 = n)
    (shape : F*x+1 = p) (dv : p ∣ n) (sq : p^2 ≤ n) (pos : 0 < x) :
    x ∈ roster P := by
  obtain ⟨i,l,u⟩ := locate pos (window hn big shape sq)
  have eq := (ok i).root data big shape dv l u.le
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨(x:ℤ),
    Multiset.mem_toFinset.mpr ((mem_roots (ok i).1).mpr eq),Int.toNat_natCast _⟩⟩

def Clear (n F : ℕ) (P : Bundle) :=
  ∀ x ∈ roster P, 0 < x → (F*x+1)^2 ≤ n → ¬ (F*x+1) ∣ n

theorem of_prime (hp : n.Prime) (pos : 0 < F) (P : Bundle) : Clear n F P := by
  intro x _ hx sq dvd
  have lo := Nat.mul_pos pos hx
  have eq := ((Nat.dvd_prime hp).mp dvd).resolve_left (by omega)
  rw [eq] at sq
  have := hp.one_lt
  nlinarith

theorem SetUp.prime (ok : SetUp n r a P) (hn : n < radix a ^ 64)
    (two : 2 ≤ n) (big : radix a^18 ≤ F) (data : F*r+1 = n)
    (localDiv : ShortSeeds.Fourth.Common n F) (passed : Clear n F P) : n.Prime := by
  by_contra bad
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := Nat.minFac_dvd n
  have sq := Nat.minFac_sq_le_self (by omega) bad
  obtain ⟨x,hx⟩ := localDiv _ pr dv
  have h := pr.one_lt
  have pos : 0 < x := by by_contra! no;rw [show x = 0 by omega,mul_zero] at hx;omega
  have e : F*x+1 = n.minFac := by omega
  have mem := ok.cover hn big data e dv sq pos
  have no := passed x mem pos (by rwa [e])
  exact no (by rwa [e])

end BitRace.ClassBox
