import BitRace.Replay.SeedFill
import BitRace.Replay.SeedOdd
import BitRace.Replay.SeedScale

/-! If a cyclic group killed by n-1 contains the short seed interval,
it must generate all the units at every nontrivial proper divisor. -/
namespace BitRace.ShortSeeds

variable {n T s J : ℕ}

def Rich (n T : ℕ) := ∃ g : ZMod n, g^(n-1) = 1 ∧ Generated g T

theorem units_of_rich (hn : 1 < n) (h : Rich n T) : Seeds n T := by
  obtain ⟨g,eq,seed⟩ := h
  intro i p lt
  exact (ZMod.isUnit_iff_coprime _ _).mp (invertible (by omega : 0 < n-1) eq (seed i p lt))

theorem proper_small (unit : Seeds n T) {m : ℕ} (hm : 1 < m) (lt : m < n) (dv : m ∣ n) :
    m*T < n := by
  obtain ⟨u,eq⟩ := dv
  have pos : 0 < u := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,mul_zero] at eq;omega
  have ne : u ≠ 1 := by intro e;rw [e,mul_one] at eq;omega
  have hi : T < u := by
    by_contra! le
    have cop := (unit u pos le).of_dvd_right (show u ∣ n from ⟨m,eq.trans (mul_comm _ _)⟩)
    exact ne (by simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] using cop)
  exact (Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < m)).trans_eq eq.symm

theorem prime (hn : 1 < n) (ns : n.sqrt^2 ≠ n) (hs : 1 ≤ s) (hT : 2 ≤ T)
    (enough : s^2 < T) (span : (3*(J+1))^(2*s) ≤ T^(s-1))
    (room : s^2*n < T^3*J) (ok : Rich n T) : n.Prime := by
  have h := units_of_rich hn ok
  have odd := Nat.coprime_two_right.mp (h 2 (by decide) hT).symm
  apply recognize hn odd ns
  intro m hm lt dv
  let : NeZero m := ⟨by omega⟩
  have more := proper_small h hm lt dv
  have cover : s^2*m < T^2*J := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le T)
    calc
      _ = s^2*(m*T) := mul_assoc _ _ _
      _ ≤ s^2*n := Nat.mul_le_mul_left _ more.le
      _ < T^3*J := room
      _ = _ := by ring
  obtain ⟨g,eq,seed⟩ := ok
  let φ := ZMod.castHom dv (ZMod m)
  have main : (φ g)^(n-1) = 1 := by rw [← map_pow,eq,map_one]
  have mapped : Generated (φ g) T := by
    intro i hi le
    obtain ⟨a,ha⟩ := seed i hi le
    exact ⟨a,by rw [← map_pow,ha,map_natCast]⟩
  have pos : 0 < n-1 := by omega
  exact consequence pos main (fill hs hT enough span cover pos main mapped)

theorem rich_of_prime (hp : n.Prime) (ht : T < n) : Rich n T := by
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,all⟩ := IsCyclic.exists_monoid_generator (α := (ZMod n)ˣ)
  refine ⟨g,ZMod.pow_card_sub_one_eq_one g.ne_zero,?_⟩
  intro i hi le
  let y := ZMod.unitOfCoprime i
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi (le.trans_lt ht))).symm
  obtain ⟨k,hk⟩ := all y
  change g^k = y at hk
  exact ⟨k,by rw [← Units.val_pow_eq_pow_val,hk];exact ZMod.coe_unitOfCoprime _ _⟩

theorem criterion (hb : 2048 ≤ n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧ Rich n (limit n.size) := by
  have hn : 1 < n := by
    by_contra! no
    have : n.size ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  obtain ⟨lo,hi⟩ := seed_size hb
  constructor
  · intro hp
    refine ⟨?_,rich_of_prime hp hi⟩
    intro eq
    have dv : n.sqrt ∣ n := ⟨n.sqrt,by rw [← pow_two];exact eq.symm⟩
    rcases (Nat.dvd_prime hp).mp dv with h|h
    · rw [h] at eq;omega
    · rw [h] at eq;nlinarith
  · exact fun h => prime hn h.1 (by have := Nat.lt_size_self n.size;unfold slack;omega : 1 ≤ slack n.size)
      lo (margin hb) (reach hb) (space hb) h.2

end BitRace.ShortSeeds
