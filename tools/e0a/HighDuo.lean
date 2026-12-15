import tools.e3.DuoExample
import IndexBill

/-! 素数位长全一串在双模筛出口附带高指数证据。沿用原程序与后继。 -/
namespace BitRace.OrbitEnd.Credit.High
open Replay Replay.Composite ShapeTest.Power EF.Criterion.Sweep

variable {n b p h d : ℕ}

theorem constantOne (ph : h.Prime) (one : n ≡ 1 [MOD h])
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p ≡ 1 [MOD h]) (d : ℕ) :
    Packet.Valid n d ⟨h,true⟩ ∧ orderOf (n : ZMod h) = 1 := by
  have e : (n:ZMod h) = 1 := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one] at one
    exact one
  have o := orderOf_eq_one_iff.mpr e
  have cp : n.Coprime h := (ZMod.isUnit_iff_coprime _ _).mp (by rw [e];exact isUnit_one)
  refine ⟨⟨ph,⟨⟨ph.one_lt,cp,?_⟩,?_⟩,fun _ => ?_⟩,o⟩
  · intro p hp dv
    exact ⟨0,by rw [o];decide,by simpa using all p hp dv⟩
  · simpa using one.pow (2*d)
  · simpa using one.pow d

theorem residues (hb : b.Prime) (big : 2 < b) :
    ones b ≡ 1 [MOD b] ∧ ones b ≡ 1 [MOD 2] := by
  have eq : ones b + 1 = 2^b := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have cp := (Nat.coprime_primes Nat.prime_two hb).mpr (by omega)
  have flt := Nat.ModEq.pow_totient cp
  rw [Nat.totient_prime hb] at flt
  constructor
  · apply Nat.ModEq.add_right_cancel' 1
    rw [eq,← Nat.sub_add_cancel (by omega : 1≤b),pow_succ,Nat.sub_add_cancel (by omega : 1≤b)]
    simpa using flt.mul_right 2
  · exact Nat.odd_iff.mp (odd_ones hb.pos)

def pair (b : ℕ) : List Packet := [⟨2,true⟩,⟨b,true⟩]

theorem packets (hb : b.Prime) (big : 2 < b) (d : ℕ) :
    Good (ones b) d (pair b) ∧ orderOf (ones b:ZMod b)=1 := by
  obtain ⟨x,y⟩ := residues hb big
  have all (p : ℕ) (hp : p.Prime) (dv : p ∣ ones b) :
      p ≡ 1 [MOD b] ∧ p ≡ 1 [MOD 2] := by
    obtain ⟨k,_,rfl⟩ := FactorGate.prime_shape hp hb big dv
    constructor <;> apply Nat.ModEq.symm <;> apply (Nat.modEq_iff_dvd' (by omega)).mpr <;>
      rw [Nat.add_sub_cancel]
    · exact dvd_mul_of_dvd_right (dvd_mul_left b k) _
    · exact dvd_mul_right _ _
  have a := constantOne hb x (fun p hp dv => (all p hp dv).1) d
  have c := constantOne Nat.prime_two y (fun p hp dv => (all p hp dv).2) d
  refine ⟨⟨by simp [Ordered,pair,big],?_⟩,a.2⟩
  intro v hv
  simp [pair] at hv
  rcases hv with rfl | rfl
  · exact c.1
  · exact a.1

theorem exit {S : Type} (J : Ternary.Tail S) (large : 131072 ≤ b)
    (pass : ¬ DuoGate.refuses b) (d : ℕ) :
    ∃ t, Runs (DuoGate.program J) (.inl .one) (ones b).bits.tail [] []
      (timed t (Ternary.outcome J (ones b) false)) ∧ 4*(t+3) ≤ b^2 ∧
      Good (ones b) d (pair b) ∧ (b-4)/6 * orderOf (ones b:ZMod b) < b-1 ∧
      ¬ Index.Affordable b b := by
  have hb : b.Prime := not_not.mp (fun h => pass (.inl h))
  have gt := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
  obtain ⟨y,t,hr,sch,run⟩ := DuoGate.route J (odd_ones hb.pos) (by omega)
  have miss := mt (DuoGate.hit_ones b).mp pass
  rw [Bool.eq_false_iff.mpr (mt hr.mp miss)] at run
  have cost := DuoGate.schedule_limit (by rw [size_ones];omega) sch
  rw [size_ones] at cost
  obtain ⟨ok,o⟩ := packets hb (by omega) d
  refine ⟨t,run,cost,ok,by rw [o];omega,?_⟩
  rintro ⟨c,e,f,paid⟩
  have := Index.slotCap (by omega) f paid
  omega

end BitRace.OrbitEnd.Credit.High
