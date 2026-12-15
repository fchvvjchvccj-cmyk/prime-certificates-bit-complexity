import BitRace.Replay.AtomPairs

/-! Arbitrary positive pairwise coprime atoms in a cyclic subgroup.
The many rational products are a counting device only. -/
namespace BitRace.ShortSeeds.Atoms
open Finset EF.Criterion.Smooth
variable {n H k : ℕ} {S A : Finset ℕ} {z w : Ratio} {g : ZMod n}

def Supports (g : ZMod n) (S : Finset ℕ) := ∀ a ∈ S, member g a

theorem mul (ok : Supports g S) (sub : A ⊆ S) : member g (amount A) := by
  classical
  have get (i) (hi : i ∈ S) : ∃ e : ℕ, g^e = i := ok i hi
  choose! e he using get
  refine ⟨∑ i ∈ A, e i,?_⟩
  rw [amount,Nat.cast_prod,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i h => he i (sub h)

theorem ratio (ok : Supports g S) (h : Suitable S H) (hz : z ∈ pairs S k) :
    member g (value n z) := by
  obtain ⟨a,b,_⟩ := info h hz
  obtain ⟨i,hi⟩ := mul ok a
  obtain ⟨j,hj⟩ := mul ok b
  exact ⟨i+j*(n-2),by rw [value,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul,hi,hj]⟩

theorem clear (hn : 2 ≤ n) (eq : g^(n-1) = 1)
    (ok : Supports g S) (h : Suitable S H) (hz : z ∈ pairs S k) :
    value n z * amount z.2 ≡ amount z.1 [MOD n] := by
  have root := EF.Criterion.power_one_iff.mp (power eq (mul ok (info h hz).2.1))
  rw [value,mul_assoc,← pow_succ,show n-2+1 = n-1 by omega]
  simpa using root.mul_left (amount z.1)

theorem injects (hn : 2 ≤ n) (eq : g^(n-1) = 1)
    (ok : Supports g S) (h : Suitable S H) (fit : H^(k+k) < n)
    (hz : z ∈ pairs S k) (hw : w ∈ pairs S k)
    (e : value n z ≡ value n w [MOD n]) : z = w := by
  obtain ⟨a,b,c,d,_⟩ := info h hz
  obtain ⟨a',b',c',d',_⟩ := info h hw
  rw [pow_add] at fit
  apply unique h hz hw
  apply Nat.ModEq.eq_of_lt_of_lt _
    ((Nat.mul_le_mul (scale h a c).2 (scale h b' d').2).trans_lt fit)
    ((Nat.mul_le_mul (scale h a' c').2 (scale h b d).2).trans_lt fit)
  calc
    _ ≡ value n z * amount z.2 * amount w.2 [MOD n] :=
      (clear hn eq ok h hz).symm.mul_right _
    _ ≡ value n w * amount z.2 * amount w.2 [MOD n] := (e.mul_right _).mul_right _
    _ = value n w * amount w.2 * amount z.2 := by ring
    _ ≡ _ [MOD n] := (clear hn eq ok h hw).mul_right _

def Enough (n H k N : ℕ) := H^(k+k) < n ∧ n < ((N.choose k)*((N-k).choose k))^2

theorem high (hn : 2 ≤ n) (eq : g^(n-1) = 1) (ok : Supports g S)
    (h : Suitable S H) (room : Enough n H k S.card) : n < orderOf g ^ 2 := by
  classical
  have pos : 0 < orderOf g := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one eq) (by omega)
  have get (t) (ht : t ∈ pairs S k) : ∃ a : ℕ, g^a = (value n t : ZMod n) := ratio ok h ht
  choose! a ha using get
  let f (t : Ratio) := a t % orderOf g
  have le : (pairs S k).card ≤ (range (orderOf g)).card := by
    apply card_le_card_of_injOn f
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
    · intro t ht s hs same
      apply injects hn eq ok h room.1 ht hs
      rw [← ZMod.natCast_eq_natCast_iff,← ha t ht,← ha s hs]
      exact pow_eq_pow_of_modEq (show a t ≡ a s [MOD orderOf g] from same) (pow_orderOf_eq_one g)
  rw [card_range,count] at le
  exact room.2.trans_le (Nat.pow_le_pow_left le 2)

theorem prime {F : ℕ} (hn : 2 ≤ n) (eq : g^(n-1) = 1) (ok : Supports g S)
    (h : Suitable S H) (room : Enough n H k S.card) (common : Fourth.Common n F)
    (size : n ≤ F^4) : n.Prime := by
  let : NeZero n := ⟨by omega⟩
  have gt := high hn eq ok h room
  apply Fourth.criterion (x := g.val) hn _ _ common size
  · rwa [← EF.Criterion.power_one_iff,ZMod.natCast_zmod_val]
  · rwa [ZMod.natCast_zmod_val]

end BitRace.ShortSeeds.Atoms
