import BitRace.Replay.OffsetMatrix

/-! E0a with no factor list in its check. The finite controller
must still obtain and verify its relations from the restored frame.
An explicit window contains exponentially many ordinary labels. -/
namespace BitRace.Offset

open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep

variable {n p y k : ℕ}

theorem marked_window (hp : p.Prime) (lo : 0 < y) (hi : y+2*k ≤ p) :
    Window p y k ∧ Flat p y k := by
  let : Fact p.Prime := ⟨hp⟩
  have small (i) (h : i < 2*k) : ¬ p ∣ y+i :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  refine ⟨fun i h => (hp.coprime_iff_not_dvd.mpr (small i h)).symm,?_⟩
  intro i h
  have lx : ((y+i:ℕ) : ZMod p) ≠ 0 := fun z => small i h
    ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have ly : (y : ZMod p) ≠ 0 := fun z =>
    Nat.not_dvd_of_pos_of_lt lo (by omega : y < p) ((ZMod.natCast_eq_zero_iff _ _).mp z)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one lx,ZMod.pow_card_sub_one_eq_one ly]

theorem criterion (hb : 2048 ≤ n.size) {z : Bits} (len : z.length = WordScan.width n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧ Window n (full n z) (BitRace.Offset.width n.size) ∧
      Flat n (full n z) (BitRace.Offset.width n.size) := by
  have large : 1 < n := by
    by_contra! no
    have : n.size ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  obtain ⟨lo,hi⟩ := full_bounds hb len
  constructor
  · intro hp
    refine ⟨?_,marked_window hp lo (by omega)⟩
    intro eq
    have dv : n.sqrt ∣ n := ⟨n.sqrt,by rw [← pow_two];exact eq.symm⟩
    rcases (Nat.dvd_prime hp).mp dv with h|h
    · rw [h] at eq
      omega
    · rw [h] at eq
      nlinarith
  · rintro ⟨ns,u,f⟩
    exact prime_of_flat large (layout hb).2.2 ns u f

def Found (n : ℕ) (z : Bits) : Prop :=
  ∃ m : ℕ, ∃ x : Option (Fin m) → ℕ, ∃ E : Fin m → Ratio.Row (Fin m),
    Check n (full n z) (BitRace.Offset.width n.size) x E = true

variable {K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {hk : 6 ≤ K} {f : Octant.Target K} (T : Trial e hk f M S)

def Certified := ∀ n z, reached K M n z → pick f n z = true → T.yes n z = true → Found n z

theorem safe (ok : Certified T) : T.Safe := by
  intro n z h sel yes
  obtain ⟨_,_,_,pass⟩ := ok n z h sel yes
  exact checked pass

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Certified T) (ready : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : D3.Frozen :=
  T.frozen large big (safe T ok) ready e3

end BitRace.Offset
