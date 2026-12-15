import BitRace.Replay.ShiftAny
import BitRace.Replay.ShiftWire

/-! Each local shift or alignment table is keyed by its modulus.
Existing sign and scalar networks can also be selected. -/
namespace BitRace.PowerClass.Shift
open Sign Scalar Polynomial
variable {n h t : ℕ}

inductive Packet (n : ℕ) where
  | shifts (A : Finset ℕ) (f : (ZMod n)[X])
  | legacy (m : ℕ) (S : Stock m) (G : Network m)

def Entry (n t h : ℕ) : Packet n → Prop
  | .shifts A f => Blocks n h A ∧ Valid n h A f
  | .legacy _ S G => Odd n ∧ G.base=h ∧ Paid n S ∧ G.Valid n t S

theorem Entry.sound {w : Packet n} (ok : Entry n t h w) : Restricts n h := by
  cases w with
  | shifts _ _ => exact ok.2.sound ok.1
  | legacy m S G =>
    obtain ⟨odd,eq,paid,v⟩ := ok
    exact eq ▸ Network.sound odd paid v

def Found (n t : ℕ) :=
  2 ≤ n ∧ ∃ (T : Shape) (R : ℕ → Packet n),
    Wiring.On n (fun h => Entry n t h (R h)) T ∧ End n T.base

theorem sound (ok : Found n t) : n.Prime := by
  obtain ⟨two,T,R,v,e⟩ := ok
  exact Wiring.finish two (Wiring.force (fun _ => Entry.sound) v) e

theorem collect (hp : n.Prime) (t : ℕ) :
    ∃ R : ℕ → Packet n, ∀ h, 1 < h → n.Coprime h → h ≤ threshold n^2 → Entry n t h (R h) := by
  have get (h : ℕ) : ∃ w : Packet n, 1 < h → n.Coprime h → Entry n t h w := by
    by_cases b : 1 < h ∧ n.Coprime h
    · obtain ⟨A,outside,bad,_⟩ := any_units b.1 b.2
      obtain ⟨f,v⟩ := Shift.supply hp b.1 b.2 outside
      exact ⟨.shifts A f,fun _ _ => ⟨bad,v⟩⟩
    exact ⟨.shifts ∅ 0,fun a u => (b ⟨a,u⟩).elim⟩
  choose R pick using get
  exact ⟨R,fun h hi cp _ => pick h hi cp⟩

theorem ready (hp : n.Prime) (big : 65 ≤ n.size) (t : ℕ) : Found n t := by
  obtain ⟨T,⟨two,v,wide,fine⟩,cap,_⟩ := PowerClass.supply hp big
  obtain ⟨R,labels⟩ := collect hp t
  refine ⟨two,Shape.erase T,R,Wiring.plug v cap labels,Or.inl ?_⟩
  rw [Shape.base_erase]
  exact ⟨wide,fine⟩

theorem exactness (big : 65 ≤ n.size) : Found n t ↔ n.Prime :=
  ⟨sound,fun hp => ready hp big t⟩

end BitRace.PowerClass.Shift


/-! One real coin and the existing scaled-frame interface suffice
for supply. Finding and checking the packet data still needs a
timed implementation on the prescribed machine. -/
namespace BitRace.PowerClass.Shift
open Replay Focus Scalar.Triangular EF.Criterion EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep

variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)

def Answer := ∀ n z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
  (T.yes n z = true ↔ Found n (seed K n z))

theorem all_prime (ans : Answer T) {p : ℕ} (hp : p.Prime) (big : 65 ≤ p.size) :
    Brief.All T p := fun z hit => (ans p z hit).mpr (ready hp big _)

theorem fixed_rate (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (ans : Answer T) {p : ℕ} (hp : p.Prime) (big : M ≤ p.size) :
    (1:ℚ)/2 ≤ ((Sample.plan T hk hm (Brief.fits hk hm)).tree p).mass :=
  Brief.half (Sample.schedule T hk hm (Brief.fits hk hm)) hp (by omega) big (Brief.one _)
    (all_prime T ans hp (by omega))

theorem solve [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (ans : Answer T)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ e2 e3
  · exact fun n z hit yes => sound ((ans n z hit).mp yes)
  · exact fun p hp big => all_prime T ans hp (by omega)

end BitRace.PowerClass.Shift
