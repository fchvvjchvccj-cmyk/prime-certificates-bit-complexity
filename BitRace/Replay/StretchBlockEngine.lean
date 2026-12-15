import BitRace.Replay.StretchLimitWord

/-! The two marks enter a single finite controller. In particular,
neither the length nor a primality bit is placed in program state. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay
variable {J K n M : ℕ} {S : Type} {u : Wire K}

def mark (β : Bool) : ℕ := if β then 27 else 19

def count (K n : ℕ) := (n.size+K+1)/K

def tape (u : Wire K) (n : ℕ) (β : Bool) : Bits :=
  stack (ready u (count K n) n (mark β)) []

def reject (K n : ℕ) : Bool :=
  if nz : n=0 then false else
    letI : NeZero n := ⟨nz⟩
    Fast.fails K (count K n) n

def spent (K n : ℕ) : ℕ :=
  if nz : n=0 then 0 else
    letI : NeZero n := ⟨nz⟩
    Fast.bill K (count K n) n

def accept (K n : ℕ) (yes : Bool) := if reject K n then false else yes

def cost (K n t : ℕ) := spent K n + if reject K n then 0 else t

theorem positive [NeZero n] (K : ℕ) :
    reject K n=Fast.fails K (count K n) n ∧ spent K n=Fast.bill K (count K n) n := by
  simp only [reject,spent,dite_eq_right (NeZero.ne n),and_self]

theorem parameters (hk : 16384≤K) (hb : 8*K≤n.size) (β : Bool) :
    209<n ∧ mark β<2^K := by
  have lo := Nat.lt_size.mp (show 8<n.size by omega)
  have hi := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 8≤K by omega)
  norm_num at lo hi
  unfold mark
  split <;> omega

structure Plan (S : Type) where
  C : S → Cmd S
  start : S
  yes : ℕ → Bool → Bool
  ticks : ℕ → Bool → ℕ

def Plan.runs (P : Plan S) (u : Wire K) (M : ℕ) (reach : ℕ → Bool → Prop) :=
  ∀ (n : ℕ) (β : Bool), M≤n.size → Odd n → reach n β →
    Runs P.C P.start [] (tape u n β) [] (timed (P.ticks n β) (.halt (P.yes n β)))

def lift (u : Wire K) (P : Plan S) : Plan (Addr K S) where
  C := code u P.C P.start
  start := start K S
  yes n β := accept K n (P.yes n β)
  ticks n β := cost K n (P.ticks n β)

theorem engine {P : Plan S} {reach : ℕ → Bool → Prop}
    (hk : 16384≤K) (hm : 8*K≤M)
    (residual : P.runs u M (fun n β => reach n β ∧ reject K n=false)) :
    (lift u P).runs u M reach := by
  intro n β big ho active
  have : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨hnum,hx⟩ := parameters hk (hm.trans big) β
  have eq := positive (n:=n) K
  change Runs (code u P.C P.start) (start K S) [] (tape u n β) []
    (timed (cost K n (P.ticks n β)) (.halt (accept K n (P.yes n β))))
  rw [cost,accept,eq.1,eq.2]
  exact run (s:=P.start) (t:=P.ticks n β) (yes:=P.yes n β) (x:=mark β)
    u (by omega) ho hnum rfl hx (fun live => residual n β big ho ⟨active,eq.1.trans live⟩)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
