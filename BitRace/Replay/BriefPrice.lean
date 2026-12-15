import BitRace.Replay.BriefGuard
import BitRace.Replay.FocusFrozen

/-! One raw bit is sufficient for the guard itself. Either continuation
may spend the entire selected budget. A guard miss pays no tail cost. -/
namespace BitRace.Brief
open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

def keep (K : ℕ) : Focus.Rewrite K where
  need := 0
  cap := Nat.zero_le _
  word _ z := z
  patch _ x := x
  len _ _ _ := rfl
  small _ _ _ := rfl
  high _ _ _ := rfl

variable {K M n p : ℕ} {w fee : ℕ → ℕ} {A S : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {T : Engine e d (keep K) M w S} {P : Plan A}

def All (T : Engine e d (keep K) M w S) (p : ℕ) :=
  ∀ z, live (keep K) M w p z → T.yes p z = true

def Cap (T : Engine e d (keep K) M w S) (p t : ℕ) :=
  ∀ z, live (keep K) M w p z → T.steps p z ≤ t

theorem ready (hp : p.Prime) (hb : 2048 ≤ p.size) (large : M ≤ p.size)
    (one : w p.size = 1) (K : ℕ) :
    ∃ z, live (keep K) M w p z := by
  obtain ⟨z,len,go⟩ := one_live hp hb K
  exact ⟨z,large,Dispatch.Job.no_even_prime hp hb,len.trans one.symm,go⟩

theorem half (clock : T.Timed fee P) (hp : p.Prime) (hb : 2048 ≤ p.size)
    (large : M ≤ p.size) (one : w p.size = 1) (ok : All T p) :
    (1:ℚ)/2 ≤ (P.tree p).mass := by
  obtain ⟨z,hit⟩ := ready hp hb large one K
  have len := hit.2.2.1
  have yes := (T.yes_iff large len).mpr ⟨hit,ok z hit⟩
  have mem : z ∈ (P.tree p).good :=
    Finset.mem_filter.mpr ⟨(clock.leaf _ _).mpr len,(clock.accepts p z len).trans yes⟩
  have low : weight z ≤ (P.tree p).mass :=
    Finset.single_le_sum (fun a _ => (EF.weight_pos a).le) mem
  simpa only [weight,len,one,pow_one] using low

theorem price (clock : T.Timed fee P) (hp : p.Prime) (hb : 2048 ≤ p.size)
    (large : M ≤ p.size) (z : Bits) (len : z.length = w p.size) :
    (P.tree p).cost z = fee p.size + Engine.pack K p.size (w p.size) +
      w p.size + T.used p z := by
  rw [Tree.cost,clock.time p z len,T.exact_work large (Dispatch.Job.no_even_prime hp hb) len,len]
  omega

theorem paid {s : ℕ} (clock : T.Timed fee P) (hp : p.Prime) (hb : 2048 ≤ p.size)
    (large : M ≤ p.size) (one : w p.size = 1) (ok : All T p) (cap : Cap T p s)
    (room : 2*(fee p.size + Engine.pack K p.size (w p.size)+w p.size)+s < CM.U p.size) :
    (P.tree p).Pays p.size := by
  let H := fee p.size + Engine.pack K p.size (w p.size)+w p.size
  apply Tree.pays_of_half (s := H+s) (f := H) (half clock hp hb large one ok)
  · intro z hz
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hz
    have len := (clock.leaf p z).mp mem
    rw [price clock hp hb large z len,Engine.used]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    next clear =>
      have hit : live (keep K) M w p z :=
        ⟨large,Dispatch.Job.no_even_prime hp hb,len,Bool.eq_false_iff.mpr clear⟩
      exact cap z hit
  · intro z hz
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hz
    have len := (clock.leaf p z).mp mem
    rw [price clock hp hb large z len,Engine.used]
    split
    · exact le_rfl
    next clear =>
      have hit : live (keep K) M w p z :=
        ⟨large,Dispatch.Job.no_even_prime hp hb,len,Bool.eq_false_iff.mpr clear⟩
      exact (no ((clock.accepts p z len).trans ((T.yes_iff large len).mpr ⟨hit,ok z hit⟩))).elim
  · unfold H
    omega

end BitRace.Brief
