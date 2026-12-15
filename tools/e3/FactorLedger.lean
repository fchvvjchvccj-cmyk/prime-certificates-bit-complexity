import tools.e3.FactorBudget

/-! 保留首位和任意证书后缀。非全一输入仍按原标签计费。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

def residual (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S)
    (n t : ℕ) :=
  D.kill n = false → ∀ z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
    overhead K n.size t + T.steps n z < CM.V n.size

theorem receipt (ok : Installed (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ rejects n) :
    ∃ t, schedule n t ∧ (P.plan.tree n).time [] + 1 = t+3 ∧
      ∀ c : Bool, ∀ tail : Bits, (P.plan.tree n).time (c::tail) + 1 =
        t+9+D.work T n [c] := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨t,s,clock⟩ := fallback ok odd (by omega) miss
  refine ⟨t,s,?_,?_⟩
  · rw [(clock []).2]
    change 1 + t + 1 + 1 = _
    omega
  · intro c tail
    rw [(clock _).2]
    change (Coin.fork (D.work T n) (D.answer T n)).time (c::tail) + t + 1 + 1 = _
    rw [Coin.time]
    omega

theorem live_price (odd : Odd n) (big : M ≤ n.size) (wheel : D.kill n = false)
    (z : Bits) (a : Focus.live (Brief.keep K) M (Sample.width 0) n z) :
    D.work T n z = Coin.base K n.size + T.steps n z := by
  rw [(D.missed T wheel _).2,T.exact_work big odd a.2.2.1,Focus.Engine.used,Coin.base]
  rw [ite_eq_right ((Bool.not_eq_true _).mpr a.2.2.2)]
  rfl

theorem each_word (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (odd : Odd n) (big : M ≤ n.size) (s : schedule n j) (h : residual D T n j) (c : Bool) :
    j+9+D.work T n [c] < CM.V n.size := by
  have room := short_room hk (hm.trans big) s
  unfold overhead at room
  cases eq : D.kill n with
  | true =>
    have := Coin.stopped D T big odd eq c
    omega
  | false =>
    have len := Coin.length n c
    rw [(D.missed T eq _).2,T.exact_work big odd len,Focus.Engine.used]
    change j+9+(Coin.base K n.size + (if Frame.reject K n (Marked.base [c]) then 0 else T.steps n [c])) < _
    split
    · omega
    next clear =>
      have a := h eq [c] ⟨big,odd,len,Bool.eq_false_iff.mpr clear⟩
      unfold overhead at a
      omega

theorem exact_deadline (ok : Installed (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ rejects n) :
    ∃ t, schedule n t ∧ (P.plan.tree n).time [] + 1 = t+3 ∧
      ((∀ z : Bits, z.length ≤ BitRace.budget n.size →
        (P.plan.tree n).time z + 1 < CM.V n.size) ↔ residual D T n t) := by
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big miss
  refine ⟨t,s,empty,?_⟩
  constructor
  · intro all wheel z live
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (live.2.2.1.trans (Brief.one n.size))
    have a := all [c] (by simp [BitRace.budget];omega)
    rw [clock,live_price odd big wheel _ live] at a
    unfold overhead
    omega
  · intro yes z _
    cases z with
    | nil =>
      have h := short_room hk (hm.trans big) s
      unfold overhead at h
      omega
    | cons c tail => rw [clock];exact each_word hk hm odd big s yes c

def Remaining (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S) :=
  ∀ n : ℕ, ¬n.Prime → Odd n → M ≤ n.size → ¬ rejects n →
    ∀ t, schedule n t → residual D T n t

theorem nonprime (ok : Installed (Coin.backend D T hk hm) P) (duty : Remaining D T)
    (bad : ¬n.Prime) (odd : Odd n) (big : M ≤ n.size) (z : Bits) :
    (P.plan.tree n).time z + 1 < CM.V n.size := by
  by_cases hit : rejects n
  · obtain ⟨_,_,a⟩ := early ok odd (by omega) hit
    exact (a z).2.2.2
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big hit
  cases z with
  | nil =>
    have := short_room hk (hm.trans big) s
    unfold overhead at this
    omega
  | cons c tail => rw [clock];exact each_word hk hm odd big s (duty n bad odd big hit t s) c

end BitRace.Replay.Composite.FactorGate
