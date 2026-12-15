import tools.e3.PowerScale
import tools.e3.PowerCoin

/-! 同一路径上计入三项扫描、固定因子观察器、标记和后端。空串与任意追加尾串分别计时。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {K M m : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Ternary.Front (Coin.Place K M Q S))}

theorem ordinary (lo : 4 ≤ b) : ¬ Ternary.near (ones b) := by
  rw [Ternary.near,all_bits]
  simp [Ternary.second,Ternary.tally,Ternary.tagCount]
  omega

theorem account (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ Ternary.detects n) (wheel : D.kill n=false) :
    ∃ j, (0 < j ↔ Ternary.near n) ∧ j ≤ Ternary.rounds n.size ∧
      (P.plan.tree n).time [] + 1 = Ternary.label n.size j+3 ∧
      ∀ c : Bool, ∀ tail : Bits,
        (P.plan.tree n).time (c::tail) + 1 = Coin.allowance K n.size j +
          if Frame.reject K n (Marked.base [c]) then 0 else T.steps n [c] := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨j,sel,hi,clock⟩ := Ternary.pass install odd (by omega) miss
  refine ⟨j,sel,hi,?_,?_⟩
  · rw [(clock []).2]
    change 1 + Ternary.label n.size j + 1 + 1 = _
    omega
  · intro c tail
    rw [(clock _).2]
    change (Coin.fork (D.work T n) (D.answer T n)).time (c::tail) +
      Ternary.label n.size j + 1 + 1 = _
    rw [Coin.time,(D.missed T wheel _).2,T.exact_work big odd (Coin.length _ _),
      Coin.allowance,Coin.base,Focus.Engine.used]
    change Focus.Engine.pack K n.size (Sample.width 0 n.size) +
      (if Frame.reject K n (Marked.base [c]) then 0 else T.steps n [c]) +
      7 + Ternary.label n.size j + 1 + 1 = _
    omega

theorem no_accept (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ Ternary.detects n) (wheel : D.kill n=false)
    (bad : ¬ n.Prime) (safe : T.Safe) (z : Bits) :
    (P.plan.tree n).accept z = false := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨_,_,_,clock⟩ := Ternary.pass install odd (by omega) miss
  rw [(clock _).1]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨c,rfl,yes⟩ := (Coin.right (work:=D.work T n) (answer:=D.answer T n) z).mp h
  rw [(D.missed T wheel _).1,T.yes_iff big (Coin.length n c)] at yes
  exact bad (safe _ _ yes.1 yes.2)

theorem both_live (hb : 131072 ≤ b) (big : M ≤ (ones b).size)
    (clean : ∀ x, 0 < x → x ≤ 27 → x.Coprime (ones b)) (K : ℕ) (c : Bool) :
    Focus.live (Brief.keep K) M (Sample.width 0) (ones b) [c] :=
  ⟨big,odd_ones (by omega),Coin.length _ _,both_markers hb clean K c⟩

theorem actual (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (big : M ≤ (ones b).size) (wheel : D.kill (ones b)=false)
    (clean : ∀ x, 0 < x → x ≤ 27 → x.Coprime (ones b)) :
    (P.plan.tree (ones b)).time [] + 1 = 2*b+3 ∧
    ∀ c : Bool, ∀ tail : Bits,
      (P.plan.tree (ones b)).time (c::tail) + 1 =
        Coin.allowance K b 0 + T.steps (ones b) [c] := by
  have hb : 131072 ≤ b := by rw [size_ones] at big;omega
  have no := ordinary (by omega : 4 ≤ b)
  obtain ⟨j,sel,_,empty,full⟩ := account install (odd_ones (by omega)) big (mt Ternary.counted no) wheel
  have zero : j=0 := Nat.eq_zero_of_not_pos (mt sel.mp no)
  subst j
  rw [size_ones] at empty
  refine ⟨by simpa [Ternary.label] using empty,fun c tail => ?_⟩
  rw [full,size_ones,both_markers hb clean]
  rfl

end BitRace.Replay.Composite.ShapeTest.Power
