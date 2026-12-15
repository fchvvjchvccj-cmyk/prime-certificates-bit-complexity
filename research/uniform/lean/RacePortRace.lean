import RacePortPrice

/-! 固定同一张有限表检验所有比较路径。即使输入超过窗口，验证器也按首个越界位拒绝。
    制证的时间比较要求成功集合非空，因而不能由本定理推出任意大素数覆盖。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

theorem floorBill {b k : ℕ} {xs : List ℕ} (hb : 64<b) (h : BitRace.path b xs) :
    b^2 < 2*BitRace.bill b xs k := by
  cases xs with
  | nil =>
    have hh : b≤64 := h.1
    omega
  | cons x xs =>
    have hx := h.2 (b,x) (by simp [BitRace.edges])
    have hh : b<2*(x-1+k) := by simp only at hx;omega
    have first : b*(x-1+k)≤BitRace.bill b (x::xs) k := by
      simp [BitRace.bill,BitRace.edges]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by omega : 0<b),first]

theorem fixed (hk : 16384≤K) (hn : N≤12) {b : ℕ} (hb : 8*K≤b) :
    256*limit K N≤b^2 := by
  have h : limit K N≤limit K 12 := by
    unfold limit pairCost fee span
    rw [Stream.costEq,Stream.costEq]
    gcongr
  have h₂ := Nat.pow_le_pow_left hb 2
  have h₃ := Nat.mul_le_mul_left K hk
  apply le_trans (Nat.mul_le_mul_left _ h)
  unfold limit pairCost fee span LucasSweep.bits
  rw [Stream.costEq]
  nlinarith only [h₂,h₃,hk]

theorem compete {i : ℕ} (j : Replay.Addr (Ctrl K N) ≃ Fin (i+1))
    (hk : 16384≤K) (hn : N≤12) (hb : 8*K≤n.size) {xs : List ℕ} (path : BitRace.path n.size xs) :
    let m := unitPair d N W A j
    (∀ c, m.v n c<BitRace.bill n.size xs 0) ∧
    ((m.ok n).Nonempty → m.G n<(BitRace.bill n.size xs 1:ℚ)) := by
  have e := fixed N hk hn hb
  have h₀ := floorBill (k:=0) (by omega) path
  have h₁ := floorBill (k:=1) (by omega) path
  constructor
  · intro c
    have r : bill K N W A n c ≤ limit K N := outerBound K N n W A c
    change bill K N W A n c < _
    omega
  · intro h
    apply lt_of_le_of_lt (meanBound d N W A j h)
    exact_mod_cast (show 2*limit K N<BitRace.bill n.size xs 1 by omega)

theorem failsSmall (d₀ : Codec 32) {i : ℕ} (e : Replay.Addr (Ctrl 32 3) ≃ Fin (i+1)) :
    let m := unitPair d₀ 3 family selectRoot e
    BitRace.path Joint.exampleN.size [42] ∧
    (BitRace.bill Joint.exampleN.size [42] 1:ℚ)< m.G Joint.exampleN ∧
    BitRace.bill Joint.exampleN.size [42] 0< m.v Joint.exampleN [true] := by
  intro m
  rw [show Joint.exampleN.size=80 by decide +kernel]
  obtain ⟨_,_,_,_,_,_,p,h₁,h₀⟩ := prices
  have hm : m.G Joint.exampleN=4593 := (retry d₀ e).2.1
  have hv : m.v Joint.exampleN [true]=4509 := casesPaid.2.1
  rw [hm,hv,h₁,h₀]
  exact ⟨p,by norm_num,by decide⟩
end
end Entry
end BitRace.OrbitEnd.Feed.Port
