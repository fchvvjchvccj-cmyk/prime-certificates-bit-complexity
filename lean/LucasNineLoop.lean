import LucasFeed

/-! 五轨入口到实际停机。布尔出口只表示选定的判号读数，前筛命中则直接拒绝。 -/
namespace BitRace.EF.Criterion.LucasNineLoop
open BitRace.Replay BitRace.Replay.Composite Sweep LucasSweep
open LucasWatch (Verdict used done flags)
open LucasResident (fee)
variable {N x n t v k : ℕ}
abbrev Place (N t : ℕ) := LucasFocus.Place (LucasResident.Addr 16384 N t Bool)

variable (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384)
  (readout : Verdict → Bool) (fixed : Bool)

noncomputable def program (N t : ℕ) : Place N t → Cmd (Place N t) :=
  LucasFocus.program e ext d (LucasNine.enter d readout fixed)
    (LucasResident.code d readout false fixed (fun s => .halt s))

def time (N t n v : ℕ) (fixed : Bool) :=
  if Early.auto n then LucasFocus.outward N
  else LucasFocus.outward N + LucasFocus.inward N +
    if done (flags n v) then 0 else fee 16384 N t false fixed

def answer (readout : Verdict → Bool) (t n v : ℕ) :=
  let j := if done (flags n v) then 0 else used n v t
  if Early.auto n then false else readout (flags n (v^(2^j)))

theorem finite (N t : ℕ) :
    ∃ k, ∃ j : BitRace.Replay.Addr (Place N t) ≃ Fin (k+1), j (active (LucasFocus.go (.begin none))) = 0 :=
  BitRace.Replay.addresses (S := Place N t) (LucasFocus.go (.begin none))

variable (pn : 1 < n) (ho : Odd n) (hr : 4*n ≤ (2^16384)^N) (hu : (2^16384)^N ≤ 4*2^16384*n)
  (hx : x < 2*n) (hv : x ≡ (2^16384)^N*v [MOD n]) (u a b : Bits)
include pn ho hr hu hx hv

theorem halt :
    Runs (program e ext d readout fixed N t) (LucasFocus.go (.begin none)) u
      (stack (BitRace.Frame.ready e ext N n x) a) b
      (timed (time N t n v fixed) (.halt (answer readout t n v))) := by
  unfold time answer
  cases h : Early.auto n with
  | true =>
    simp only [ite_true]
    exact LucasFocus.stopped e ext d _ _ pn (by omega) h
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    apply LucasNine.fromFrame readout e ext d fixed (fun s => .halt s) pn ho hr hu hx hv h
    intro j z _ _
    exact .halt rfl

theorem loopTime (j : BitRace.Replay.Addr (Place N t) ≃ Fin (k+1)) (o : Bits) (fuel : ℕ) :
    loop (compile j (program e ext d readout fixed N t) true) true fuel
      (j (active (LucasFocus.go (.begin none)))) u [] (stack (BitRace.Frame.ready e ext N n x) a) b o =
      if time N t n v fixed+1 ≤ fuel then some (answer readout t n v,o.reverse) else none :=
  BitRace.OrbitEnd.Feed.gen j (halt e ext d readout fixed pn ho hr hu hx hv u a b) o fuel

omit pn ho hr hu hx hv in
theorem budget (n v : ℕ) (fixed : Bool) :
    166318246 + time 9 131071 n v fixed + 1 ≤ 169529623 := by
  unfold time
  split_ifs <;> cases fixed <;> decide +kernel

end BitRace.EF.Criterion.LucasNineLoop
