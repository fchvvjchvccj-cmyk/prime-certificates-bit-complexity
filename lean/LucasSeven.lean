import LucasRoom
import LucasSegment

/-! 在九列窗口上用压缩后的六列或七列控制器执行整段平方。 -/
namespace BitRace.EF.Criterion.LucasSeven
open BitRace.Replay BitRace.Replay.Composite Sweep LucasSweep
open LucasWindowScan LucasSegment.Band
open LucasWatch (Verdict flags used done)

variable {K n x v : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

theorem addresses (hk : 5 ≤ K) (D : LucasPhase.Driver K) (e : Full K)
    (hh : D.len ≤ 7) (S : Type) [Fintype S] (t : ℕ) (ht : t+1 ≤ 6377) :
    Fintype.card (Addr (compact D e) t S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) ⊕ S) := by
  have h := LucasRoom.room hk D e hh S
  simp only [LucasSegment.Band.Addr,LucasStop.Controller.Place,LucasHandoff.Aux,Fintype.card_sum,Fintype.card_fin] at h ⊢
  omega

theorem fromFrame (D : LucasPhase.Driver 16384) (hh : D.len ≤ 7)
    (t : ℕ) (exit : Verdict → S) (e : Full 16384) (ext : Mont.Ext 16384) (c : Codec 16384)
    (target : S → Cmd (Addr (compact D e) t S)) (pn : 1 < n) (ho : Odd n)
    (hr : 4*n ≤ (2^16384)^9) (hu : (2^16384)^9 ≤ 4*2^16384*n)
    (hx : x < 2*n) (hv : x ≡ (2^16384)^9*v [MOD n]) (miss : Early.auto n = false)
    (r : let j := if done (flags n v) then 0 else used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^9*v^(2^j) [MOD n] →
         Runs (code (compact D e) c t exit target)
           (jump (compact D e) (exit (flags n (v^(2^j))))) u (stack (ready c 9 z n) a) b tree) :
    Runs (LucasFocus.program e ext c (enter (compact D e) c t exit)
        (code (compact D e) c t exit target))
      (LucasFocus.go (.begin none)) u (stack (BitRace.Frame.ready e ext 9 n x) a) b
      (timed (LucasFocus.outward 9 + LucasFocus.inward 9 +
        (if done (flags n v) then 0 else t+1 + LucasHandoff.bill 16384 D.len 9 t (used n v t))) tree) :=
  fromFocus (compact D e) t exit e ext c target (covers D e c (by omega))
    (show D.len ≤ 9 by omega) (by decide) pn ho hr hu hx hv miss r

theorem window (L : ℕ) :
    166318246 + 2064460 + L + LucasCache.total 16384 7 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 6377 := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals norm_num [cost,bits];omega

theorem budget (t j extra : ℕ) (ht : t+1 ≤ 6377) (hj : j ≤ t+1) (he : extra ≤ 74380) :
    166318246 + 2064460 + (t+1 + LucasHandoff.bill 16384 7 9 t j) + extra + 1 ≤
      11453802336 + 49153 := by
  have h := LucasHandoff.no_loss 16384 7 9 t j (by decide) hj
  rw [LucasCache.total_eq] at h
  norm_num [cost,bits] at h
  omega

theorem prices :
    (seven 16384).len = 7 ∧ (LucasSix.six 16384).len = 6 ∧
    cost (bits 16384) (9-7) = 393236 ∧ LucasCache.total 16384 7 9 2 = 4227282 ∧
    166318246+2064460+6378+LucasCache.total 16384 7 9 6378+1 =
      11453802336+49153+1498566 := by decide +kernel

end BitRace.EF.Criterion.LucasSeven
