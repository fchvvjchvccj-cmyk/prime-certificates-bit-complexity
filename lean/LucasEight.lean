import LucasRoom
import LucasSegment

/-! 八列驻留驱动，给出任意足长帧上的运行与不超过十一列时的地址界。 -/
namespace BitRace.EF.Criterion.LucasEight
open BitRace.Replay BitRace.Replay.Composite Sweep LucasSweep
open LucasPair (Col)
open LucasWindowScan LucasSegment.Band
open LucasWatch (Verdict flags used done)

variable {K : ℕ} (d : Codec K) (m : LucasBridge.Mode)

abbrev Eight (K : ℕ) := Col K × LucasWindowScan.Seven K

def run (d : Codec K) (m : LucasBridge.Mode) (dir : Bool) : Rule (Eight K) (bits K) := fun p c =>
  let y := LucasWindowScan.run d m dir p.2 c
  ((p.1,y.1),y.2)

private theorem carry (dir : Bool) (w v z : Col K) (p : LucasLive.Payload K) (l : List (Col K)) :
    walk (run d m dir) (w,v,z,p) l =
      let y := walk (LucasLive.run d m dir) p l
      ((w,v,z,y.1),y.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [walk,run,LucasWindowScan.run,LucasSix.run,ih]

abbrev eight (K : ℕ) : LucasPhase.Driver K where
  len := 8
  Payload := Eight K
  beginAt d m l q := (l.getLast?.getD (d (0,0,0,false)),(LucasWindowScan.seven K).beginAt d m l.dropLast q)
  run := run
  unload d m p := LucasLive.unloadMore [p.2.2.1,p.2.1,p.1] d m p.2.2.2
  correct := by
    rintro d m l ⟨s,w⟩ r hl (rfl : w = _)
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨i,_|⟨j,_|⟨z,_|⟨v,_|⟨y,_|⟨u,l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [both,carry]
    exact LucasLive.simulateMore [z,v,y] d m a b c i j s r

variable {n x v : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

theorem addresses {N : ℕ} [NeZero N] (hk : 6 ≤ K) (hn : N ≤ 11) (D : LucasPhase.Driver K) (e : Full K)
    (hh : D.len = 8) (S : Type) [Fintype S] (t : ℕ) (ht : t+1 ≤ 12754) :
    Fintype.card (Addr (window N D e) t S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) ⊕ S) := by
  have h := LucasRoom.roomEight hk hn D e hh S
  simp only [LucasSegment.Band.Addr,LucasStop.Controller.Place,LucasHandoff.Aux,Fintype.card_sum,Fintype.card_fin] at h ⊢
  omega

theorem fromFrame {N : ℕ} [NeZero N] (hN : 8 ≤ N) (D : LucasPhase.Driver 16384) (hh : D.len = 8)
    (t : ℕ) (exit : Verdict → S) (e : Full 16384) (ext : Mont.Ext 16384) (c : Codec 16384)
    (target : S → Cmd (Addr (window N D e) t S)) (pn : 1 < n) (ho : Odd n)
    (hr : 4*n ≤ (2^16384)^N) (hu : (2^16384)^N ≤ 4*2^16384*n)
    (hx : x < 2*n) (hv : x ≡ (2^16384)^N*v [MOD n]) (miss : Early.auto n = false)
    (r : let j := if done (flags n v) then 0 else used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^N*v^(2^j) [MOD n] →
         Runs (code (window N D e) c t exit target)
           (jump (window N D e) (exit (flags n (v^(2^j))))) u (stack (ready c N z n) a) b tree) :
    Runs (LucasFocus.program e ext c (enter (window N D e) c t exit)
        (code (window N D e) c t exit target))
      (LucasFocus.go (.begin none)) u (stack (BitRace.Frame.ready e ext N n x) a) b
      (timed (LucasFocus.outward N + LucasFocus.inward N +
        (if done (flags n v) then 0 else t+1 + LucasHandoff.bill 16384 D.len N t (used n v t))) tree) :=
  fromFocus (window N D e) t exit e ext c target (coversWindow N D e c (by omega))
    (show D.len ≤ N by omega) (by omega) pn ho hr hu hx hv miss r

theorem limit (L : ℕ) :
    166318246 + 2064460 + L + LucasCache.total 16384 8 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 12754 := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals norm_num [cost,bits];omega

theorem budget (t j extra : ℕ) (ht : t+1 ≤ 12754) (hj : j ≤ t+1) (he : extra ≤ 45150) :
    166318246 + 2064460 + (t+1 + LucasHandoff.bill 16384 8 9 t j) + extra + 1 ≤
      11453802336 + 49153 := by
  have h := LucasHandoff.no_loss 16384 8 9 t j (by decide) hj
  rw [LucasCache.total_eq] at h
  have q : ((t+1)*9+1)/2 ≤ 57393 := by omega
  norm_num [cost,bits] at h
  omega

theorem prices :
    (eight 16384).len = 8 ∧
    cost (bits 16384) (9-8) = 196620 ∧ LucasCache.total 16384 8 9 2 = 2556046 ∧
    166318246+2064460+12755+LucasCache.total 16384 8 9 12755+1 =
      11453802336+49153+937952 := by decide +kernel

end BitRace.EF.Criterion.LucasEight
