import LucasFork
import RaceFeedScaled

/-! 固定 H 和两个降阶因子，输入为普通迹参数与模数。直接形成两项普通差值，
交给独立帧末乘机。证书的前置条件仍由调用者提供。 -/
namespace BitRace.EF.Criterion.LucasFeed
open BitRace.Replay Sweep LucasSweep BitRace.OrbitEnd
open Joint Inline
open LucasTrie (Seed seed)
variable {K N n H p q : ℕ} {w : Cert}

def diff (H p : ℕ) (s : Seed K N) : Seed K N :=
  seed K N (delta s.2.val H s.1.val p).val s.2.val

abbrev Place (K N : ℕ) := LucasFork.Place K N (Feed.Stream.State K)
variable (d : Codec K) (u a b : Bits)

noncomputable def machine (N H p q : ℕ) : Place K N → Cmd (Place K N) :=
  LucasFork.code d (diff H p) (diff H q) (Feed.Stream.initial K none)
    (fun s => LucasFocus.inject LucasFork.jump (Feed.Stream.machine d s))

def cost (K N : ℕ) := LucasFork.price K N + Feed.Stream.time K N

theorem run (hn : 0 < N) (hr : 4*n ≤ (2^K)^N) (ha : w.a < (2^K)^N)
    (hw : readySix w n = true) (hl : w.L.dedup = [p,q]) :
    Runs (machine d N w.H p q) (LucasFork.entry d) u (stack (ready d N w.a n) a) b
      (timed (cost K N) (.halt (w.run n))) := by
  let x := (delta n w.H w.a p).val
  let y := (delta n w.H w.a q).val
  have hv : rightDigits w n = [x,y] := by rw [rightDigits,hl];rfl
  obtain ⟨_,hx,hy,_⟩ := rightPair hw hv
  have h : n < (2^K)^N := by omega
  rw [cost,timed_add,stack,← LucasTrie.frameSeed d ha h]
  apply LucasFork.run
  apply LucasFork.embedded
  have eq (i : ℕ) : diff w.H i (seed K N w.a n) = seed K N (delta n w.H w.a i).val n := by
    rw [diff,show (seed K N w.a n).2.val = n from Nat.mod_eq_of_lt h,
      show (seed K N w.a n).1.val = w.a from Nat.mod_eq_of_lt ha]
  rw [eq,eq,LucasTrie.frameSeed d (show x < (2^K)^N by omega) h,
    LucasTrie.frameSeed d (show y < (2^K)^N by omega) h]
  exact Feed.Stream.run d u a b hn hr hw (show Feed.Inputs w n x y none from hv)

theorem verifier {k : ℕ} (j : BitRace.Replay.Addr (Place K N) ≃ Fin (k+1))
    (hn : 0 < N) (hr : 4*n ≤ (2^K)^N) (ha : w.a < (2^K)^N)
    (hw : readySix w n = true) (hl : w.L.dedup = [p,q]) (c : Bits) (t : ℕ) :
    loop (compile j (machine d N w.H p q) false) false t (j (active (LucasFork.entry d))) u c
      (stack (ready d N w.a n) a) b [] =
      if cost K N+2 ≤ t then some (w.run n && c.isEmpty,[]) else none :=
  Feed.ver j (run d u a b hn hr ha hw hl) c t

theorem finite (K N : ℕ) (d : Codec K) :
    ∃ k, ∃ j : BitRace.Replay.Addr (Place K N) ≃ Fin (k+1), j (active (LucasFork.entry d)) = 0 :=
  BitRace.Replay.addresses (S := Place K N) (LucasFork.entry d)

section
variable (c : Codec 32) (tailBits : Bits) (t : ℕ) {k : ℕ}
    (j : BitRace.Replay.Addr (Place 32 3) ≃ Fin (k+1))

theorem accepted :
    loop (compile j (machine c 3 259 7 37) false) false t (j (active (LucasFork.entry c))) u tailBits
      (stack (ready c 3 large.a exampleN) a) b [] =
      if 4720 ≤ t then some (tailBits.isEmpty,[]) else none := by
  have h := verifier c u a b j (by decide : 0 < 3) (by decide : 4*exampleN ≤ (2^32)^3)
    (by decide : large.a < (2^32)^3) win.1 (by decide : large.L.dedup = [7,37]) tailBits t
  rw [largeAccepted,Bool.true_and] at h
  exact h

theorem rejected :
    loop (compile j (machine c 3 65 13 5) false) false t (j (active (LucasFork.entry c))) u tailBits
      (stack (ready c 3 late.a 14299) a) b [] =
      if 4720 ≤ t then some (false,[]) else none := by
  have h := verifier c u a b j (by decide : 0 < 3) (by decide : 4*14299 ≤ (2^32)^3)
    (by decide : late.a < (2^32)^3) miss.2.1 (by decide : late.L.dedup = [13,5]) tailBits t
  rw [miss.2.2.2.2.2.2.1,Bool.false_and] at h
  exact h
end

theorem prices : LucasFork.price 16384 9 = 1327159 ∧ cost 16384 9 + 2 = 17695480 ∧
    cost 32 3 + 2 = 4720 := by decide +kernel

end BitRace.EF.Criterion.LucasFeed
