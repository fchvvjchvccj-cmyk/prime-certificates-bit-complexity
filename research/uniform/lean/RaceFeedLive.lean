import RaceFeedRounds

/-! 固定块宽、一张表，同时处理原始迹和已付费的差值。
    不预读列数，不需要额外四轨输入。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

def initial (K : ℕ) (s : Mode) : State K :=
  .inl (s.map Prod.snd,s.map Prod.fst,true,none)

theorem finite (K : ℕ) (s : Mode) :
    ∃ k, ∃ j : Replay.Addr (State K) ≃ Fin (k+1), j (active (initial K s))=0 :=
  Replay.addresses (initial K s)

variable {K N n x y X Y k : ℕ} {s : Mode} {w : Joint.Cert}
  (d : Codec K) (u a b : Bits)

theorem halt (rel : Rel x y n X Y s) (hN : 0<N) (ho : Odd n)
    (hR : 4*n≤(2^K)^N) (hx : X<2*n) (hy : Y<2*n) :
    Runs (machine d) (initial K s) u (stack (ready d N x n) a) (stack (ready d N y n) b)
      (timed (time K N) (.halt (Narrow.hit n X Y))) := by
  obtain ⟨e⟩ := MulDigit.codec_exists K
  have h : Fits x n X (s.map Prod.fst) ∧ Fits y n Y (s.map Prod.snd) := by
    cases s with
    | none => exact rel
    | some p => cases p;exact rel
  have eq : Narrow.hit n X Y=Narrow.hit n Y X := by unfold Narrow.hit;rw [mul_comm]
  rw [eq]
  exact rounds e d u a b ho hR hy hx N 0 (zero_add N) hN y n (s.map Prod.snd) (s.map Prod.fst)
    (ready d N x n) (by rw [pow_zero,Nat.div_one];exact h.2)
    (Zip.len d _ _ _) (by rw [fixed d h.1,input,ite_eq_left rfl])

theorem run (hN : 0<N) (hR : 4*n≤(2^K)^N) (p : readySix w n=true) (v : Inputs w n x y s) :
    Runs (machine d) (initial K s) u (stack (ready d N x n) a) (stack (ready d N y n) b)
      (timed (time K N) (.halt (w.run n))) := by
  obtain ⟨X,Y,r,o,hx,hy,h⟩ := valid p v
  rw [←h]
  exact halt d u a b r hN o hR hx hy

variable (j : Replay.Addr (State K) ≃ Fin (k+1))
  (hN : 0<N) (hR : 4*n≤(2^K)^N) (p : readySix w n=true) (v : Inputs w n x y s)
include hN hR p v

theorem verifier (c : Bits) (t : ℕ) :
    loop (compile j (machine d) false) false t (j (active (initial K s))) u c
      (stack (ready d N x n) a) (stack (ready d N y n) b) [] =
    if time K N+2≤t then some (w.run n && c.isEmpty,[]) else none :=
  ver j (run d u a b hN hR p v) c t

theorem generator (o : Bits) (t : ℕ) :
    loop (compile j (machine d) true) true t (j (active (initial K s))) u []
      (stack (ready d N x n) a) (stack (ready d N y n) b) o =
    if time K N+1≤t then some (w.run n,o.reverse) else none :=
  gen j (run d u a b hN hR p v) o t

end Stream
end BitRace.OrbitEnd.Feed
