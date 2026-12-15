import RaceInlineChain
import BitRace.Replay.Simulation

/-! 直接编译为题面指令。制证模式保留既有输出，验证模式另读证书尾，
    带有多余位时必须拒绝。计时从已装好四个因子的帧开始。 -/
namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep

abbrev PC4 (K : ℕ) := Addr K Bool
def first (K : ℕ) : PC4 K := .inl (.first,start K)
def table {K : ℕ} (e : Full K) (d : Codec K) : PC4 K → Cmd (PC4 K) :=
  code e d id (fun v => .halt v)

theorem finite (K : ℕ) :
    ∃ k, ∃ j : Replay.Addr (PC4 K) ≃ Fin (k+1), j (active (first K))=0 :=
  Replay.addresses (first K)

theorem answer (t : ℕ) (v : Bool) (c : Bits) :
    (timed t (.halt v)).accept c=(v && c.isEmpty) ∧ [] ∈ (timed t (.halt v)).leaves := by
  induction t with
  | zero => simp [timed,Tree.accept,Tree.leaves]
  | succ t ih => rw [timed_succ];exact ih

variable {K N x y n f g k : ℕ} (e : Full K) (d : Codec K)
  (j : Replay.Addr (PC4 K) ≃ Fin (k+1)) (u a b : Bits)
  (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N)
  (hx : x<2*n) (hy : y<2*n) (hf : f<2*n) (hg : g<2*n)
include hN ho hR hx hy hf hg

theorem halt :
    Runs (table e d) (first K) u (stack (entry e d N x y n f g) a) b
      (timed (3*bill K N) (.halt (hit n x y f g))) := by
  apply chain e d id (fun v => .halt v) hN ho hR hx hy hf hg
  intro v _
  exact .halt rfl

theorem verifier (c : Bits) (t : ℕ) :
    loop (compile j (table e d) false) false t (j (active (first K))) u c
      (stack (entry e d N x y n f g) a) b [] =
    if 3*bill K N+2≤t then some (hit n x y f g && c.isEmpty,[]) else none := by
  rw [(halt e d u a b hN ho hR hx hy hf hg).ver j,timed_time,(answer _ _ _).1]
  simp only [Tree.time,show 1+3*bill K N+1=3*bill K N+2 by omega]

theorem generator (o : Bits) (t : ℕ) :
    loop (compile j (table e d) true) true t (j (active (first K))) u []
      (stack (entry e d N x y n f g) a) b o =
    if 3*bill K N+1≤t then some (hit n x y f g,o.reverse) else none := by
  rw [(halt e d u a b hN ho hR hx hy hf hg).gen j (answer _ _ []).2,timed_time,(answer _ _ _).1]
  simp [Tree.time,Nat.add_comm]

end BitRace.OrbitEnd.Inline.Hardware
