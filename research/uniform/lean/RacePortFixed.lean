import RacePortRace

/-! 先选定机器，再量化输入、证书和路径。超长输入没有成功叶。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

def Exact (m : Machines) :=
  (∀ n, (m.Z n).sum BitRace.weight=1 ∧
    (∀ u ∈ m.Z n, ∀ v ∈ m.Z n, u <+: v → u=v) ∧
    (∀ z ∈ m.Z n, BitRace.run m.k m.gen true n z (m.g n z)=some (m.out n z) ∧
      BitRace.run m.k m.gen true n z (m.g n z-1)=none) ∧
    (∀ z ∈ m.ok n, let c := (m.out n z).2
      0<c.length ∧ c.length≤BitRace.budget n.size ∧ (m.ans n c).1=true)) ∧
  (∀ n c, BitRace.run m.h m.ver false n c (m.v n c)=some (m.ans n c) ∧
    BitRace.run m.h m.ver false n c (m.v n c-1)=none ∧
    ((m.ans n c).1=true → n.Prime ∧ 0<c.length ∧ c.length≤BitRace.budget n.size))

theorem exactPair {i : ℕ} (j : Replay.Addr (Ctrl K N) ≃ Fin (i+1)) (hj : j (active (init K N))=0) :
    Exact (unitPair d N W A j) :=
  ⟨fun n => ⟨coins.1,coins.2,generated d N W A j hj n,linked d N W A j n⟩,verified d N W A j hj⟩

set_option synthInstance.maxSize 4096 in
theorem samePair (hk : 16384≤K) (hn : N≤12) (W : Recipe) (A : Pick) :
    ∃ m : Machines, Exact m ∧ m.k=m.h ∧ m.k+1≤Fintype.card (Old K) ∧
      (∀ n, (m.ok n).Nonempty ↔ ∃ bit, ok K N W A n bit=true) ∧
      (∀ n : ℕ, K*N<n.size → m.ok n=∅) ∧
      ∀ n : ℕ, 8*K≤n.size → ∀ xs, BitRace.path n.size xs →
        (∀ c, m.v n c<BitRace.bill n.size xs 0) ∧
        ((m.ok n).Nonempty → m.G n<(BitRace.bill n.size xs 1:ℚ)) := by
  obtain ⟨d⟩ := LucasSweep.codec_exists K
  obtain ⟨i,j,hj⟩ := finite K N
  refine ⟨unitPair d N W A j,exactPair d N W A j hj,rfl,?_,covered d N W A j,
    fun _ h => (outside d N W A j h).1,fun _ h _ p => compete d N W A j hk hn h p⟩
  have he := Fintype.card_congr j
  rw [Fintype.card_fin] at he
  change i+1≤_
  rw [←he]
  exact (room (by omega : 5≤K) hn).1
end
end Entry
end BitRace.OrbitEnd.Feed.Port
