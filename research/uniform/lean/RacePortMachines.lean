import RacePortCases

/-! 用同一对程序核算抽样、重试、验证和失败。覆盖的充要条件单列。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

def words : Finset Bits := {[false],[true]}

variable {k : ℕ} (j : Replay.Addr (Ctrl K N) ≃ Fin (k+1))

def unitPair : Machines where
  k := k
  h := k
  gen := compile j (code d N W A) true
  ver := compile j (code d N W A) false
  Z _ := words
  out n z := (verdict K N W A n z,z)
  g := bill K N W A
  ans n c := (verdict K N W A n c,[])
  v := bill K N W A

theorem coins : words.sum BitRace.weight=1 ∧ ∀ u ∈ words, ∀ v ∈ words, u <+: v → u=v := by
  constructor
  · norm_num [words,BitRace.weight]
  · simp only [words,Finset.mem_insert,Finset.mem_singleton]
    rintro u (rfl|rfl) v (rfl|rfl) <;> simp

theorem covered (n : ℕ) :
    ((unitPair d N W A j).ok n).Nonempty ↔ ∃ bit, ok K N W A n bit=true := by
  have h (z : Bits) : z ∈ (unitPair d N W A j).ok n ↔
      (z=[false] ∨ z=[true]) ∧ verdict K N W A n z=true := by
    rw [Machines.ok,Finset.mem_filter]
    change z ∈ words ∧ verdict K N W A n z=true ↔ _
    rw [words,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨(rfl|rfl),e⟩ := (h z).mp hz
    · exact ⟨false,by simpa [verdict] using e⟩
    · exact ⟨true,by simpa [verdict] using e⟩
  · rintro ⟨bit,e⟩
    exact ⟨[bit],(h _).mpr ⟨by cases bit <;> simp,by simp [verdict,e]⟩⟩

theorem outside (h : K*N<n.size) :
    (unitPair d N W A j).ok n=∅ ∧ ∀ c, (unitPair d N W A j).v n c≤K*N+4 := by
  constructor
  · rw [←Finset.not_nonempty_iff_eq_empty,covered]
    simp [ok,activeGate,not_le.mpr h]
  · intro c
    cases c <;> simp [unitPair,bill,clock,delay,activeGate,not_le.mpr h,min_eq_right h.le]

variable (hj : j (active (init K N))=0)
include hj

theorem generated (n : ℕ) (z : Bits) :
    let m := unitPair d N W A j
    z ∈ m.Z n →
      BitRace.run m.k m.gen true n z (m.g n z)=some (m.out n z) ∧
      BitRace.run m.k m.gen true n z (m.g n z-1)=none := by
  simp only [unitPair,words,Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl) <;>
    simp [genRun d N W A j hj,bill,verdict,clock]

theorem verified (n : ℕ) (c : Bits) :
    let m := unitPair d N W A j
    BitRace.run m.h m.ver false n c (m.v n c)=some (m.ans n c) ∧
    BitRace.run m.h m.ver false n c (m.v n c-1)=none ∧
    ((m.ans n c).1=true → n.Prime ∧ 0<c.length ∧ c.length≤BitRace.budget n.size) := by
  have pos : 0<bill K N W A n c := by cases c <;> simp [bill,clock]
  simp only [unitPair,verRun d N W A j hj,ite_eq_left le_rfl,ite_eq_right
    (by omega : ¬bill K N W A n c≤bill K N W A n c-1)]
  exact ⟨trivial,trivial,fun h => ⟨(sound h).1,(sound h).2.2⟩⟩

omit hj in
theorem linked (n : ℕ) :
    let m := unitPair d N W A j
    ∀ z ∈ m.ok n, let c := (m.out n z).2
      0<c.length ∧ c.length≤BitRace.budget n.size ∧ (m.ans n c).1=true := by
  intro m z hz
  have h : verdict K N W A n z=true := (Finset.mem_filter.mp hz).2
  exact ⟨(sound h).2.2.1,(sound h).2.2.2,h⟩

omit hj in
theorem retry (d₀ : Codec 32) {i : ℕ} (e : Replay.Addr (Ctrl 32 3) ≃ Fin (i+1)) :
    let m := unitPair d₀ 3 family selectRoot e
    m.ok Joint.exampleN={[true]} ∧ m.G Joint.exampleN=4593 ∧ m.ok 14299=∅ := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,_,e₇,_⟩ := casesPaid
  intro m
  have p : m.ok Joint.exampleN={[true]} := by
    ext z
    rw [Machines.ok,Finset.mem_filter,Finset.mem_singleton]
    change z ∈ words ∧ verdict 32 3 family selectRoot Joint.exampleN z=true ↔ _
    simp only [words,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,h⟩
      · simp [verdict,e₃] at h
      · rfl
    · rintro rfl; simp [verdict,e₁]
  refine ⟨p,?_,?_⟩
  · rw [Machines.G,p]
    norm_num [m,unitPair,words,BitRace.weight,bill,e₂,e₄]
  · rw [←Finset.not_nonempty_iff_eq_empty]
    unfold m
    rw [covered]
    simp [Bool.exists_bool,e₅,e₇]
end
end Entry
end BitRace.OrbitEnd.Feed.Port
