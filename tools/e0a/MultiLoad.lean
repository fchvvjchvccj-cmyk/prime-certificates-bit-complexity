import MultiClock
import tools.e3.PowerTable

/-! 给定固定帧列表，用两个直线写入段核算逐位装载。写入表取决于帧内容。 -/
namespace BitRace.OrbitEnd.Multi
open EF.Criterion Replay Sweep Feed LucasSweep Replay.Composite.ShapeTest.Power

variable {S : Type} (P : S → Cmd S) (q : S) (xs : Bits)

abbrev Prefix (xs : Bits) (S : Type) := Fin xs.length ⊕ S

def atPos (i : ℕ) (hi : i ≤ xs.length) : Prefix xs S :=
  if h : i=0 then .inr q else .inl ⟨i-1,by omega⟩

def writer (side : Bool) : Prefix xs S → Cmd (Prefix xs S)
  | .inl i =>
    let tail := atPos q xs i.val i.isLt.le
    if side then .putA xs[i] tail else .putB xs[i] tail
  | .inr s => mapped Sum.inr (P s)

variable {u a b : Bits} {tree : Replay.Tree}

theorem write (side : Bool)
    (run : Runs P q u (if side then xs else a) (if side then b else xs) tree)
    (i : ℕ) (hi : i≤xs.length) :
    Runs (writer P q xs side) (atPos q xs i hi) u
      (if side then xs.drop i else a) (if side then b else xs.drop i) (timed i tree) := by
  induction i with
  | zero =>
    simp only [atPos,↓reduceDIte,List.drop_zero]
    exact reroute _ Sum.inr (fun _ => rfl) run
  | succ i ih =>
    have t := ih (by omega)
    have eq : atPos q xs (i+1) hi = .inl ⟨i,hi⟩ := by simp [atPos]
    rw [eq,timed_succ]
    rw [List.drop_eq_getElem_cons (show i<xs.length from hi)] at t
    cases side
    · exact .putB (bit:=xs[i]) (q:=atPos q xs i (by omega)) rfl t
    · exact .putA (bit:=xs[i]) (q:=atPos q xs i (by omega)) rfl t

variable {K N n x y : ℕ} {ys : List ℕ} {rs : List Row} (d : Codec K)

def full (d : Codec K) (A B : Bits) :=
  writer (writer (machine d) (start K) A true) (atPos (start K) A A.length le_rfl) B false

def beginAt (K : ℕ) (A B : Bits) :=
  atPos (atPos (start K) A A.length le_rfl) B B.length le_rfl

theorem loadRun {A B : Bits} (r : Runs (machine d) (start K) u A B tree) :
    Runs (full d A B) (beginAt K A B) u [] [] (timed (B.length+A.length) tree) := by
  have first := write (machine d) (start K) A (a:=[]) (b:=B) true r A.length le_rfl
  simp only [List.drop_length,↓reduceIte] at first
  have second := write _ _ B (a:=[]) (b:=[]) false first B.length le_rfl
  simp only [List.drop_length,Bool.false_eq_true,↓reduceIte] at second
  rw [timed_add]
  exact second

theorem installed (hn : 0<N) (ho : Odd n) (room : 4*n≤(2^K)^N)
    (rep : List.Forall₂ (Represents n) rs (x::y::ys)) (u : Bits) :
    let A := stack (ready d N x n) []
    let B := stack (ready d N y n) (tape d N n [] ys)
    Runs (full d A B) (beginAt K A B) u [] []
      (timed (load K N (ys.length+1)+passes K N (ys.length+1)) (.halt (pass n rs))) := by
  have r := loadRun d (verify d u [] [] hn ho room rep)
  rw [Nat.add_comm _ (List.length (stack (ready d N x n) [])),loaded,←timed_add] at r
  exact r

theorem prepaid (hn : 0<N) (ho : Odd n) (room : 4*n≤(2^K)^N)
    (rep : List.Forall₂ (Represents n) rs (x::y::ys)) :
    let A := stack (ready d N x n) []
    let B := stack (ready d N y n) (tape d N n [] ys)
    ∃ k, ∃ j : Replay.Addr (Prefix B (Prefix A (Control K))) ≃ Fin (k+1),
      j (active (beginAt K A B))=0 ∧ ∀ u c t,
      loop (compile j (full d A B) false) false t 0 u c [] [] [] =
        if cost K N (ys.length+1) ≤ t then some (pass n rs && c.isEmpty,[]) else none := by
  intro A B
  obtain ⟨k,j,e⟩ := Replay.addresses (beginAt K A B)
  refine ⟨k,j,e,?_⟩
  intro u c t
  have r := ver j (installed d hn ho room rep u) c t
  rw [e] at r
  exact r

end BitRace.OrbitEnd.Multi
