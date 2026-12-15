import tools.e3.JetRun

/-! 先验证位长；仅素数位长需要进行双轨筛。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (left right mode gap rows row_length stack_length xval yval saved count_eq countTime prepared Load loader pair hit low locate)
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Loop (S : Type) := Load ⊕ Core (Unit ⊕ S)

def loop (J : Ternary.Tail S) : Loop S → Cmd (Loop S) :=
  loader (enter (.init true)) (Frame.mirror
    (core (Ternary.choose J.q) (Frame.mirror (Ternary.forward J.P))))

def price (b j : ℕ) := countTime b+23 + (spend b 0 j + (7*width b+2))

theorem loop_run (J : Ternary.Tail S) (h : 1 < b) :
    ∃ j, Finish b j ∧ Runs (loop J) (.inl .init) [] (List.replicate b true) []
        (timed (price b j) (Ternary.outcome J (ones b) (hit b j))) := by
  obtain ⟨j,ok,_,r⟩ := batch (L:=Frame.mirror (Ternary.forward J.P)) (Ternary.choose J.q)
    h (rounds b-1) 0 0 0 0 (by unfold rounds;split <;> omega) (by intro i lo le;omega)
  refine ⟨j,ok,?_⟩
  rw [price,timed_add]
  apply prepared
  apply Frame.swapped
  rw [timed_add]
  rw [zero_mul] at r
  rw [show advance b 0=true by simp [advance],show progress b 0=b.size by unfold progress;split <;> simp] at r
  apply r
  have len : (work b j).length+1=7*width b+2 := by rw [work,mem,state,stack_length]
  rw [← len]
  apply clearing
  apply Frame.swapped
  cases eq : hit b j
  · have done := ok.2.2.1.resolve_left (by simp [eq])
    rw [saved,ite_eq_left done]
    have big := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
    have a := Ternary.keep (J.run (ones b) (odd_ones (by omega)) (by omega))
    rw [all_bits,List.reverse_replicate] at a
    exact a
  · exact .halt rfl

abbrev Trial (S : Type) := LengthGate.Trial (Loop S)
def test (J : Ternary.Tail S) : Trial S → Cmd (Trial S) :=
  LengthGate.setup (LengthGate.enter (.inl LengthGate.boot)) (Frame.mirror
    (LengthGate.engine (Ternary.choose (.inl .init)) (Frame.mirror (Ternary.forward (loop J)))))

def refuses (b : ℕ) := ¬b.Prime ∨ detects b

def invoice (b t : ℕ) :=
  ∃ y i j, LengthGate.valid b y i ∧ j ≤ b*(b.size+2) ∧
    (if y then t = LengthGate.price b i j
     else ∃ k, Finish b k ∧ t = LengthGate.price b i j + price b k)

theorem tested (J : Ternary.Tail S) (h : 1 < b) :
    ∃ y t, (y=true ↔ refuses b) ∧ invoice b t ∧ Runs (test J) (.inl .count) []
      (ones b).bits.reverse [] (timed t (Ternary.outcome J (ones b) y)) := by
  obtain ⟨y,i,j,p,ok,le⟩ := LengthGate.bounded h
  rw [all_bits,List.reverse_replicate]
  cases y
  · have hp : b.Prime := by by_contra no;exact Bool.false_ne_true (ok.2.1.mpr no)
    obtain ⟨k,good,r⟩ := loop_run J h
    refine ⟨hit b k,LengthGate.price b i j+price b k,by simp [refuses,hp,finish_iff good],
      ⟨false,i,j,ok,le,by exact ⟨k,good,rfl⟩⟩,?_⟩
    rw [timed_add,LengthGate.price,timed_add]
    apply LengthGate.prepared
    apply Frame.swapped
    apply LengthGate.execute _ p (Nat.size_le.mp le_rfl)
    apply Frame.swapped
    rw [ok.2.2 rfl]
    exact Ternary.keep r
  · refine ⟨true,LengthGate.price b i j,iff_of_true rfl (.inl (ok.2.1.mp rfl)),
      ⟨true,i,j,ok,le,rfl⟩,?_⟩
    rw [LengthGate.price,timed_add]
    apply LengthGate.prepared
    apply Frame.swapped
    apply LengthGate.execute _ p (Nat.size_le.mp le_rfl)
    apply Frame.swapped
    exact .halt rfl

end BitRace.Replay.Composite.JetGate
