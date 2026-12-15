import tools.e3.StrideRuns

/-! 低位在前。最低的一位 1 省略，之后每个真实输入位恰占一列。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def raw : List ℕ → ℕ
  | [] => 1
  | g::gs => 2^(g+1)*raw gs+1

def seedRows (gs : List ℕ) : Rows := gs.map (fun g => (List.replicate g true,true))
def feed (n : ℕ) := n.bits.tail.map (fun b => col b true)

theorem parse (hn : Odd n) : ∃ gs, n = raw gs := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := hn
    by_cases eq : m=0
    · exact ⟨[],by rw [eq];rfl⟩
    obtain ⟨k,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd eq
    have le : w ≤ m := e ▸ Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨xs,rfl⟩ := ih w (by omega) odd
    exact ⟨k::xs,by rw [raw,e,pow_succ];ring⟩

theorem leading (g : ℕ) (hn : 0 < n) :
    (2^g*n).bits = List.replicate g false ++ n.bits := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ',mul_assoc,Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]
    rfl

theorem binary (gs : List ℕ) :
    0 < raw gs ∧ (raw gs).bits = true :: (gs.flatMap (fun g => List.replicate g false ++ [true])) := by
  induction gs with
  | nil => exact ⟨by decide,rfl⟩
  | cons g gs ih =>
    rw [raw,pow_succ',mul_assoc,Nat.bit1_bits,leading g ih.1,ih.2,List.flatMap_cons,List.append_assoc]
    exact ⟨by omega,rfl⟩

theorem rows_eq (gs : List ℕ) :
    tape (seedRows gs) = feed (raw gs) ∧ erase (tape (seedRows gs)) = feed (raw gs) ∧
    lens (seedRows gs) = gs ∧ marks (seedRows gs) = gs.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons g gs ih =>
    have ext : feed (raw (g::gs)) =
        List.replicate g (col false true) ++ [col true true] ++ feed (raw gs) := by
      simp [feed,(binary _).2]
    have eq : tape (seedRows (g::gs)) =
        List.replicate g (col false true) ++ [col true true] ++ tape (seedRows gs) := by
      simp [tape,data,seedRows]
    rw [ext,eq]
    refine ⟨by rw [ih.1],?_,?_,?_⟩
    · rw [← ih.2.1]
      simp [erase,col]
    · have a := ih.2.2.1
      simp only [lens,seedRows,List.map_cons] at a ⊢
      rw [a];simp [weigh]
    · have a := ih.2.2.2
      simp only [marks,seedRows,weigh,List.map_cons] at a ⊢
      simp at a ⊢
      exact a

theorem rep_eq (g t : ℕ) : raw (List.replicate t g) = rep (g+1) (t+1) := by
  induction t with
  | zero => simp [rep,raw]
  | succ t ih =>
    rw [List.replicate_succ,raw,ih]
    unfold rep
    rw [geom_sum_succ (n:=t+1)]

theorem hit_of_valid (v : valid false gs gs.length) :
    ∃ h r, 2 ≤ h ∧ h < r ∧ raw gs = rep h r := by
  obtain ⟨g,pos,eq,gt⟩ := v
  have all : gs = List.replicate gs.length g := by
    clear gt
    induction gs with
    | nil => rfl
    | cons a l ih =>
      rw [List.length_cons,List.replicate_succ,eq a (by simp)]
      exact congrArg _ (ih (fun k hk => eq k (by simp [hk])))
  simp [greater] at gt
  exact ⟨g+1,gs.length+1,by omega,by omega,by rw [← rep_eq,← all]⟩

end BitRace.Replay.Composite.Stride
