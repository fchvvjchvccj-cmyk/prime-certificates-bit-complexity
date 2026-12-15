import BitRace.Replay.Unrolled

/-! A finite control table for 1 → 2 → 3 → 6 → 12 → 13.
It calls the fixed roundtrip five times and then compares and restores.
The two exits enter the supplied continuation directly. -/
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay

variable {K : ℕ} {S : Type}

abbrev Board (K : ℕ) := (Fin 5 × (Setup K ⊕ Body K)) ⊕ Setup K

def op (i : Fin 5) := i.val == 1 || i.val == 4
def beginAt (K : ℕ) (i : Fin 5) : Board K ⊕ S := .inl (.inl (i, .inl (launch K)))
def finalAt (K : ℕ) : Board K ⊕ S := .inl (.inr (launch K))
def after (K : ℕ) (i : Fin 5) : Board K ⊕ S :=
  if h : i.val+1 < 5 then beginAt K ⟨i.val+1,h⟩ else finalAt K

def setupAt (i : Fin 5) : Setup K → Board K ⊕ S
  | .done _ => .inl (.inl (i,.inr (body K)))
  | q => .inl (.inl (i,.inl q))

def bodyAt (i : Fin 5) : Body K → Board K ⊕ S
  | .done q => if q.mark then after K i else .inl (.inl (i,.inr (body K)))
  | q => .inl (.inl (i,.inr q))

def cmpAt (go : Bool → S) : Setup K → Board K ⊕ S
  | .done eq => .inr (go eq)
  | q => .inl (.inr q)

def table (e : Lane K ≃ Column (width K)) (d : Ext K) (go : Bool → S)
    (next : S → Cmd (Board K ⊕ S)) : Board K ⊕ S → Cmd (Board K ⊕ S)
  | .inl (.inl (i,.inl q)) => command (act (setRule e d (op i))) (setupAt i) q
  | .inl (.inl (i,.inr q)) => command (extend d (Mont.rule e)) (bodyAt i) q
  | .inl (.inr q) => command (act (restore e d)) (cmpAt go) q
  | .inr s => next s

variable (e : Lane K ≃ Column (width K)) (d : Ext K) (go : Bool → S)
    (next : S → Cmd (Board K ⊕ S))

theorem action_step (i : Fin 5) :
    Step (table e d go next) e d (op i) (beginAt K i) (after K i) := by
  refine ⟨setupAt i,bodyAt i,rfl,?_,fun _ => rfl,?_,fun _ => rfl⟩
  · intro q h
    cases q with
    | done w => exact (h w rfl).elim
    | _ => rfl
  · intro q h
    cases q with
    | done w => exact (h w rfl).elim
    | _ => rfl

theorem chain :
    Path (table e d go next) e d [false,true,false,false,true] (beginAt K 0) (finalAt K) := by
  exact ⟨_,action_step e d go next 0, _,action_step e d go next 1,
    _,action_step e d go next 2, _,action_step e d go next 3, _,action_step e d go next 4,rfl⟩

theorem comparator :
    Connected (table e d go next) (act (restore e d)) (cmpAt go) := by
  intro q h
  cases q with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem finite [Fintype S] : Nonempty (Fintype (Board K ⊕ S)) := ⟨inferInstance⟩

end BitRace.Marked.MontGuard
