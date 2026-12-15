import BitRace.Replay.Composite.Discriminant

/-! 把算术前缀接到任意重放后端。后端可继续读证书，前缀不消费证书。
    退出时直接执行下一条真实指令，保留任意整数带后缀。 -/
namespace BitRace.Replay.Composite.Affine

open Columns
noncomputable section

variable {T J S V : Type} (A : Op T J S)

def extend (V : Type) : Op T J (S ⊕ V) where
  lin s := Sum.elim A.lin (fun _ _ _ => 0) s
  bias s := Sum.elim A.bias (fun _ _ => 0) s
  split s x y i := by
    cases s with
    | inl s => exact A.split s x y i
    | inr v => simp
  next s h := Sum.elim (fun q => (A.next q h).map Sum.inl) (fun _ => none) s

variable {A} {n k : ℕ} {s v : S} {x y : Vec T} {u : Option S}

theorem Step.extendTo (h : Step A n s x u y) (V : Type) :
    Step (extend A V) n (.inl s) x (u.map Sum.inl) y :=
  ⟨h.fits,congrArg (Option.map Sum.inl) h.go,h.out⟩

theorem Path.extendTo (p : Path A n s x k v y) (V : Type) :
    Path (extend A V) n (.inl s) x k (.inl v) y := by
  induction p with
  | refl => exact .refl _ _
  | cons h _ ih => exact .cons (h.extendTo V) ih

variable [Fintype T] [Fintype J] [Fintype S] [Fintype V]

abbrev State (A : Op T J S) (V : Type) [Fintype V] := PC (Ctrl (extend A V)) (Fintype.card T)

def port (A : Op T J S) (v : V) : State A V :=
  .done (beginAt (extend A V) (.inr v))

def jumpTo (A : Op T J S) : Cmd V → Cmd (State A V)
  | .halt ok => .halt ok
  | .read j => .read (fun d => port A (j d))
  | .toss j => .toss (fun d => port A (j d))
  | .putA w q => .putA w (port A q)
  | .putB w q => .putB w (port A q)
  | .getA j => .getA (fun d => port A (j d))
  | .getB j => .getB (fun d => port A (j d))

def transfer (A : Op T J S) (K : V → Cmd V) (dest : S → Cmd V)
    (c : Ctrl (extend A V)) : Cmd (State A V) :=
  jumpTo A (Sum.elim dest K c.1)

def control (A : Op T J S) (K : V → Cmd V) (dest : S → Cmd V) : State A V → Cmd (State A V) :=
  let E := extend A V
  table (rule E) (resume (rule E) (branch E) (transfer A K dest))

def entry (A : Op T J S) (V : Type) [Fintype V] (s : S) : State A V :=
  start false (beginAt (extend A V) (.inl s))

theorem lift (A : Op T J S) (dest : S → Cmd V) {K : V → Cmd V} {q : V}
    {t : Tree} {tape a b : Bits} (h : Runs K q tape a b t) :
    Runs (control A K dest) (port A q) tape a b t := by
  have eq (q : V) : control A K dest (port A q) = jumpTo A (K q) := rfl
  induction h with
  | halt h => exact .halt (by rw [eq,h]; rfl)
  | read h _ ih => exact .read (by rw [eq,h]; rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [eq,h]; rfl) ih il
  | putA h _ ih => exact .putA (by rw [eq,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [eq,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [eq,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [eq,h]; rfl) ih

theorem Path.dispatch (hw : 0 < Fintype.card T) (p : Path A n s x k v y)
    {a : Vec T} (h : Step A n v y none a) {K : V → Cmd V} (dest : S → Cmd V)
    {t : Tree} {tape : Bits}
    (next : (dest v = .halt false ∧ t = .halt false) ∨
      ∃ q, dest v = K q ∧ Runs K q tape (pack (rows n a)) [] t) :
    Runs (control A K dest) (entry A V s) tape (pack (rows n x)) []
      (pad ((k+1)*(4*Fintype.card T*n+2)) t) := by
  obtain ⟨c,hc,hv,ht⟩ := (p.extendTo V).series (h.extendTo V)
  have eq : control A K dest (.done c) = jumpTo A (dest v) := by
    unfold control
    rw [table,resume,hc]
    simp [transfer,hv]
  have tail : Runs (control A K dest) (.done c) tape (pack (rows n a)) [] t := by
    rcases next with ⟨hd,rfl⟩ | ⟨q,hd,hq⟩
    · exact .halt (by rw [eq,hd]; rfl)
    · exact same_cmd (s' := port A q) (eq.trans (congrArg (jumpTo A) hd)) (lift A dest hq)
  have he := series_runs (exit := transfer A K dest) hw ht tail
  rw [rows_len] at he
  exact he

end
end BitRace.Replay.Composite.Affine

namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine Columns
noncomputable section

variable {B : ℕ} [NeZero B] {V : Type} [Fintype V] {n f u k : ℕ}

theorem card_reg : Fintype.card Reg = 8 := by decide

def stack (n f u : ℕ) : Bits := pack (rows n (input f u))

def target (B : ℕ) (K : V → Cmd V) (q : V) : Phase B → Cmd V
  | .clear false => K q
  | _ => .halt false

abbrev Machine (B : ℕ) [NeZero B] (V : Type) [Fintype V] := State (program B) V

def runTable (B : ℕ) [NeZero B] (K : V → Cmd V) (q : V) :=
  control (program B) K (target B K q)

def ticks (n k f u : ℕ) := trips k f u * (32*n+2)

theorem compiled (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^n)
    (h : Valid n f u) {K : V → Cmd V} {q : V} {tape : Bits} {t : Tree}
    (back : ¬ Hit f u 0 → Runs K q tape (stack n f u) [] t) :
    Runs (runTable B K q) (entry (program B) V .init) tape (stack n f u) []
      (pad (ticks n k f u) (if result f u then .halt false else t)) := by
  obtain ⟨x,hp,hc⟩ := upto_clear hb hk he h
  have hw : 0 < Fintype.card Reg := by rw [card_reg]; decide
  have ht : 1 ≤ trips k f u := by unfold trips; split <;> omega
  rw [ticks,show 32*n+2 = 4*Fintype.card Reg*n+2 by rw [card_reg],
    ← Nat.sub_add_cancel ht]
  apply hp.dispatch hw hc (target B K q)
  by_cases hit : result f u = true
  · left; rw [hit]; exact ⟨rfl,rfl⟩
  · right
    have hm : ¬ Hit f u 0 := mt Digits.test_iff.mpr hit
    rw [ite_eq_right hit,Bool.eq_false_iff.mpr hit]
    exact ⟨q,rfl,back hm⟩

end
end BitRace.Replay.Composite.Radix
