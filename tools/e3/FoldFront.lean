import tools.e3.QuartWire
import BitRace.Replay.Composite.Columns
namespace BitRace.Replay.Composite.Fold
open Third Columns
variable {Q : Type}

abbrev Acc := Test 3025
abbrev State (Q : Type) := Acc ⊕ ((Bool × Acc) ⊕ (Unit ⊕ Q))
def rd (s : Acc) : State Q := .inl s
def out : State Q := .inr (.inr (.inl ()))
def next (q : Q) : State Q := .inr (.inr (.inr q))
def cut (v : ZMod 3025) : Prop := 25 ∣ v.val ∨ 121 ∣ v.val
instance (v : ZMod 3025) : Decidable (cut v) := by unfold cut;infer_instance

def program (K : Q → Cmd Q) (q : Q) : State Q → Cmd (State Q)
  | .inl s => .read fun
    | none => if cut s.1 then out else next q
    | some w => .inr (.inl (w,advance s w))
  | .inr (.inl (w,s)) => .putA w (rd s)
  | .inr (.inr (.inl _)) => .halt false
  | .inr (.inr (.inr a)) => mapCmd next (K a)

theorem route (n : ℕ) : cut (n:ZMod 3025) ↔ 25 ∣ n ∨ 121 ∣ n := by
  rw [cut,ZMod.val_natCast]
  omega

variable (K : Q → Cmd Q) (q : Q)

theorem load (x a : Bits) (s : Acc) (t : Tree)
    (endRun : Runs (program K q) (if cut (evalAt s (Frame.val x)) then out else next q)
      [] (x.reverse++a) [] t) :
    Runs (program K q) (rd s) x a [] (pad (2*x.length+1) t) := by
  induction x generalizing a s with
  | nil =>
    simp [evalAt,show Frame.val []=0 by rfl] at endRun
    exact .read (by rfl) endRun
  | cons w l ih =>
    have h : evalAt s (Frame.val (w::l))=evalAt (advance s w) (Frame.val l) := by
      rw [Frame.val_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      simp only [evalAt,advance]
      ring
    rw [h,List.reverse_cons,List.append_assoc,List.singleton_append] at endRun
    have e := ih (w::a) (advance s w) endRun
    rw [show 2*(w::l).length+1=2*l.length+1+1+1 by simp;omega,
        pad,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact .read rfl (.putA rfl e)

theorem handoff (n : ℕ) (ok : ¬(25 ∣ n ∨ 121 ∣ n)) {t : Tree}
    (h : Runs K q [] n.bits.reverse [] t) :
    Runs (program K q) (rd (0,1)) n.bits [] [] (pad (2*n.size+1) t) := by
  have s := load K q n.bits [] (0,1) t
  simp only [Frame.decode_bits,evalAt,one_mul,zero_add,route,ite_eq_right ok,List.append_nil,
    show n.bits.length=n.size from Nat.size_eq_bits_len n] at s
  exact s (embed next (fun _ => rfl) h)

theorem reject [Fintype Q] : ∃ k : ℕ, ∃ e : Addr (State Q) ≃ Fin (k+1),
    e (active (rd (0,1)))=0 ∧ ∀ n : ℕ, 25 ∣ n ∨ 121 ∣ n → ∀ c u,
      BitRace.run k (compile e (program K q) false) false n c u =
        if 2*n.size+3 ≤ u then some (false,[]) else none := by
  obtain ⟨k,e,h⟩ := addresses (rd (Q:=Q) (0,1))
  refine ⟨k,e,h,?_⟩
  intro n dv c u
  have s := load K q n.bits [] (0,1) (.halt false)
  simp only [Frame.decode_bits,evalAt,one_mul,zero_add,route,ite_eq_left dv,List.append_nil,
    show n.bits.length=n.size from Nat.size_eq_bits_len n] at s
  have a := s (.halt rfl)
  have accept (j : ℕ) : (pad j (.halt false)).accept c=false := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pad,Function.iterate_succ_apply',Tree.accept];exact ih
  rw [run_eq_loop,← h,a.ver e,time,accept,Tree.time,show 1+(2*n.size+1)+1=2*n.size+3 by omega]
theorem generator {k : ℕ} (e : Addr (State Q) ≃ Fin (k+1))
    (h : e (active (rd (0,1)))=0) (n : ℕ) (dv : 25 ∣ n ∨ 121 ∣ n) (u : ℕ) :
    BitRace.run k (compile e (program K q) true) true n [] u =
        if 2*n.size+2 ≤ u then some (false,[]) else none := by
  have s := load K q n.bits [] (0,1) (.halt false)
  simp only [Frame.decode_bits,evalAt,one_mul,zero_add,route,ite_eq_left dv,List.append_nil,
    show n.bits.length=n.size from Nat.size_eq_bits_len n] at s
  have a := s (.halt rfl)
  have checks (j : ℕ) : [] ∈ (pad j (.halt false)).leaves ∧
      (pad j (.halt false)).accept []=false := by
    induction j with
    | zero => simp [pad,Tree.leaves,Tree.accept]
    | succ j ih => rw [pad,Function.iterate_succ_apply',Tree.accept,Tree.leaves];exact ih
  rw [run_eq_loop,← h,a.gen e (checks _).1,time,(checks _).2,Tree.time,
    List.length_nil,show 1+(2*n.size+1)+0=2*n.size+2 by omega]
  rfl
end BitRace.Replay.Composite.Fold
