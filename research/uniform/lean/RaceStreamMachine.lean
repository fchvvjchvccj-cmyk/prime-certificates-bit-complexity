import RaceStreamCarry

/-! 两栈低位在顶且等长。入口前的计算和装载单独收费。 -/
namespace BitRace.OrbitEnd
open PlusTrace

abbrev Addr (m r : ℕ) := (Reg m r × Option Bool) ⊕ Bool

variable {m r k : ℕ} [NeZero m]

def entry (u : Reg m r) : Addr m r := .inl (u,none)

def code (e : Addr m r ≃ Fin (k+1)) : Code k := fun pc =>
  match e.symm pc with
  | .inl (u,none) => (4,false,fun v => e (match v with
    | none => .inr (decideAt u 0 0)
    | some d => .inl (u,some d)))
  | .inl (u,some d) => (6,false,fun v => e (match v with
    | none => .inr false
    | some b => entry (tick u d b)))
  | .inr b => (0,b,fun _ => pc)

theorem table (m r : ℕ) [NeZero m] : ∃ k, Nonempty (Addr m r ≃ Fin (k+1)) := by
  have h : 0<Fintype.card (Addr m r) := Fintype.card_pos_iff.mpr ⟨.inr true⟩
  exact ⟨Fintype.card (Addr m r)-1,⟨Fintype.equivFinOfCardEq (by omega)⟩⟩

variable (e : Addr m r ≃ Fin (k+1))

theorem pair (u : Reg m r) (d b : Bool) (x a w : Bits) (c : Bool) (t : ℕ) :
    loop (code e) c (t+2) (e (entry u)) x [] (d::a) (b::w) [] =
    loop (code e) c t (e (entry (tick u d b))) x [] a w [] := by
  rw [loop_step]
  simp only [code,entry,Equiv.symm_apply_apply,List.head?_cons,List.tail_cons]
  change loop (code e) c (t+1) (e (.inl (u,some d))) x [] a (b::w) [] = _
  rw [loop_step]
  simp only [code,entry,Equiv.symm_apply_apply,List.head?_cons,List.tail_cons]
  rfl

theorem fuel (u : Reg m r) (x a w : Bits) (hl : w.length=a.length) (c : Bool) :
    loop (code e) c (2*a.length+2) (e (entry u)) x [] a w [] =
      some (decideAt u (Duo.read a) (Duo.read w),[]) ∧
    loop (code e) c (2*a.length+1) (e (entry u)) x [] a w [] = none := by
  induction a generalizing w u with
  | nil =>
    have hw : w=[] := List.length_eq_zero_iff.mp hl
    subst w
    change loop (code e) c (1+1) _ x [] [] [] []=_ ∧ loop (code e) c (0+1) _ x [] [] [] []=_
    rw [loop_step,loop_step (code e) c 0]
    simp only [code,entry,Equiv.symm_apply_apply,List.head?_nil,List.tail_nil]
    change loop (code e) c (0+1) (e (.inr (decideAt u 0 0))) x [] [] [] [] = _ ∧
      loop (code e) c 0 _ x [] [] [] [] = _
    rw [loop_step]
    simp only [code,Equiv.symm_apply_apply,Duo.read]
    cases c <;> exact ⟨rfl,rfl⟩
  | cons d a ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [List.length_cons,show 2*(a.length+1)+2=2*a.length+2+2 by omega,
        show 2*(a.length+1)+1=2*a.length+1+2 by omega,pair,pair,Duo.read,Duo.read,←shift]
      exact ih _ w hl

theorem terminalTime (x a w : Bits) (hl : w.length=a.length) (c : Bool) :
    loop (code e) c (2*a.length+2) (e (entry (initial m r))) x [] a w [] =
      some (pass m r (Duo.read a) (Duo.read w),[]) ∧
    loop (code e) c (2*a.length+1) (e (entry (initial m r))) x [] a w [] = none := by
  rw [←beginAt]
  exact fuel e _ x a w hl c

end BitRace.OrbitEnd
