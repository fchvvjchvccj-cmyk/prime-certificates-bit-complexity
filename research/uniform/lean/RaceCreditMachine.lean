import RaceCreditMeter

/-! 固定 d 的扫描器只需要 d+4 个地址。两种退出都包含一次读空和一次停机。 -/
namespace BitRace.OrbitEnd.Credit

abbrev PC (d : ℕ) := Fin (d+2) ⊕ Bool
variable {d k : ℕ} (e : PC d → Fin (k+1))

def instr : PC d → Fin 8 × Bool × (Option Bool → Fin (k+1))
  | .inr b => (0,b,fun _ => e (.inr b))
  | .inl r =>
    if h : r.val≤1 then
      (6,false,fun v => e (if v.isNone then .inr true else .inl ⟨r.val+d,by omega⟩))
    else
      (4,false,fun v => e (match v with
        | none => .inr false
        | some x => .inl ⟨r.val-(1+x.toNat),by omega⟩))

theorem table (d : ℕ) : Nonempty (PC d ≃ Fin (d+3+1)) := by
  exact ⟨Fintype.equivFinOfCardEq (by simp [PC])⟩

def code (g : PC d ≃ Fin (d+3+1)) : Code (d+3) := fun i => instr g (g.symm i)

theorem fixed (g : PC d ≃ Fin (d+3+1)) (p : PC d) : code g (g p)=instr g p := by
  simp [code]

variable {C : Code k} (wire : ∀ p, C (e p)=instr e p)
include wire

theorem stop (x a b : Bits) (c answer : Bool) (t : ℕ) :
    loop C c t (e (.inr answer)) x [] a b [] =
      if 1≤t then some (answer,[]) else none := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [loop_step,ite_eq_left (by omega : 1≤t+1)]
    simp only [wire,instr]
    cases c <;> rfl

theorem readB {r : ℕ} (hr : r≤1) (x a b : Bits) (c : Bool) (t : ℕ) :
    loop C c (t+1) (e (.inl ⟨r,by omega⟩)) x [] a b [] =
      loop C c t (e (if b.head?.isNone then .inr true
        else .inl ⟨r+d,by omega⟩)) x [] a b.tail [] := by
  rw [loop_step]
  simp only [wire,instr,dite_eq_left hr]
  rfl

theorem readA {r : ℕ} (hr : 1<r) (hu : r<d+2) (x a b : Bits) (c : Bool) (t : ℕ) :
    loop C c (t+1) (e (.inl ⟨r,hu⟩)) x [] a b [] =
      loop C c t (e (match a.head? with
        | none => .inr false
        | some v => .inl ⟨r-(1+v.toNat),by omega⟩)) x [] a.tail b [] := by
  rw [loop_step]
  simp only [wire,instr,dite_eq_right (not_le.mpr hr)]
  rfl

theorem fuel (r : ℕ) (x a b : Bits) (c : Bool) (t : ℕ) (hu : r<d+2) :
    loop C c t (e (.inl ⟨r,hu⟩)) x [] a b [] =
      if clock d r a b≤t then some (result d r a b,[]) else none := by
  induction t generalizing r a b with
  | zero =>
    have := (duration d r a b).1
    rw [loop_zero,ite_eq_right (by omega : ¬clock d r a b≤0)]
  | succ t ih =>
    rw [clock.eq_def]
    by_cases h : r≤1
    · rw [ite_eq_left h,readB e wire h]
      cases b with
      | nil =>
        change loop C c t (e (.inr true)) x [] a [] [] =
          if 2≤t+1 then some (result d r a [],[]) else none
        have hr : result d r a [] = true := by
          apply decide_eq_true
          simp only [List.length_nil,zero_mul];omega
        rw [stop e wire,hr]
        simp only [Nat.succ_le_succ_iff]
      | cons u us =>
        change loop C c t (e (.inl ⟨r+d,by omega⟩)) x [] a us [] =
          if clock d (r+d) a us +1≤t+1 then some (result d r a (u::us),[]) else none
        simp only [ih,Nat.succ_le_succ_iff,takeB]
    · rw [ite_eq_right h,readA e wire (not_le.mp h)]
      cases a with
      | nil =>
        change loop C c t (e (.inr false)) x [] [] b [] =
          if 2≤t+1 then some (result d r [] b,[]) else none
        have hr : result d r [] b=false := by
          apply decide_eq_false
          simp only [value];omega
        rw [stop e wire,hr]
        simp only [Nat.succ_le_succ_iff]
      | cons u us =>
        change loop C c t (e (.inl ⟨r-(1+u.toNat),by omega⟩)) x [] us b [] =
          if clock d (r-(1+u.toNat)) us b +1≤t+1 then some (result d r (u::us) b,[]) else none
        simp only [ih,Nat.succ_le_succ_iff,takeA _ _ _ (not_le.mp h)]

end BitRace.OrbitEnd.Credit
