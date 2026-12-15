import RaceCreditPush

/-! 从已核验的内部记录直到停机，同时给出精确燃料和统一上界。 -/
namespace BitRace.OrbitEnd.Credit

def input (L : List Packet) (b : Bits) := source L ++ true::b
def time (d : ℕ) (L : List Packet) (b : Bits) :=
  clock d 1 (tape L) b + 1 + cost L

variable {d k n : ℕ} (e : State d ≃ Fin (k+1)) {L : List Packet}

theorem execute (x b : Bits) (c : Bool) (ok : ∀ v ∈ L, 1<v.h) (f : ℕ) :
    loop (program e) c (f+1+cost L) (loc e .start) x [] [] (input L b) [] =
      if clock d 1 (tape L) b ≤ f then some (decide (b.length*d≤total L),[]) else none := by
  rw [input,load e c x _ _ L ok,List.append_nil,loop_step]
  simp only [program,loc,Equiv.symm_apply_apply]
  change loop (program e) c f (scan e (.inl ⟨1,by omega⟩)) x [] (tape L) b [] = _
  rw [fuel (scan e) (wire e)]
  have h : 1+b.length*d≤value (tape L)+1 ↔ b.length*d≤total L := by rw [count];omega
  simp only [result,h]

theorem bounded (d : ℕ) (L : List Packet) (b : Bits) :
    time d L b ≤ cost L+(d+1)*b.length+3 := by
  have := (duration d 1 (tape L) b).2.2
  rw [Nat.succ_mul,mul_comm d]
  unfold time
  omega

theorem terminal (x b : Bits) (c : Bool) (hl : b.length=n.size)
    (two : 2≤n) (hd : 0<d) (valid : Good n d L) :
    let a := decide (n.size*d≤total L)
    let t := time d L b
    (a=true → n.Prime) ∧ t≤cost L+(d+1)*n.size+3 ∧
    loop (program e) c t (loc e .start) x [] [] (input L b) []=some (a,[]) ∧
    loop (program e) c (t-1) (loc e .start) x [] [] (input L b) []=none := by
  have ok : ∀ v ∈ L, 1<v.h := fun v hv => (valid.2 v hv).1.one_lt
  have ht := (duration d 1 (tape L) b).1
  refine ⟨fun ha => enough two hd valid (of_decide_eq_true ha),hl ▸ bounded d L b,?_,?_⟩
  · dsimp only [time]
    rw [execute e x b c ok,ite_eq_left le_rfl,hl]
  · dsimp only [time]
    rw [show clock d 1 (tape L) b+1+cost L-1=clock d 1 (tape L) b-1+1+cost L by omega,
      execute e x b c ok,ite_eq_right (by omega : ¬clock d 1 (tape L) b≤clock d 1 (tape L) b-1)]

theorem early (d r : ℕ) (a b tail : Bits) (h : r+b.length*d≤value a+1) :
    clock d r (a++tail) b=clock d r a b := by
  induction r,a,b using clock.induct d <;>
    rw [clock.eq_def,clock.eq_def d _ _ _] <;>
    simp_all only [ite_false,ite_true,List.cons_append,List.length_cons,Nat.succ_mul,value]
    <;> first | omega | congr 1; apply_assumption
  have hv : ∀ v : Bool, v.toNat≤1 := by intro v; cases v <;> decide
  grind

end BitRace.OrbitEnd.Credit
