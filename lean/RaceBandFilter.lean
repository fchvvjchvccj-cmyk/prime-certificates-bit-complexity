import RaceRouteReplay

/-! 按乘积模三筛选。正号表示 n+1 分支，负号表示 n-1 分支。 -/
namespace BitRace.PlusTrace.Band

def keep (plusSide : Bool) (n F P : ℕ) : Bool :=
  let c := if plusSide then 2 else 1
  decide (F%3=0 ∨ n%3=0 ∨ P%3=0 ∨ (n%3=c ∧ P%3=c))

theorem keepPlus {n F x y : ℕ} (hy : 1 ≤ F*y) (eq : n=(F*x+1)*(F*y-1)) :
    keep true n F (x*y) = true := by
  let f := F%3
  let a := x%3
  let b := y%3
  have ha : (F*x+1)%3=(f*a+1)%3 := by rw [Nat.add_mod,Nat.mul_mod];symm;exact Nat.add_mod _ _ _
  have hb : (F*y-1)%3=(f*b+2)%3 := by
    have h : F*y%3=(f*b)%3 := Nat.mul_mod _ _ _
    omega
  have hn : n%3=(((f*a+1)%3)*((f*b+2)%3))%3 := by rw [eq,Nat.mul_mod,ha,hb]
  have h : ∀ i j k : Fin 3, keep true ((i.val*j.val+1)%3*((i.val*k.val+2)%3)) i.val (j.val*k.val) = true := by decide
  have ht := h ⟨f,Nat.mod_lt _ (by decide)⟩ ⟨a,Nat.mod_lt _ (by decide)⟩ ⟨b,Nat.mod_lt _ (by decide)⟩
  unfold keep at *
  rw [hn,Nat.mul_mod x y]
  simpa [a,b,f] using ht

theorem keepMinus {n F x y : ℕ} (eq : n=(F*x+1)*(F*y+1)) :
    keep false n F (x*y) = true := by
  let f := F%3
  let a := x%3
  let b := y%3
  have ha : (F*x+1)%3=(f*a+1)%3 := by rw [Nat.add_mod,Nat.mul_mod];symm;exact Nat.add_mod _ _ _
  have hb : (F*y+1)%3=(f*b+1)%3 := by rw [Nat.add_mod,Nat.mul_mod];symm;exact Nat.add_mod _ _ _
  have hn : n%3=(((f*a+1)%3)*((f*b+1)%3))%3 := by rw [eq,Nat.mul_mod,ha,hb]
  have h : ∀ i j k : Fin 3, keep false ((i.val*j.val+1)%3*((i.val*k.val+1)%3)) i.val (j.val*k.val) = true := by decide
  have ht := h ⟨f,Nat.mod_lt _ (by decide)⟩ ⟨a,Nat.mod_lt _ (by decide)⟩ ⟨b,Nat.mod_lt _ (by decide)⟩
  unfold keep at *
  rw [hn,Nat.mul_mod x y]
  simpa [a,b,f] using ht

end BitRace.PlusTrace.Band
