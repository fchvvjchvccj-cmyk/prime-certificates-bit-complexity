import MultiOrient

/-! 用小模数排除两个余因子商的短乘积。只检查整数等式的必要条件。 -/
namespace BitRace.OrbitEnd.Multi
open Credit Replay.Composite ShapeTest.Power

variable {b n F i y c s : ℕ} {L : List Packet}

def moduli : List ℕ := [8,5,7,11,13,17,19,23,29,37,47,61]
def fails (n i y m : ℕ) : Bool :=
  (List.range m).all fun r => decide ((4*i*r+1)*(y*r+1)%m ≠ n%m)
def clear (n c : ℕ) : Bool :=
  (List.range c).all fun j => (List.range ((c-1)/(j+1))).all fun k =>
    moduli.any (fails n (j+1) (k+1))

theorem survives (eq : n=(4*i*F+1)*(y*F+1)) (m : ℕ) (pos : 0 < m) :
    fails n i y m ≠ true := by
  intro h
  have ne := of_decide_eq_true (List.all_eq_true.mp h (F%m) (List.mem_range.mpr (Nat.mod_lt _ pos)))
  apply ne
  rw [eq]
  have e := Nat.mod_modEq F m
  exact ((e.mul_left (4*i)).add_right 1).mul ((e.mul_left y).add_right 1)

theorem excludes (h : clear n c=true) (ip : 0 < i) (yp : 0<y)
    (eq : n=(4*i*F+1)*(y*F+1)) : c ≤ i*y := by
  by_contra! lt
  have il := Nat.le_mul_of_pos_right i yp
  have u := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ip] at u
  have le : y ≤ (c-1)/i := (Nat.le_div_iff_mul_le ip).mpr (by rw [mul_comm];omega)
  have v := List.all_eq_true.mp u (y-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel yp] at v
  obtain ⟨m,hm,yes⟩ := List.any_eq_true.mp v
  exact survives eq m (by simp [moduli] at hm;omega) yes

theorem margin (big : 3≤b) (odd : Odd b) (base : Anchor (ones b) F)
    (ok : Good (ones b) 1 L) (cp : ∀ a ∈ L, F.Coprime a.h)
    (checked : clear (ones b) (2^s)=true) (bad : ¬(ones b).Prime) :
    total (seed F::L) + (s+2) < b := by
  have hn : 8≤2^b := Nat.pow_le_pow_right (by decide : 0<2) big
  obtain ⟨combined,low⟩ := collect (b:=b) (n:=ones b) (by unfold ones;omega)
    (by unfold ones;omega) base ok cp
  obtain ⟨i,y,ip,yp,e⟩ := shape big odd combined bad
  have t := excludes checked ip yp e
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add,pow_add]
  calc
    _ ≤ extend F L ^ 2 * (i*y*2^2) := Nat.mul_le_mul low (Nat.mul_le_mul_right _ t)
    _ ≤ ones b := by
      rw [e]
      exact le_trans (le_of_eq (by ring : extend F L ^ 2 * (i*y*2^2) =
        4*i*extend F L*(y*extend F L))) (Nat.mul_le_mul (by omega) (by omega))
    _ < 2^b := by unfold ones;omega

theorem lowThreshold (big : 3≤b) (odd : Odd b) (base : Anchor (ones b) F)
    (ok : Good (ones b) 1 L) (cp : ∀ a ∈ L, F.Coprime a.h)
    (checked : clear (ones b) (2^s)=true) (score : b ≤ total (seed F::L)+(s+2)) :
    (ones b).Prime := by
  by_contra bad
  exact score.not_gt (margin big odd base ok cp checked bad)

theorem jet : clear High.Jet.N (2^6)=true := by decide +kernel
theorem duo : clear High.Table.N (2^6)=true := by decide +kernel

end BitRace.OrbitEnd.Multi
