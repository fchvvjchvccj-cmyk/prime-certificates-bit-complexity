import BitRace.Replay.SquareRate

/-! 把方幂判据的投影减半，三幂回验的最后一步只需平方与加减。允许合数环中的零因子。 -/

namespace BitRace.ShortOrder.SquarePart.EndSign
variable {n p a q k T v : ℕ} {x : ZMod n}

def sign (x : ZMod n) := x=1 ∨ x = -1
instance (x : ZMod n) : Decidable (sign x) := by unfold sign; infer_instance

def sixth (x : ZMod n) := sign x ∨ x^2+1=x ∨ x^2+1 = -x
instance (x : ZMod n) : Decidable (sixth x) := by unfold sixth; infer_instance

theorem sign.sq (h : sign x) : x^2=1 := by rcases h with rfl|rfl <;> norm_num
theorem sign_of_sq (hp : n.Prime) (h : x^2=1) : sign x := by
  let : Fact n.Prime := ⟨hp⟩
  exact sq_eq_one_iff.mp h

theorem sixth.cube (h : sixth x) : sign (x^3) := by
  rcases h with (rfl|rfl)|a|b
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)
  · right
    linear_combination (x+1)*a
  · left
    linear_combination (x-1)*b

theorem of_cube (hp : n.Prime) (g : sign (x^3)) : sixth x := by
  let : Fact n.Prime := ⟨hp⟩
  by_cases h : sign x
  · exact Or.inl h
  right
  rcases g with a|a
  · have hz : (x-1)*(x^2+1+x)=0 := by linear_combination a
    exact Or.inr (eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hz).resolve_left (fun e => h (Or.inl (sub_eq_zero.mp e)))))
  · have hz : (x+1)*(x^2+1-x)=0 := by linear_combination a
    exact Or.inl (sub_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (fun e => h (Or.inr (eq_neg_of_add_eq_zero_left e)))))

theorem odd_sign (odd : Odd T) (h : sign (x^T)) (ne : ¬ sign x) : x^2 ≠ 1 := by
  intro sq
  obtain ⟨j,rfl⟩ := odd
  rw [pow_succ, pow_mul,sq,one_pow,one_mul] at h
  exact ne h

theorem cofactor (ho : Odd n) (odd : Odd T) (eq : n-1=T^2*v) :
    v*T=(v/2*T)*2 := by
  have ev : Even v := by
    by_contra! h
    have g := (odd.pow (n:=2)).mul h
    rw [← eq] at g
    obtain ⟨j,hj⟩ := ho
    obtain ⟨i,hi⟩ := g
    omega
  obtain ⟨j,hj⟩ := ev
  rw [show v/2=j by omega,hj]
  ring

def left (v T : ℕ) := v/2*T

def check (n a T v : ℕ) :=
  let y := (a : ZMod n) ^ left v T
  if sign y then false else decide (sign (y^T))

theorem check_eq (h : Fits n q k v) (ho : Odd n) (odd : Odd q) :
    check n a (q^k) v = probe n a (q^k) v := by
  let y := (a : ZMod n) ^ left v (q^k)
  have eq : (a:ZMod n)^(v*q^k) = y^2 := by rw [cofactor ho (odd.pow) h.eq,pow_mul];rfl
  have comm : (y^2)^(q^k) = (y^(q^k))^2 := by
    generalize y = z
    rw [← pow_mul,← pow_mul,mul_comm 2]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    have g : ¬ sign y ∧ sign (y^(q^k)) := by
      simpa [check,y] using hit
    apply decide_eq_true
    rw [eq,comm]
    exact ⟨odd_sign odd.pow g.2 g.1, g.2.sq⟩
  · intro hit
    have hp := sound h.prime h.pos h.eq h.small hit
    have g : y^2≠1 ∧ (y^(q^k))^2=1 := by
      have m := of_decide_eq_true hit
      rw [eq,comm] at m
      exact m
    simpa [check,y] using (show ¬ sign y ∧ sign (y^(q^k)) from
      ⟨fun hy => g.1 hy.sq,sign_of_sq hp g.2⟩)

end BitRace.ShortOrder.SquarePart.EndSign
