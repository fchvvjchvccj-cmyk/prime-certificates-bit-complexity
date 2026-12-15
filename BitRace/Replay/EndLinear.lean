import BitRace.Replay.EndLate

/-! 已知负三的平方根时只比较线性式。只在已知素数的反方向使用域上的二根性质。 -/

namespace BitRace.ShortOrder.SquarePart.EndSign
variable {n p a q k T v : ℕ} {x : ZMod n}


def line (z D : ZMod n) := z=D ∨ z= -D
instance (z D : ZMod n) : Decidable (line z D) := by unfold line;infer_instance

def fast (z D : ZMod n) := sign z ∨ line (2*z-1) D ∨ line (2*z+1) D
instance (z D : ZMod n) : Decidable (fast z D) := by unfold fast;infer_instance

variable {D : ZMod n}

theorem line.sq {z : ZMod n} (h : line z D) (hd : D^2= -3) : z^2= -3 := by
  rcases h with rfl|rfl <;> simp_all

theorem fast.six (s : fast x D) (ho : Odd n) (hd : D^2= -3) : sixth x := by
  have unit : IsUnit (4 : ZMod n) := by
    simpa using (ZMod.unitOfCoprime (2^2) ((Nat.coprime_two_left.mpr ho).pow_left 2)).isUnit
  rcases s with e|e|e
  · exact Or.inl e
  · right;left
    apply unit.mul_right_inj.mp
    linear_combination e.sq hd
  · right;right
    apply unit.mul_right_inj.mp
    linear_combination e.sq hd

theorem fast_of (hp : n.Prime) (hd : D^2= -3) (s : sixth x) : fast x D := by
  let : Fact n.Prime := ⟨hp⟩
  rcases s with e|e|e
  · exact Or.inl e
  · right;left
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination 4*e-hd
  · right;right
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination 4*e-hd

def simple (n a T v : ℕ) (D : ZMod n) :=
  let y := (a : ZMod n)^left v T
  if sign y then false else decide (fast (y^(T/3)) D)

theorem simple_eq (h : Fits n 3 k v) (ho : Odd n) (hd : D^2= -3) :
    simple n a (3^k) v D = probe n a (3^k) v := by
  have old := cube_eq (a:=a) h ho
  rw [← old]
  unfold simple cube
  dsimp only
  split
  · rfl
  next miss =>
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    refine ⟨fun t => t.six ho hd,fun t => fast_of ?_ hd t⟩
    apply sound h.prime h.pos h.eq h.small (a:=a)
    rw [← old]
    simp [cube,miss,t]

theorem supplied {u : ℕ} (hn : 1<n) (eq : n-1=T^2*(3*u^2)) :
    (↑(3*T*u):ZMod n)^2= -3 := by
  have e : n=T^2*(3*u^2)+1 := by omega
  have h : (T:ZMod n)^2*(3*(u:ZMod n)^2)+1=0 := by
    have l := congrArg (fun x : ℕ => (x:ZMod n)) e
    push_cast at l
    exact l.symm.trans (ZMod.natCast_self n)
  push_cast
  linear_combination 3*h

theorem for_square {u : ℕ} (h : Fits n 3 k (3*u^2)) (ho : Odd n) :
    simple n a (3^k) (3*u^2) (↑(3*3^k*u)) = probe n a (3^k) (3*u^2) :=
  simple_eq h ho (supplied h.pos h.eq)

end BitRace.ShortOrder.SquarePart.EndSign
