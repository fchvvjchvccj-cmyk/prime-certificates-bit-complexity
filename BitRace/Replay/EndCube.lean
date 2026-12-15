import BitRace.Replay.EndSign

/-! 从同一投影上做三次幂回验，最终三次幂用六次单位根判别。固定底数分流只有符号命中才回退。 -/

namespace BitRace.ShortOrder.SquarePart.EndSign
variable {n p a q k T v : ℕ} {x : ZMod n}

def cube (n a T v : ℕ) :=
  let y := (a : ZMod n)^left v T
  if sign y then false else decide (sixth (y^(T/3)))

theorem split (h : Fits n 3 k v) : 3 ∣ 3^k := by
  cases k with
  | zero =>
    have e := h.eq
    have s := h.small
    have := h.pos
    simp at e s
    omega
  | succ j => exact dvd_pow_self _ (Nat.succ_ne_zero j)

theorem cube_eq (h : Fits n 3 k v) (ho : Odd n) :
    cube n a (3^k) v = probe n a (3^k) v := by
  let y := (a : ZMod n)^left v (3^k)
  let z := y^(3^k/3)
  have eq : y^(3^k)=z^3 := by
    unfold z
    rw [← pow_mul y _ 3,Nat.div_mul_cancel (split h)]
  have old := check_eq (a:=a) h ho (by decide)
  rw [← old]
  change (if sign y then false else decide (sixth z)) =
    if sign y then false else decide (sign (y^(3^k)))
  split
  · rfl
  next ne =>
    rw [eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    refine ⟨sixth.cube,fun ha => ?_⟩
    apply of_cube _ ha
    apply sound h.prime h.pos h.eq h.small (a:=a)
    rw [← old]
    change (if sign y then false else decide (sign (y^(3^k)))) = true
    rw [ite_eq_right ne,eq,decide_eq_true ha]

inductive Verdict where
  | accept | reject | fallback
  deriving DecidableEq

instance : Fintype Verdict where
  elems := {.accept,.reject,.fallback}
  complete v := by cases v <;> simp

def route (n T v : ℕ) :=
  let y := (2 : ZMod n)^left v T
  if sign y then Verdict.fallback
  else if sixth (y^(T/3)) then .accept else .reject

theorem takes (h : Fits n 3 k v) (ho : Odd n) :
    route n (3^k) v = .accept ↔ probe n 2 (3^k) v = true := by
  rw [← cube_eq h ho]
  simp only [route,cube,Nat.cast_ofNat]
  split
  · simp
  · split <;> simp_all

theorem closed (h : Fits n 3 k v) (ho : Odd n) (stop : route n (3^k) v = .reject) :
    ¬ n.Prime := by
  intro hp
  have hn := h.pos
  have lt : 2<n := by
    obtain ⟨i,eq⟩ := ho
    omega
  let y := (2 : ZMod n)^left v (3^k)
  have ne : ¬ sign y := by
    intro e
    change (if sign y then Verdict.fallback else _) = _ at stop
    rw [ite_eq_left e] at stop
    contradiction
  have pow : (2:ZMod n)^(v*3^k)≠1 := by
    rw [cofactor ho (by exact Odd.pow (by decide : Odd (3:ℕ))) h.eq,pow_mul]
    exact fun u => ne (sign_of_sq hp u)
  have yes := (takes h ho).mpr
    ((iff_prime h.prime h.pos h.eq h.small (by decide : 0<2) lt).mpr ⟨hp,by simpa using pow⟩)
  rw [yes] at stop
  contradiction

def withTwo (n a T v : ℕ) :=
  match route n T v with
  | .accept => true
  | .reject => false
  | .fallback => cube n a T v

theorem together (h : Fits n 3 k v) (ho : Odd n) :
    withTwo n a (3^k) v = true ↔ probe n 2 (3^k) v = true ∨ probe n a (3^k) v = true := by
  rw [← takes h ho]
  unfold withTwo
  cases r : route n (3^k) v with
  | accept => simp
  | reject =>
    have ne := closed h ho r
    have no : probe n a (3^k) v ≠ true := fun t => ne (sound h.prime h.pos h.eq h.small t)
    simp [no]
  | fallback => simp [cube_eq h ho]

end BitRace.ShortOrder.SquarePart.EndSign
