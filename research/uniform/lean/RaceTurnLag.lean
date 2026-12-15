import RaceTurnLink

/-! 取分块长度等于 j 时，只保留上一项和当前项即可直接取出证书。 -/
namespace BitRace.PlusTrace.Turn.Order
variable {R : Type} [CommRing R] [DecidableEq R]

def lag (q j s : ℕ) (v x : R) : Option R :=
  if s≤j ∨ j=0 then
    if Strip.binary x (q^s)=1 then some v else none
  else
    let w := Strip.binary x (q^j)
    if w=1 then some v else lag q j (s-j) x w
termination_by s
decreasing_by omega

theorem lag_eq (q j s : ℕ) (v x : R) (hx : x=v^(q^j)) :
    lag q j s v x=(scan q j s x).map (fun k => v^(q^k)) := by
  induction s using Nat.strong_induction_on generalizing v x with
  | ind s ih =>
    rw [lag,scan]
    split
    · split <;> simp
    next h =>
      dsimp only
      split
      · simp
      · rw [ih (s-j) (by omega) x _ (Strip.binary_eq _ _),Option.map_map]
        apply congrArg (fun f : ℕ → R => Option.map f _)
        funext k
        simp only [Function.comp_apply,hx,←pow_mul,←pow_add]

open Solo

def rolling (n : ℕ) (c : Job) (a : ℕ) : Option ℕ :=
  if hn : 0<n then
    letI : NeZero n := ⟨hn.ne'⟩
    if 0<a ∧ a<n ∧ Cover.rows c.H n=false then
      let v := Strip.binary (a:ZMod n) c.r
      let x := Strip.binary v (c.q^c.j)
      if x=1 then none else (lag c.q c.j c.s v x).map ZMod.val
    else none
  else none

theorem rolling_eq (n : ℕ) (c : Job) (a : ℕ) : rolling n c a=make n c c.j a := by
  unfold rolling make
  split
  · split
    · simp only [Strip.binary_eq]
      split
      · rfl
      · rw [lag_eq _ _ _ _ _ rfl,Option.map_map]
        simp only [Function.comp_def,recover_eq]
    · rfl
  · rfl

def generate (D n : ℕ) (z : Bits) : Option Bits :=
  match Order.select n with
  | some c =>
    if z.length=Step.width n then
      let a := Duo.read z+1
      let w := block D n
      (if w=c.j then rolling n c a else make n c w a).map (pack n.size)
    else none
  | none => if z.length=Step.width n then
    if Step.judge n (Duo.read z+1) then some z else none
    else none

theorem generate_eq (D n : ℕ) (z : Bits) : generate D n z=issue D n z := by
  unfold generate
  cases he : Order.select n with
  | none => simp only [issue,he]
  | some c =>
    simp only [issue,he,rolling_eq]
    by_cases h : block D n=c.j <;> simp [h]

end BitRace.PlusTrace.Turn.Order
