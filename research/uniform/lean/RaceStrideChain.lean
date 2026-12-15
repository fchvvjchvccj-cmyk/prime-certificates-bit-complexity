import RaceStrideWrite

/-! 去掉最高位乘一。把块内 q 的幂拆成连续 q 次幂，使检查点间距与幂链选择解耦。 -/
namespace BitRace.PlusTrace.Turn.History
open Turn.Order Solo

variable {R : Type} [CommRing R]

def fast (x : R) (m : ℕ) : R :=
  if m=0 then 1 else if m=1 then x else
    let v := fast x (m/2)
    if m%2=0 then v*v else v*v*x
termination_by m
decreasing_by omega

theorem fast_eq (x : R) (m : ℕ) : fast x m=Strip.binary x m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [fast]
    split
    next h => rw [Strip.binary_eq,h,pow_zero]
    split
    next h => rw [Strip.binary_eq,h,pow_one]
    conv => rhs;rw [Strip.binary,ite_eq_right (by omega : m≠0)]
    rw [ih (m/2) (by omega)]

def power (q : ℕ) (x : R) : ℕ → R
  | 0 => x
  | d+1 => fast (power q x d) q

theorem power_eq (q : ℕ) (x : R) (d : ℕ) : power q x d=Strip.binary x (q^d) := by
  induction d with
  | zero => simp [power,Strip.binary_eq]
  | succ d ih => rw [power,fast_eq,ih,Strip.binary_eq,Strip.binary_eq,Strip.binary_eq,
      ←pow_mul,←pow_succ]

def startLog (q D : ℕ) (v : R) : ℕ → R × List R
  | 0 => (v,[])
  | l+1 =>
    let (x,L) := startLog q D v l
    (power q x D,x::L)

theorem start_eq (q D : ℕ) (v : R) (l : ℕ) : startLog q D v l=seed q D v l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [startLog,seed,ih,power_eq]

variable [DecidableEq R]

def walk (q D s : ℕ) (x : R) (L : List R) : Option (List R) :=
  if s≤D ∨ D=0 then
    if power q x s=1 then some (x::L) else none
  else
    let w := power q x D
    if w=1 then some (x::L) else walk q D (s-D) w (x::L)
termination_by s
decreasing_by omega

theorem walk_eq (q D s : ℕ) (x : R) (L : List R) : walk q D s x L=chase q D s x L := by
  induction s using Nat.strong_induction_on generalizing x L with
  | ind s ih =>
    rw [walk,chase]
    simp only [power_eq]
    split
    · rfl
    · split
      · rfl
      · exact ih _ (by omega) _ _

def history (n : ℕ) (c : Job) (D l a : ℕ) : Option (List (ZMod n)) :=
  if 0<a ∧ a<n ∧ Cover.rows c.H n=false then
    let t := startLog c.q D (fast (a:ZMod n) c.r) l
    if t.1=1 then none else walk c.q D c.s t.1 t.2
  else none

theorem history_eq (n : ℕ) (c : Job) (D l a : ℕ) :
    history n c D l a=collect n c D l a := by
  simp only [history,collect,fast_eq,start_eq,walk_eq]

def inspect (n q j D y : ℕ) : Bool :=
  if 1<n ∧ 1<q ∧ q<n ∧ j<n.size ∧ 0<D ∧ D≤n.size ∧ 0<y ∧ y<n then
    if q^(j+1) ∣ n-1 ∧ n<(q^(j+1))^3 then
      Strip.decideAll q && (if Cover.rows (q^(j+1)) n=false then
        let v := power q (y:ZMod n) j
        if v=1 then false else decide (power q v D=1)
      else false)
    else false
  else false

theorem inspect_eq (n q j D y : ℕ) : inspect n q j D y=Order.check n q j D y := by
  unfold inspect Order.check
  split
  next h =>
    have hn : 0<n := by omega
    simp only [Solo.test,dite_eq_left hn,Order.ticket,Job.E,Job.Q,Job.H,one_mul,power_eq,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2,true_and]
  · rfl

def extraMul (m : ℕ) : ℕ :=
  if m≤1 then 0 else extraMul (m/2)+m%2
termination_by m
decreasing_by omega

def operations (r q s : ℕ) :=
  (r.size-1+s*(q.size-1),extraMul r+s*extraMul q)

end BitRace.PlusTrace.Turn.History
