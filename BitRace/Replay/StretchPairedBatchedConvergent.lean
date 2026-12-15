import BitRace.Replay.StretchPairedRootIsolation

/-!
The true EF65 Euclidean rows, in batches.  One batch reads bounded
leading intervals, applies a signed two by two transfer to the original
words, and uses at most three ordinary divisions if a boundary was met.
Positive-sum equations keep the lifted signs independent of Nat truncation.

The abstract debit below counts batches, exact quotients and full base
digits beyond the first. It is not a BitRace.Replay.Runs proof.
Neither a Code table, an order oracle nor a full E/F clock is assumed.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedConvergent

open Convergent Cubic

variable {A R D z w n C T k x y a r t d : ℕ}
variable {o s u v : Pair} {W : ZMod n}

def Ended (D : ℕ) (s : Pair) := s.r = 0 ∨ D < (advance s).q

inductive Path (D : ℕ) : Pair → Pair → Prop where
  | same (s : Pair) : Path D s s
  | cons {s t : Pair} (live : 0 < s.r) (ok : (advance s).q ≤ D)
      (tail : Path D (advance s) t) : Path D s t

theorem Path.append (left : Path D o s) (right : Path D s u) : Path D o u := by
  induction left with
  | same => exact right
  | cons hr ok _ ih => exact .cons hr ok (ih right)

def words (c : Choice) := (c.q, c.u, c.e, c.f)

theorem Path.agrees (walk : Path D s u) (h : Valid A R D s) (done : Ended D u)
    (fuel : ℕ) (enough : mass s.a s.r < fuel) :
    words (Convergent.run D fuel s) = words (emit u 0) := by
  induction walk generalizing fuel with
  | same s =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Convergent.run]
      rcases done with e|e
      · rw [ite_eq_left e]; rfl
      split
      · rfl
      rfl
  | @cons s t hr ok _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Convergent.run,ite_eq_right (Nat.ne_of_gt hr),ite_eq_right (not_lt_of_ge ok)]
      have fee := afford h.ord hr
      have small : mass (advance s).a (advance s).r < fuel := by
        change mass s.r (s.a%s.r) < fuel
        omega
      change words (Convergent.run D fuel (advance s)) = words (emit t 0)
      apply ih <;> first | exact forward h hr ok | exact done | exact small

structure Matrix where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  up : Bool

def ident : Matrix := ⟨1,0,0,1,true⟩

def Matrix.grow (m : Matrix) (c : ℕ) : Matrix :=
  ⟨m.k,m.l,m.i+c*m.k,m.j+c*m.l,!m.up⟩

def Matrix.apply (m : Matrix) (s : Pair) : Pair :=
  ⟨if m.up then m.i*s.a-m.j*s.r else m.j*s.r-m.i*s.a,
   if m.up then m.l*s.r-m.k*s.a else m.k*s.a-m.l*s.r,
   m.i*s.p+m.j*s.q,m.k*s.p+m.l*s.q,
   m.i*s.v+m.j*s.u,m.k*s.v+m.l*s.u,
   if m.up then s.up else !s.up⟩

/-- In particular, applying a matrix never requires a fresh long product
of the numerator with the original denominator. -/
structure Linked (m : Matrix) (o s : Pair) : Prop where
  p : m.i*o.p+m.j*o.q=s.p
  q : m.k*o.p+m.l*o.q=s.q
  v : m.i*o.v+m.j*o.u=s.v
  u : m.k*o.v+m.l*o.u=s.u
  pol : (m.up=true ∧ m.i*o.a=m.j*o.r+s.a ∧ m.l*o.r=m.k*o.a+s.r ∧ s.up=o.up) ∨
    (m.up=false ∧ m.j*o.r=m.i*o.a+s.a ∧ m.k*o.a=m.l*o.r+s.r ∧ s.up=(!o.up))

variable {m : Matrix}

theorem Linked.read (g : Linked m o s) : m.apply o = s := by
  have pp := g.p
  have qq := g.q
  have vv := g.v
  have uu := g.u
  unfold Matrix.apply
  rw [pp,qq,vv,uu]
  rcases g.pol with ⟨e,a₀,r₀,f⟩|⟨e,a₀,r₀,f⟩
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e,← f,a₀,r₀,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  · have no : m.up ≠ true := by simp [e]
    rw [ite_eq_right no,ite_eq_right no,ite_eq_right no,← f,a₀,r₀,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem Linked.initial (o : Pair) : Linked ident o o := by
  refine ⟨?_,?_,?_,?_,Or.inl ⟨rfl,?_,?_,rfl⟩⟩ <;> simp [ident]

theorem Linked.step (g : Linked m o s) (c : ℕ) (eq : c = s.a/s.r) :
    Linked (m.grow c) o (advance s) := by
  have rem : s.a%s.r+c*s.r=s.a := by
    rw [eq,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  refine ⟨g.q,?_,g.u,?_,?_⟩
  · change (m.i+c*m.k)*o.p+(m.j+c*m.l)*o.q=s.p+s.a/s.r*s.q
    rw [← eq]
    linarith only [g.p,congrArg (fun v : ℕ => c*v) g.q]
  · change (m.i+c*m.k)*o.v+(m.j+c*m.l)*o.u=s.v+s.a/s.r*s.u
    rw [← eq]
    linarith only [g.v,congrArg (fun v : ℕ => c*v) g.u]
  · rcases g.pol with ⟨e,a₀,r₀,f⟩|⟨e,a₀,r₀,f⟩
    · refine Or.inr ⟨?_,r₀,?_,?_⟩
      · simp [Matrix.grow,e]
      · change (m.i+c*m.k)*o.a=(m.j+c*m.l)*o.r+s.a%s.r
        linarith only [a₀,rem,congrArg (fun v : ℕ => c*v) r₀]
      · change (!s.up)=(!o.up)
        rw [f]
    · refine Or.inl ⟨?_,r₀,?_,?_⟩
      · simp [Matrix.grow,e]
      · change (m.j+c*m.l)*o.r=(m.i+c*m.k)*o.a+s.a%s.r
        linarith only [a₀,rem,congrArg (fun v : ℕ => c*v) r₀]
      · change (!s.up)=o.up
        simp [f]

structure Bounded (m : Matrix) : Prop where
  pos : 0 < m.l
  i : m.i ≤ m.l
  j : m.j ≤ m.l
  k : m.k ≤ m.l
  order : m.i+m.k ≤ m.j+m.l

theorem Bounded.step (h : Bounded m) (c : ℕ) (hc : 0 < c) :
    Bounded (m.grow c) := by
  have order := h.order
  have le : m.l ≤ c*m.l := Nat.le_mul_of_pos_left _ hc
  have e := Nat.mul_le_mul_left (c-1) h.k
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at e
  have la : m.k ≤ c*m.k := Nat.le_mul_of_pos_left _ hc
  have z₀ := h.pos
  have z₁ := h.k
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Matrix.grow] <;> omega

/-- A zero quantum records an exact small word. For z a power of two
the nonzero quantum simply drops low bits. -/
def grain (z a : ℕ) :=
  if a/z^8=0 then 0 else 2^((a/z^8).size-1)

theorem grain_small (z a : ℕ) : z^8*grain z a ≤ a := by
  unfold grain
  split
  · simp
  next nzero =>
    have ps := Nat.size_pos.mpr (Nat.pos_of_ne_zero nzero)
    have eq := Nat.lt_size.mp (show (a/z^8).size-1 < (a/z^8).size by omega)
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ eq).trans (Nat.div_mul_le_self _ _)

/-- At most log2(2*z^8) significant bits per aligned starting word.
For a zero grain the word is already small. Otherwise the low interval
is a multiple of the grain, so only its coefficient is needed. -/
theorem grain_fit (hz : 4 ≤ z) (a : ℕ) :
    a < 2*z^8*max 1 (grain z a) := by
  have hp : 0 < z^8 := Nat.pow_pos (by omega)
  unfold grain
  split
  next e =>
    have lt : a < 1*z^8 := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    rw [show max 1 (0:ℕ)=1 by decide, mul_one]
    omega
  next e =>
    have hs := Nat.size_pos.mpr (Nat.pos_of_ne_zero e)
    have m : 0 < (2:ℕ)^((a/z^8).size-1) := Nat.two_pow_pos _
    rw [max_eq_right m, Nat.mul_right_comm 2,
      ← Nat.div_lt_iff_lt_mul hp, Nat.mul_comm 2,← pow_succ,
      Nat.sub_add_cancel hs]
    exact Nat.lt_size_self _

def trim (g x : ℕ) := if g=0 then x else x/g*g

def Within (a e x : ℕ) := a ≤ x ∧ x ≤ a+e

theorem clipped (g x : ℕ) : Within (trim g x) g x := by
  unfold trim Within
  split
  · omega
  next hn =>
    have t₁ := Nat.mod_add_div x g
    rw [Nat.mul_comm g] at t₁
    have t₂ := Nat.mod_lt x (Nat.pos_of_ne_zero hn)
    omega

/-- The five input intervals, two scales and bounded matrix.
The scale factors only index the same bit places, they are not needed
for computing a long quotient in the controller. -/
structure Head where
  g : ℕ
  f : ℕ
  a : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  d : ℕ
  mat : Matrix

def initial (z D : ℕ) (o : Pair) : Head :=
  let g := grain z o.a
  let f := grain z D
  ⟨g,f,trim g o.a,trim g o.r,trim f o.p,trim f o.q,trim f D,ident⟩

def Head.j (b : Head) := b.mat.i+b.mat.j
def Head.l (b : Head) := b.mat.k+b.mat.l
def Head.hiA (b : Head) := b.a+b.j*b.g
def Head.hiR (b : Head) := b.r+b.l*b.g
def Head.hiP (b : Head) := b.p+b.j*b.f
def Head.hiQ (b : Head) := b.q+b.l*b.f

def Head.next (b : Head) (c : ℕ) : Head :=
  ⟨b.g,b.f,b.r,b.a-c*b.hiR,b.q,b.p+c*b.q,b.d,b.mat.grow c⟩

def Head.pick (b : Head) (z : ℕ) :=
  if b.r=0 then z else min z (b.hiA/b.r)

def Head.issue (b : Head) (z : ℕ) : Bool :=
  let c := b.pick z
  decide (c*b.hiR < b.a ∧ c < z ∧ b.hiP+c*b.hiQ ≤ b.d)

structure Aligned (z A R D : ℕ) (o s : Pair) (b : Head) : Prop where
  inv : Valid A R D s
  live : 0 < s.r
  line : Path D o s
  anchor : Linked b.mat o s
  bounds : Bounded b.mat
  height : o.a = b.mat.l*s.a+b.mat.j*s.r
  ga : z^8*b.g ≤ o.a
  gd : z^8*b.f ≤ D
  va : Within b.a (b.j*b.g) s.a
  vr : Within b.r (b.l*b.g) s.r
  vp : Within b.p (b.j*b.f) s.p
  vq : Within b.q (b.l*b.f) s.q
  vd : Within b.d b.f D

variable {b : Head}

theorem aligned_start (z : ℕ) (h : Valid A R D o) (hr : 0 < o.r) :
    Aligned z A R D o o (initial z D o) := by
  refine ⟨h,hr,.same o,Linked.initial o,?_,?_,grain_small _ _,grain_small _ _,?_,?_,?_,?_,
    clipped _ _⟩
  · change Bounded ident
    exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  · simp [initial,ident]
  · rw [show (initial z D o).j = 1 from rfl,one_mul]
    exact clipped _ _
  · rw [show (initial z D o).l = 1 from rfl,one_mul]
    exact clipped _ _
  · rw [show (initial z D o).j = 1 from rfl,one_mul]
    exact clipped _ _
  · rw [show (initial z D o).l = 1 from rfl,one_mul]
    exact clipped _ _

theorem head_digit (h : Aligned z A R D o s b) (hz : 4 ≤ z) :
    0 < b.pick z ∧ b.pick z ≤ z ∧ b.pick z*b.r ≤ b.hiA := by
  have rr : b.r ≤ b.hiA := h.vr.1.trans (h.inv.ord.trans h.va.2)
  unfold Head.pick
  split
  next e => rw [e,Nat.mul_zero]; omega
  next e =>
    have lo := Nat.div_pos rr (Nat.pos_of_ne_zero e)
    refine ⟨by omega,min_le_left _ _,?_⟩
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

theorem head_quotient (h : Aligned z A R D o s b)
    (before : b.pick z < z) (clean : b.pick z*b.hiR < b.a) :
    b.pick z = s.a/s.r := by
  apply Nat.le_antisymm
  · exact (Nat.le_div_iff_mul_le h.live).mpr
      ((Nat.mul_le_mul_left _ h.vr.2).trans (clean.le.trans h.va.1))
  · have nz : b.r ≠ 0 := by
      intro he
      simp [Head.pick,he] at before
    have above : s.a/s.r ≤ b.hiA/b.r := by
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mpr
      exact (Nat.mul_le_mul_left _ h.vr.1).trans
        ((Nat.div_mul_le_self s.a s.r).trans h.va.2)
    unfold Head.pick at before ⊢
    rw [ite_eq_right nz] at before ⊢
    omega

theorem tighter {x y a b c j l g : ℕ}
    (L : Within a (j*g) x) (R : Within b (l*g) y)
    (quo : c=x/y) (lo : c*(b+l*g) < a) :
    Within (a-c*(b+l*g)) ((j+c*l)*g) (x%y) := by
  have rm : x%y+c*y=x := by
    rw [quo,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have le := Nat.mul_le_mul_left c R.2
  have hi := Nat.mul_le_mul_left c R.1
  have xp := L.1
  have xq := L.2
  unfold Within
  rw [Nat.add_mul j,Nat.mul_assoc c l]
  rw [Nat.mul_add c b] at le lo ⊢
  omega

theorem wider {x y a b c j l g : ℕ}
    (L : Within a (j*g) x) (R : Within b (l*g) y) :
    Within (a+c*b) ((j+c*l)*g) (x+c*y) := by
  have hi := Nat.mul_le_mul_left c R.2
  rw [Nat.mul_add] at hi
  have co := Nat.mul_le_mul_left c R.1
  have xp := L.1
  have xq := L.2
  unfold Within
  rw [Nat.add_mul,Nat.mul_assoc c]
  omega

theorem next_l (b : Head) (c : ℕ) :
    (b.next c).l = b.j+c*b.l := by
  unfold Head.next Head.j Head.l Matrix.grow
  ring

theorem aligned_advance (h : Aligned z A R D o s b) (hz : 4 ≤ z)
    (issue : b.issue z = true) :
    Aligned z A R D o (advance s) (b.next (b.pick z)) := by
  have ii : b.pick z*b.hiR < b.a ∧ b.pick z < z ∧
      b.hiP+b.pick z*b.hiQ ≤ b.d := of_decide_eq_true issue
  obtain ⟨small,before,price⟩ := ii
  have c := (head_digit h hz).1
  have eq := head_quotient h before small
  have bill : (advance s).q ≤ D := by
    change s.p+s.a/s.r*s.q ≤ D
    rw [← eq]
    exact (Nat.add_le_add h.vp.2 (Nat.mul_le_mul_left _ h.vq.2)).trans (price.trans h.vd.1)
  have rm : s.a%s.r+b.pick z*s.r=s.a := by
    rw [eq,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have rp : 0 < (advance s).r := by
    change 0 < s.a%s.r
    have high := Nat.mul_le_mul_left (b.pick z) h.vr.2
    have gt : b.pick z*s.r < s.a := high.trans_lt (small.trans_le h.va.1)
    omega
  refine ⟨forward h.inv h.live bill,rp,h.line.append (.cons h.live bill (.same _)),
    h.anchor.step _ eq,h.bounds.step _ c,?_,h.ga,h.gd,h.vr,?_,h.vq,?_,h.vd⟩
  · change o.a = (b.mat.j+b.pick z*b.mat.l)*s.r+b.mat.l*(s.a%s.r)
    linarith only [h.height,congrArg (fun v : ℕ => b.mat.l*v) rm]
  · rw [next_l]
    exact tighter h.va h.vr eq small
  · rw [next_l]
    change Within (b.p+b.pick z*b.q) ((b.j+b.pick z*b.l)*b.f) (s.p+s.a/s.r*s.q)
    rw [← eq]
    exact wider h.vp h.vq

/-- A near integer, a large quotient, or an imminent denominator cutoff. -/
def Rescue (z D : ℕ) (s : Pair) : Prop :=
  z*s.r ≤ s.a ∨ D < 2*(advance s).q ∨
    ∃ t d : ℕ, (z+1)*d ≤ s.r ∧ s.a ≤ t*s.r+d ∧ t*s.r ≤ s.a+d

theorem tie_radius {g : ℕ} (hz : 4 ≤ z) (low : z^8*g ≤ 2*z*a)
    (small : d ≤ 4*z^2*g) (near : a ≤ z*r+d) : (z+1)*d ≤ r := by
  by_contra! short
  have nz : g ≠ 0 := by
    intro e
    rw [e,Nat.mul_zero] at small
    rw [show d=0 by omega,Nat.mul_zero] at short
    omega
  have step : z*(z+1)+1 ≤ 2*z^2 := by
    linarith only [hz,Nat.mul_le_mul_left z hz]
  have hi : a ≤ 2*z^2*d := by
    linarith only [near,Nat.mul_le_mul_left z short.le,Nat.mul_le_mul_right d step]
  have top : a ≤ 8*z^4*g := by
    linarith only [hi,Nat.mul_le_mul_left (2*z^2) small]
  have pos : 0 < z^5*g := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pos_of_ne_zero nz)
  linarith only [low,Nat.mul_le_mul_left (2*z) top,pos,
    Nat.mul_le_mul_right (z^5*g) (Nat.pow_le_pow_left hz 3)]

theorem cut_radius {g : ℕ} (hz : 4 ≤ z) (low : z^8*g ≤ D)
    (small : d ≤ 4*z^2*g) (near : D < a+d+g) : D < 2*a := by
  have step : g ≤ z^2*g := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  linarith only [low,small,near,step,Nat.zero_le g,
    Nat.mul_le_mul_right (z^2*g) (Nat.pow_le_pow_left hz 6)]

theorem width (h : Bounded b.mat) (few : b.mat.l < z) (le : t ≤ z) :
    b.j+t*b.l ≤ 4*z^2 := by
  have j : b.j ≤ 2*z := by unfold Head.j; have := h.i; have := h.j; omega
  have l : b.l ≤ 2*z := by unfold Head.l; have := h.k; omega
  have p : 1 ≤ z := by omega
  linarith only [j,Nat.mul_le_mul le l,Nat.mul_le_mul_left z p]

theorem rescue (h : Aligned z A R D o s b) (hz : 4 ≤ z) (few : b.mat.l < z)
    (bad : b.issue z ≠ true) : Rescue z D s := by
  let c := b.pick z
  have choice := head_digit h hz
  have ce : c ≤ z := choice.2.1
  have cut := width h.bounds few ce
  have a₀ : b.a ≤ s.a := h.va.1
  have a₁ : s.a ≤ b.a+b.j*b.g := h.va.2
  have r₀ : b.r ≤ s.r := h.vr.1
  have r₁ : s.r ≤ b.r+b.l*b.g := h.vr.2
  by_cases tie : b.a ≤ c*b.hiR
  · let δ := (b.j+c*b.l)*b.g
    have one : s.a ≤ c*s.r+δ := by
      change b.a ≤ c*(b.r+b.l*b.g) at tie
      unfold δ
      linarith only [tie,a₁,Nat.mul_le_mul_left c r₀]
    have two : c*s.r ≤ s.a+δ := by
      have price : c*b.r ≤ b.a+b.j*b.g := choice.2.2
      unfold δ
      linarith only [price,a₀,Nat.mul_le_mul_left c r₁]
    have cap : z^8*b.g ≤ 2*z*s.a := by
      have jj := h.bounds.j.trans few.le
      have x := Nat.mul_le_mul_right s.a few.le
      have y := Nat.mul_le_mul jj h.inv.ord
      linarith only [h.ga,h.height,x,y]
    have near : s.a ≤ z*s.r+δ := one.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ ce) _)
    exact Or.inr (Or.inr ⟨c,δ,tie_radius hz cap (Nat.mul_le_mul_right _ cut) near,one,two⟩)
  have clean : c*b.hiR < b.a := Nat.lt_of_not_ge tie
  by_cases full : c=z
  · left
    rw [← full]
    exact (Nat.mul_le_mul_left _ h.vr.2).trans (clean.le.trans a₀)
  have lt : c < z := lt_of_le_of_ne ce full
  have over : b.d < b.hiP+c*b.hiQ := by
    by_contra! good
    exact bad (decide_eq_true ⟨clean,lt,good⟩)
  have eq : c = s.a/s.r := head_quotient h lt clean
  have near : D < (advance s).q+(b.j+c*b.l)*b.f+b.f := by
    change b.d < b.p+b.j*b.f+c*(b.q+b.l*b.f) at over
    change D < s.p+s.a/s.r*s.q+(b.j+c*b.l)*b.f+b.f
    rw [← eq]
    linarith only [over,h.vd.2,h.vp.1,Nat.mul_le_mul_left c h.vq.1]
  exact Or.inr (Or.inl (cut_radius hz h.gd (Nat.mul_le_mul_right _ cut) near))

def plan (z : ℕ) : ℕ → Head → Head
  | 0,b => b
  | fuel+1,b =>
    if z ≤ b.mat.l then b
    else if b.issue z then plan z fuel (b.next (b.pick z)) else b

theorem planned (h : Aligned z A R D o s b) (hz : 4 ≤ z)
    (cap : b.mat.l ≤ z^2) (enough : 2*z ≤ b.mat.j+b.mat.l+k) :
    let y := plan z k b
    Aligned z A R D o (y.mat.apply o) y ∧ y.mat.l ≤ z^2 ∧
      (y.mat.l < z → Rescue z D (y.mat.apply o)) := by
  induction k generalizing s b with
  | zero =>
    have le := h.bounds.j
    have fin : ¬ b.mat.l < z := by omega
    simp only [plan,h.anchor.read]
    exact ⟨h,cap,fun e => (fin e).elim⟩
  | succ k ih =>
    rw [plan]
    split
    next done =>
      simp only [h.anchor.read]
      exact ⟨h,cap,fun e => (not_lt_of_ge done e).elim⟩
    next cont =>
      have few : b.mat.l < z := by omega
      split
      next ok =>
        have info : b.pick z*b.hiR < b.a ∧ b.pick z < z ∧
            b.hiP+b.pick z*b.hiQ ≤ b.d := of_decide_eq_true ok
        have pos := (head_digit h hz).1
        have pay := h.bounds.pos
        have j := h.bounds.j
        have grow := Nat.le_mul_of_pos_left b.mat.l pos
        have limit : (b.next (b.pick z)).mat.l ≤ z^2 := by
          change b.mat.j+b.pick z*b.mat.l ≤ z^2
          have lm : (b.pick z+1)*b.mat.l ≤ z*z :=
            Nat.mul_le_mul (by have := info.2.1; omega) few.le
          linarith only [j,lm]
        have room : 2*z ≤ (b.next (b.pick z)).mat.j+(b.next (b.pick z)).mat.l+k := by
          change 2*z ≤ b.mat.l+(b.mat.j+b.pick z*b.mat.l)+k
          omega
        exact ih (aligned_advance h hz ok) limit room
      next no =>
        simp only [h.anchor.read]
        exact ⟨h,cap,fun _ => rescue h hz few no⟩

/-- Either the first or second remainder is already tiny. This works
on both sides of the integer, including a possible quotient one. -/
theorem tie_gain (hr : 0 < r) (h₁ : 0 < a%r) (h₂ : 0 < r%(a%r))
    (low : (z+1)*d ≤ r) (one : a ≤ t*r+d) (two : t*r ≤ a+d) :
    z ≤ r/(a%r) ∨ z ≤ (a%r)/(r%(a%r)) := by
  have id₁ := Nat.mod_add_div a r
  by_cases side : t*r ≤ a
  · left
    have fit := (Nat.le_div_iff_mul_le hr).mpr side
    have sm : a%r ≤ d := by
      linarith only [one,id₁,Nat.mul_le_mul_right r fit]
    apply (Nat.le_div_iff_mul_le h₁).mpr
    linarith only [low,Nat.mul_le_mul_left z sm,Nat.zero_le d]
  · right
    have next : a/r+1 ≤ t := by
      by_contra! e
      have le : t ≤ a/r := by omega
      exact side ((Nat.mul_le_mul_right r le).trans (Nat.div_mul_le_self _ _))
    have close : r ≤ a%r+d := by
      linarith only [two,id₁,Nat.mul_le_mul_right r next]
    have step := Nat.div_pos (Nat.mod_lt a hr).le h₁
    have short : r%(a%r) ≤ d := by
      linarith only [close,Nat.mod_add_div r (a%r),Nat.le_mul_of_pos_right (a%r) step]
    apply (Nat.le_div_iff_mul_le h₂).mpr
    linarith only [low,close,Nat.mul_le_mul_left z short]

theorem expand (h : Valid A R D s) (hr : 0 < s.r) : s.q ≤ (advance s).q := by
  have lo := Nat.div_pos h.ord hr
  exact (Nat.le_mul_of_pos_left _ lo).trans (Nat.le_add_left _ _)

theorem gain_of_digit (bound : z ≤ s.a/s.r) : z*s.q ≤ (advance s).q :=
  (Nat.mul_le_mul_right s.q bound).trans (Nat.le_add_left _ _)

theorem three_gain (h : Valid A R D s) (hr : 0 < s.r)
    (one : (advance s).q ≤ D) (hr₁ : 0 < (advance s).r)
    (two : (advance (advance s)).q ≤ D) (hr₂ : 0 < (advance (advance s)).r)
    (three : (advance (advance (advance s))).q ≤ D) (danger : Rescue z D s) :
    z*s.q ≤ (advance (advance (advance s))).q := by
  have v₁ := forward h hr one
  have v₂ := forward v₁ hr₁ two
  have p₀ := expand h hr
  have p₁ := expand v₁ hr₁
  have p₂ := expand v₂ hr₂
  rcases danger with huge|cut|⟨t,δ,lo,le,ge⟩
  · exact (gain_of_digit (s:=s) ((Nat.le_div_iff_mul_le hr).mpr huge)).trans (p₁.trans p₂)
  · have pay := Nat.le_mul_of_pos_left (advance (advance s)).q (Nat.div_pos v₂.ord hr₂)
    change (advance s).q+(advance (advance s)).a/(advance (advance s)).r*
      (advance (advance s)).q ≤ D at three
    omega
  · rcases tie_gain (a:=s.a) hr hr₁ hr₂ lo le ge with first|second
    · exact (Nat.mul_le_mul_left z p₀).trans
        ((gain_of_digit (s:=advance s) first).trans p₂)
    · exact (Nat.mul_le_mul_left z (p₀.trans p₁)).trans
        (gain_of_digit (s:=advance (advance s)) second)

def extra (w c : ℕ) := (c.size-1)/w

theorem extra_le (w : ℕ) (pos : 0 < x) : 2^(w*extra w x) ≤ x := by
  have j := Nat.size_pos.mpr pos
  apply Nat.lt_size.mp
  have le := Nat.div_mul_le_self (x.size-1) w
  unfold extra
  rw [Nat.mul_comm]
  omega

structure Ticket where
  row : Pair
  done : Bool
  tries : ℕ
  debt : ℕ

def waitAt (s : Pair) : Ticket := ⟨s,false,0,0⟩
def finishAt (s : Pair) : Ticket := ⟨s,true,0,0⟩
def billOne (w : ℕ) (s : Pair) (t : Ticket) : Ticket :=
  ⟨t.row,t.done,1+t.tries,extra w (s.a/s.r)+t.debt⟩

def chase (D w : ℕ) : ℕ → Pair → Ticket
  | 0,s => if s.r=0 then finishAt s else waitAt s
  | l+1,s =>
    if s.r=0 then finishAt s
    else if (advance s).q ≤ D then billOne w s (chase D w l (advance s))
    else billOne w s (finishAt s)

def balance (A : ℕ) (t : Ticket) := if t.done then A else t.row.q

structure Checked (A R D w : ℕ) (s : Pair) (k : ℕ) (t : Ticket) : Prop where
  inv : Valid A R D t.row
  path : Path D s t.row
  count : t.tries ≤ k
  paid : 2^(w*t.debt)*s.q ≤ balance A t
  ended : t.done=true → Ended D t.row

theorem idle (h : Valid A R D s) : Checked A R D w s k (waitAt s) := by
  refine ⟨h,.same s,Nat.zero_le _,?_,?_⟩
  · simp [balance,waitAt]
  · simp [waitAt]

theorem halt (h : Valid A R D s) (le : D ≤ A) (zero : s.r=0) :
    Checked A R D w s k (finishAt s) := by
  refine ⟨h,.same s,Nat.zero_le _,?_,fun _ => Or.inl zero⟩
  simpa [balance,finishAt] using h.cut.trans le

theorem paid_one (h : Valid A R D s) (hr : 0 < s.r) (w : ℕ) :
    2^(w*extra w (s.a/s.r))*s.q ≤ (advance s).q :=
  gain_of_digit (s:=s) (extra_le w (Nat.div_pos h.ord hr))

theorem checked_chase (h : Valid A R D s) (le : D ≤ A) (k w : ℕ) :
    Checked A R D w s k (chase D w k s) := by
  induction k generalizing s with
  | zero =>
    rw [chase]
    split
    next e => exact halt h le e
    next _ => exact idle h
  | succ k ih =>
    rw [chase]
    split
    next e => exact halt h le e
    next nz =>
      have hr := Nat.pos_of_ne_zero nz
      split
      next ok =>
        have tail := ih (forward h hr ok)
        have fee : 1+(chase D w k (advance s)).tries ≤ k+1 := by
          have := tail.count
          omega
        refine ⟨tail.inv,.cons hr ok tail.path,fee,?_,tail.ended⟩
        change 2^(w*(extra w (s.a/s.r)+(chase D w k (advance s)).debt))*s.q ≤
          balance A (chase D w k (advance s))
        rw [Nat.mul_add,Nat.add_comm (w*extra w (s.a/s.r)),pow_add,Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ (paid_one h hr w)).trans tail.paid
      next over =>
        have edge : (advance s).q ≤ A := by
          have det := determinant h
          exact (Nat.le_mul_of_pos_right _ hr).trans
            ((Nat.le_add_left _ _).trans_eq det)
        refine ⟨h,.same s,?_,?_,fun _ => Or.inr (Nat.lt_of_not_ge over)⟩
        · change 1+0 ≤ k+1
          omega
        · change 2^(w*(extra w (s.a/s.r)+0))*s.q ≤ A
          exact (paid_one h hr w).trans edge

theorem chase_gain (h : Valid A R D s) (danger : Rescue z D s)
    (unclosed : (chase D w 3 s).done ≠ true) :
    z*s.q ≤ (chase D w 3 s).row.q := by
  have e0 : s.r ≠ 0 := by
    intro e
    simp [chase,e,finishAt] at unclosed
  have c1 : (advance s).q ≤ D := by
    by_contra no
    simp [chase,e0,no,billOne,finishAt] at unclosed
  have t1 : (chase D w 2 (advance s)).done ≠ true := by
    rw [chase,ite_eq_right e0,ite_eq_left c1] at unclosed
    exact unclosed
  have e1 : (advance s).r ≠ 0 := by
    intro e
    simp [chase,e,finishAt] at t1
  have c2 : (advance (advance s)).q ≤ D := by
    by_contra no
    simp [chase,e1,no,billOne,finishAt] at t1
  have t2 : (chase D w 1 (advance (advance s))).done ≠ true := by
    rw [chase,ite_eq_right e1,ite_eq_left c2] at t1
    exact t1
  have e2 : (advance (advance s)).r ≠ 0 := by
    intro e
    simp [chase,e,finishAt] at t2
  have c3 : (advance (advance (advance s))).q ≤ D := by
    by_contra no
    simp [chase,e2,no,billOne,finishAt] at t2
  have out := three_gain h (Nat.pos_of_ne_zero e0) c1 (Nat.pos_of_ne_zero e1)
    c2 (Nat.pos_of_ne_zero e2) c3 danger
  rw [chase,ite_eq_right e0,ite_eq_left c1]
  change z*s.q ≤ (chase D w 2 (advance s)).row.q
  rw [chase,ite_eq_right e1,ite_eq_left c2]
  change z*s.q ≤ (chase D w 1 (advance (advance s))).row.q
  rw [chase,ite_eq_right e2,ite_eq_left c3]
  change z*s.q ≤ (chase D w 0 (advance (advance (advance s)))).row.q
  rw [chase]
  split <;> exact out

def readHead (z D : ℕ) (s : Pair) := plan z (2*z) (initial z D s)

def stage (D z w : ℕ) (s : Pair) : Ticket :=
  if s.r=0 then finishAt s
  else
    let m := (readHead z D s).mat
    if z ≤ m.l then waitAt (m.apply s)
    else chase D w 3 (m.apply s)

theorem relabel {h₁ : Ticket} (walk : Path D o s) (le : o.q ≤ s.q)
    (checked : Checked A R D w s k h₁) : Checked A R D w o k h₁ :=
  ⟨checked.inv,walk.append checked.path,checked.count,
    (Nat.mul_le_mul_left _ le).trans checked.paid,checked.ended⟩

theorem read_correct (h : Valid A R D s) (hr : 0 < s.r) (hz : 4 ≤ z) :
    let b := readHead z D s
    Aligned z A R D s (b.mat.apply s) b ∧ b.mat.l ≤ z^2 ∧
      (b.mat.l < z → Rescue z D (b.mat.apply s)) := by
  apply planned (aligned_start z h hr) hz
  · change 1 ≤ z^2
    exact Nat.pow_pos (by omega)
  · change 2*z ≤ 0+1+2*z
    omega

theorem stage_correct (h : Valid A R D s) (hz : 4 ≤ z) (le : D ≤ A) (w : ℕ) :
    Checked A R D w s 3 (stage D z w s) ∧
      ((stage D z w s).done ≠ true → z*s.q ≤ (stage D z w s).row.q) := by
  simp only [stage]
  split
  next zero => exact ⟨halt h le zero,fun e => (e rfl).elim⟩
  next nz =>
    let b := readHead z D s
    let t := b.mat.apply s
    obtain ⟨data,_,risk⟩ := read_correct h (Nat.pos_of_ne_zero nz) hz
    have mul : b.mat.l*s.q ≤ t.q := (Nat.le_add_left _ _).trans_eq data.anchor.q
    have start : s.q ≤ t.q := (Nat.le_mul_of_pos_left _ data.bounds.pos).trans mul
    change Checked A R D w s 3 (if z ≤ b.mat.l then waitAt t else chase D w 3 t) ∧
      ((if z ≤ b.mat.l then waitAt t else chase D w 3 t).done ≠ true →
        z*s.q ≤ (if z ≤ b.mat.l then waitAt t else chase D w 3 t).row.q)
    split
    next large =>
      exact ⟨relabel data.line start (idle data.inv),
        fun _ => (Nat.mul_le_mul_right s.q large).trans mul⟩
    next short =>
      have near : Rescue z D t := risk (Nat.lt_of_not_ge short)
      exact ⟨relabel data.line start (checked_chase data.inv le 3 w),
        fun e => (Nat.mul_le_mul_left z start).trans (chase_gain data.inv near e)⟩

def join (l r : Ticket) : Ticket := ⟨r.row,r.done,l.tries+r.tries,l.debt+r.debt⟩

def route (D z w : ℕ) : ℕ → Pair → Ticket
  | 0,s => waitAt s
  | k+1,s =>
    let t := stage D z w s
    if t.done then t else join t (route D z w k t.row)

theorem composed {l r : Ticket} (left : Checked A R D w s 3 l) (open₁ : l.done ≠ true)
    (right : Checked A R D w l.row (3*k) r) :
    Checked A R D w s (3*(k+1)) (join l r) := by
  have hand := left.paid
  rw [balance,ite_eq_right open₁] at hand
  refine ⟨right.inv,left.path.append right.path,?_,?_,right.ended⟩
  · change l.tries+r.tries ≤ 3*(k+1)
    have := left.count
    have := right.count
    omega
  · change 2^(w*(l.debt+r.debt))*s.q ≤ balance A r
    rw [Nat.mul_add,Nat.add_comm (w*l.debt),pow_add,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hand).trans right.paid

theorem routed (h : Valid A R D s) (hz : 4 ≤ z) (le : D ≤ A)
    (enough : D < z^k*s.q) (w : ℕ) :
    Checked A R D w s (3*k) (route D z w k s) ∧ (route D z w k s).done=true := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at enough
    exact (not_lt_of_ge h.cut enough).elim
  | succ k ih =>
    obtain ⟨step,growth⟩ := stage_correct h hz le w
    simp only [route]
    split
    next closed =>
      have cost := step.count
      exact ⟨⟨step.inv,step.path,by omega,step.paid,step.ended⟩,closed⟩
    next notyet =>
      rw [pow_succ,Nat.mul_assoc] at enough
      have next := enough.trans_le (Nat.mul_le_mul_left _ (growth notyet))
      obtain ⟨right,done⟩ := ih step.inv next
      exact ⟨composed step notyet right,done⟩

def gas (d D : ℕ) := 1+(D.size-1)/d

theorem gas_suffices (hd : 0 < d) (D : ℕ) : D < (2^d)^gas d D := by
  rw [← pow_mul]
  refine (Nat.lt_size_self D).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  have split := Nat.mod_add_div (D.size-1) d
  have small := Nat.mod_lt (D.size-1) hd
  unfold gas
  rw [Nat.mul_add,mul_one]
  omega

theorem valid_start (rle : R ≤ A) (two : 2 ≤ D) : Valid A R D (start A R) := by
  exact ⟨rle,Nat.one_pos,by change 1 ≤ D; omega,by simp [start],
    Or.inl ⟨rfl,by simp [start],by simp [start]⟩⟩

def journey (d w A R D : ℕ) := route D (2^d) w (gas d D) (start A R)

theorem journey_ok (hd : 2 ≤ d) (rle : R ≤ A) (two : 2 ≤ D) (le : D ≤ A)
    (w : ℕ) :
    Checked A R D w (start A R) (3*gas d D) (journey d w A R D) ∧
    (journey d w A R D).done=true := by
  have hz : 4 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (n:=2) (by decide) hd
  have bound : D < (2^d)^gas d D*(start A R).q := by
    change D < (2^d)^gas d D*1
    rw [mul_one]
    exact gas_suffices (by omega) D
  exact routed (valid_start rle two) hz le bound w

/-- Only exact fallback divisions are metered. The immutable prefix
controller contributes a bounded transfer per batch. -/
def tally (B w K tries debt : ℕ) :=
  4*B*(2+2*K+6*tries+5*debt)+2*tries+2*debt*(w+1)

def allowance (B w K S : ℕ) :=
  4*B*(2+20*K+5*S)+6*K+2*S*(w+1)

theorem metered (hd : 2 ≤ d) (hw : 0 < w) (rle : R ≤ A)
    (two : 2 ≤ D) (le : D ≤ A) (B : ℕ) :
    let t := journey d w A R D
    t.tries ≤ 3*gas d D ∧ t.debt ≤ (A.size-1)/w ∧
    tally B w (gas d D) t.tries t.debt ≤ allowance B w (gas d D) ((A.size-1)/w) := by
  let t := journey d w A R D
  obtain ⟨checked,done⟩ := journey_ok hd rle two le w
  have charge := checked.paid
  rw [balance,ite_eq_left done] at charge
  change 2^(w*t.debt)*1 ≤ A at charge
  rw [mul_one] at charge
  have bound : w*t.debt < A.size := Nat.lt_size.mpr charge
  have bill : t.debt ≤ (A.size-1)/w := by
    rw [Nat.le_div_iff_mul_le hw,Nat.mul_comm]
    omega
  have tries : t.tries ≤ 3*gas d D := checked.count
  refine ⟨tries,bill,?_⟩
  change tally B w (gas d D) t.tries t.debt ≤ _
  unfold tally allowance
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (by omega)
    · omega
  · exact Nat.mul_le_mul_right _ (by omega)

def selected (d w A R D : ℕ) : Choice :=
  if D < 2 then ⟨1,0,R,0,1⟩ else emit (journey d w A R D).row 0

theorem same_choice (hd : 2 ≤ d) (rle : R ≤ A) (le : D ≤ A) (w : ℕ) :
    words (selected d w A R D) = words (Convergent.choose A R D) := by
  by_cases h : D < 2
  · rw [selected,Convergent.choose,ite_eq_left h,ite_eq_left h]
  have two : 2 ≤ D := by omega
  obtain ⟨ok,closed⟩ := journey_ok hd rle two le w
  have old : mass (start A R).a (start A R).r < 12*A.size+1 := by
    change 7*A.size+5*R.size < 12*A.size+1
    have := Nat.size_le_size rle
    omega
  rw [selected,Convergent.choose,ite_eq_right h,ite_eq_right h]
  exact (ok.path.agrees (valid_start rle two) (ok.ended closed) _ old).symm

def positiveR (A C : ℕ) := (C-1)%A+1
def positiveT (A C : ℕ) := (C-1)/A

theorem split_positive (ha : 0 < A) (pos : 0 < C) :
    C = positiveR A C + A*positiveT A C ∧ positiveR A C ≤ A := by
  have h := Nat.mod_add_div (C-1) A
  have j := Nat.mod_lt (C-1) ha
  unfold positiveR positiveT
  omega

theorem keeps_budget (ha : 0 < A) (pos : 0 < C) (eq : C=R+A*T)
    (le : R ≤ A) (bound : T^3 ≤ A^4) : (positiveT A C)^3 ≤ A^4 := by
  have t : (C-1)/A < T+1 := by
    rw [Nat.div_lt_iff_lt_mul ha,Nat.add_mul,one_mul,Nat.mul_comm T]
    omega
  exact (Nat.pow_le_pow_left (show positiveT A C ≤ T by unfold positiveT; omega) 3).trans bound

def entered (n A : ℕ) : Prop :=
  1 < n ∧ 64 ≤ A ∧ A ∣ n-1 ∧ (positiveT A ((n-1)/A))^3 ≤ A^4

def test (A R T : ℕ) (y : ℕ × ℕ × ℕ × ℕ) : Prop :=
  RootIsolation.hit A R T (limit A T) y.1 y.2.1 y.2.2.1 y.2.2.2

def hit (d w n A : ℕ) : Prop :=
  let c := (n-1)/A
  let r := positiveR A c
  let t := positiveT A c
  test A r t (words (selected d w A r (limit A t)))

/-- A failed size or divisibility test is not a proof of primality. -/
theorem terminal (gate : entered n A) (hd : 2 ≤ d) (w : ℕ)
    (nonzero : W ≠ 0) (rows : Interval.Rows A W) :
    n.Prime ↔ ¬hit d w n A := by
  obtain ⟨big,large,dvd,budget⟩ := gate
  let c := (n-1)/A
  let r := positiveR A c
  let t := positiveT A c
  have eq : n-1 = A*c := (Nat.mul_div_cancel' dvd).symm
  have cp : 0 < c :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n-1) dvd) (by omega)
  obtain ⟨cut,rl⟩ := split_positive (by omega : 0 < A) cp
  have le : limit A t ≤ A := (Cubic.small large budget).2.le
  change n.Prime ↔ ¬test A r t (words (selected d w A r (limit A t)))
  rw [same_choice hd rl le]
  exact RootIsolation.terminal big large budget eq cut rl nonzero rows

/-- Exact ties on the two sides must have opposite signs. These use
a nonzero leading quantum and a multi-digit final rejected quotient. -/
theorem opposite_control :
    words (selected 2 4 131072 65535 16) = (2,1,0,2) ∧
    words (selected 2 4 131072 65537 16) = (2,1,2,0) ∧
    (journey 2 4 131072 65535 16).debt = 3 ∧
    (journey 2 4 131072 65537 16).debt = 3 := by
  decide +kernel

theorem cutoff_control :
    words (selected 2 4 64 22 2) = (2,1,0,20) ∧
    words (selected 2 4 64 22 3) = (3,1,2,0) ∧
    words (selected 2 4 64 0 3) = (1,0,0,0) ∧
    words (selected 2 4 64 64 1) = (1,0,64,0) := by
  decide +kernel

theorem positive_control :
    positiveT 64 (64+64*256) = 256 ∧
    positiveR 64 (64+64*256) = 64 ∧
    (positiveT 64 (64+64*256))^3 = 64^4 ∧
    64^4 < ((64+64*256)/64)^3 := by
  decide +kernel

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedConvergent
