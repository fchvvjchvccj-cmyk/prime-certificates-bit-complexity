import BitRace.Replay.StretchPairedCubic

/-!
A signed continued fraction with a deterministic stopping rule.
The accounting is for the mathematical quotient schedule, not a
claim about running the complete machine on external input.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Convergent

open Cubic

structure Pair where
  a : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  v : ℕ
  u : ℕ
  up : Bool

structure Choice where
  q : ℕ
  u : ℕ
  e : ℕ
  f : ℕ
  steps : ℕ

variable {a r A R D n C T fuel : ℕ} {s : Pair} {W : ZMod n}

def mass (a r : ℕ) := 7*a.size+5*r.size

theorem expBound (x : ℕ) : 2^x.size ≤ 2*x+1 := by
  by_cases z : x=0
  · simp [z]
  have h := Nat.size_pos.mpr (Nat.pos_of_ne_zero z)
  have v := Nat.lt_size.mp (show x.size-1<x.size by omega)
  calc
    2^x.size = 2*2^(x.size-1) := by rw [← pow_succ',Nat.sub_add_cancel h]
    _ ≤ 2*x+1 := by omega

theorem sizePay (ar : r≤a) (hr : 0<r) : (a/r).size+r.size ≤ a.size+1 := by
  have q := Nat.size_pos.mpr (Nat.div_pos ar hr)
  have v := Nat.size_pos.mpr hr
  have u := Nat.mul_le_mul
    (Nat.lt_size.mp (show (a/r).size-1<(a/r).size by omega))
    (Nat.lt_size.mp (show r.size-1<r.size by omega))
  rw [← pow_add] at u
  have less := Nat.lt_size.mpr (u.trans (Nat.div_mul_le_self a r))
  omega

theorem afford (ar : r≤a) (hr : 0<r) :
    3+2*(a/r).size + mass r (a%r) ≤ mass a r := by
  have h := Nat.mod_lt a hr
  have pay := Nat.le_mul_of_pos_right r (Nat.div_pos ar hr)
  have e := Nat.mod_add_div a r
  have drop : (a%r).size<a.size :=
    Nat.lt_size.mpr ((expBound (a%r)).trans (by omega))
  have z := sizePay ar hr
  unfold mass
  omega

def advance (s : Pair) : Pair :=
  ⟨s.r,s.a%s.r,s.q,s.p+s.a/s.r*s.q,s.u,s.v+s.a/s.r*s.u,!s.up⟩

structure Valid (A R D : ℕ) (s : Pair) : Prop where
  ord : s.r≤s.a
  pos : 0<s.q
  cut : s.q≤D
  det : s.q*s.a+s.p*s.r=A
  orient : (s.up=true ∧ s.q*R=A*s.u+s.r ∧ A*s.v=s.p*R+s.a) ∨
    (s.up=false ∧ A*s.u=s.q*R+s.r ∧ s.p*R=A*s.v+s.a)

theorem determinant (h : Valid A R D s) : s.q*(s.a%s.r)+(advance s).q*s.r=A := by
  change s.q*(s.a%s.r)+(s.p+s.a/s.r*s.q)*s.r=A
  linarith only [h.det,congrArg (fun z : ℕ => s.q*z) (Nat.mod_add_div s.a s.r)]

theorem forward (h : Valid A R D s) (hr : 0<s.r) (ok : (advance s).q≤D) :
    Valid A R D (advance s) := by
  have t := Nat.mod_add_div s.a s.r
  have grow := Nat.mul_pos (Nat.div_pos h.ord hr) h.pos
  refine ⟨(Nat.mod_lt s.a hr).le,?_,ok,?_,?_⟩
  · change 0<s.p+s.a/s.r*s.q
    omega
  · exact (Nat.add_comm _ _).trans (determinant h)
  rcases h.orient with ⟨sg,cur,last⟩|⟨sg,cur,last⟩
  · right
    refine ⟨by simp [advance,sg],?_,cur⟩
    change A*(s.v+s.a/s.r*s.u)=(s.p+s.a/s.r*s.q)*R+s.a%s.r
    linarith only [last,t,congrArg (fun z : ℕ => s.a/s.r*z) cur]
  left
  refine ⟨by simp [advance,sg],?_,cur⟩
  change (s.p+s.a/s.r*s.q)*R=A*(s.v+s.a/s.r*s.u)+s.a%s.r
  linarith only [last,t,congrArg (fun z : ℕ => s.a/s.r*z) cur]

def emit (s : Pair) (t : ℕ) : Choice :=
  ⟨s.q,s.u,if s.up then s.r else 0,if s.up then 0 else s.r,t⟩

def charge (c : Choice) (t : ℕ) : Choice := ⟨c.q,c.u,c.e,c.f,t+c.steps⟩

def validChoice (A R D : ℕ) (c : Choice) : Prop :=
  Nearby A R D c.q c.u c.e c.f

theorem stop (h : Valid A R D s) (low : (D+1)*s.r≤A) (t : ℕ) :
    validChoice A R D (emit s t) := by
  rcases h.orient with ⟨sg,cur,_⟩|⟨sg,cur,_⟩
  · simpa [validChoice,emit,sg] using
      (show Nearby A R D s.q s.u s.r 0 from
        ⟨h.pos,by omega,fun _ => ⟨h.cut,by simpa using low⟩⟩)
  simpa [validChoice,emit,sg] using
    (show Nearby A R D s.q s.u 0 s.r from
      ⟨h.pos,by omega,fun _ => ⟨h.cut,by simpa using low⟩⟩)

def fare (s : Pair) := 3+2*(s.a/s.r).size

def run (D : ℕ) : ℕ → Pair → Choice
  | 0,s => emit s 0
  | k+1,s =>
    if s.r=0 then emit s 1
    else if D<(advance s).q then emit s (fare s)
    else charge (run D k (advance s)) (fare s)

theorem schedule (h : Valid A R D s) (enough : mass s.a s.r < fuel) :
    validChoice A R D (run D fuel s) ∧ (run D fuel s).steps≤mass s.a s.r+1 := by
  induction fuel generalizing s with
  | zero => omega
  | succ k ih =>
    rw [run]
    by_cases z : s.r=0
    · rw [ite_eq_left z]
      exact ⟨stop h (by rw [z,mul_zero];omega) 1,by change 1≤mass s.a s.r+1;omega⟩
    rw [ite_eq_right z]
    have hr := Nat.pos_of_ne_zero z
    have bill : fare s + mass (advance s).a (advance s).r ≤ mass s.a s.r :=
      afford h.ord hr
    by_cases over : D<(advance s).q
    · rw [ite_eq_left over]
      have edge := Nat.mul_le_mul_right s.r (show D+1≤(advance s).q from over)
      have det := determinant h
      exact ⟨stop h (by omega) _,by change fare s≤mass s.a s.r+1;omega⟩
    rw [ite_eq_right over]
    have fee : 0<fare s := by unfold fare;omega
    obtain ⟨c,time⟩ := ih (forward h hr (by omega)) (by omega)
    refine ⟨c,?_⟩
    change fare s + (run D k (advance s)).steps≤mass s.a s.r+1
    omega

def start (A R : ℕ) : Pair := ⟨A,R,0,1,1,0,true⟩

def choose (A R D : ℕ) : Choice :=
  if D<2 then ⟨1,0,R,0,1⟩
  else charge (run D (12*A.size+1) (start A R)) 1

theorem generated (rle : R≤A) :
    validChoice A R D (choose A R D) ∧ (choose A R D).steps≤12*A.size+2 := by
  unfold choose
  by_cases few : D<2
  · rw [ite_eq_left few]
    exact ⟨shortNearby A R D few,by change 1≤12*A.size+2;omega⟩
  rw [ite_eq_right few]
  have base : Valid A R D (start A R) :=
    ⟨rle,Nat.one_pos,by change 1≤D;omega,by simp [start],
      Or.inl ⟨rfl,by simp [start],by simp [start]⟩⟩
  have bound : mass (start A R).a (start A R).r≤12*A.size := by
    change 7*A.size+5*R.size≤12*A.size
    have v := Nat.size_le_size rle
    omega
  obtain ⟨c,time⟩ := schedule (fuel:=12*A.size+1) base (by omega)
  refine ⟨c,?_⟩
  change 1+(run D (12*A.size+1) (start A R)).steps≤12*A.size+2
  omega

theorem terminal (big : 1<n) (large : 64≤A) (budget : T^3≤A^4)
    (eq : n-1=A*C) (decomp : C=R+A*T) (rle : R≤A)
    (nonzero : W ≠ 0) (rows : Interval.Rows A W) :
    let c := choose A R (limit A T)
    n.Prime ↔ ¬Found A R T (limit A T) c.q c.u c.e c.f :=
  criterion big large budget eq decomp rle
    (generated (D:=limit A T) rle).1 nonzero rows

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Convergent
