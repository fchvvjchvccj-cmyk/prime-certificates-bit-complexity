import tools.e3.ForceLoop

/-! 三阶拒绝。字段以半个蒙哥马利指数缩放，平方输出直接检测加三后是否等于模数或其两倍。 -/
namespace BitRace.Replay.Composite.Third
open BitRace.EF.Criterion Sweep MulDigit LucasSweep
variable {K N n x z : ℕ}

abbrev Pair := Option (Fin 4 × Fin 4)
abbrev State := Bool → Pair
def scale (j : Bool) := if j then 2 else 1
def initial : State := fun _ => some (3,0)

def tick (K : ℕ) (j : Bool) (z n : ℕ) (s : Pair) : Pair := do
  let (a,b) ← s
  let u := z+a.val
  let v := scale j*n+b.val
  if u%2^K=v%2^K then
    some (⟨u/2^K%4,Nat.mod_lt _ (by decide)⟩,⟨v/2^K%4,Nat.mod_lt _ (by decide)⟩)
  else none

def holds (j : Bool) (z n : ℕ) : Pair → Prop
  | none => False
  | some (a,b) => z+a.val=scale j*n+b.val

theorem one (j : Bool) (z n : ℕ) (s : Pair) :
    holds j (z/2^K) (n/2^K) (tick K j (z%2^K) (n%2^K) s) ↔ holds j z n s := by
  cases s with
  | none => simp [tick,holds]
  | some h =>
    obtain ⟨a,b⟩ := h
    let B := 2^K
    have bp : 0 < B := by unfold B;positivity
    let u := z%B+a.val
    let v := scale j*(n%B)+b.val
    have zn := Nat.mod_lt z bp
    have nn := Nat.mod_lt n bp
    have bd1 : u/B < 4 := (Nat.div_lt_iff_lt_mul bp).mpr (by unfold u;omega)
    have bd2 : v/B < 4 := (Nat.div_lt_iff_lt_mul bp).mpr
      (by unfold v scale;split <;> omega)
    have eu : z+a.val = u%B+B*(z/B+u/B) := by
      have e := Nat.mod_add_div u B
      have g := Nat.mod_add_div z B
      unfold u at *
      linarith
    have ev : scale j*n+b.val = v%B+B*(scale j*(n/B)+v/B) := by
      have e := Nat.mod_add_div v B
      have g := congrArg (scale j * ·) (Nat.mod_add_div n B)
      unfold v at *
      linarith
    simp only [tick,Option.bind_eq_bind,Option.bind_some,holds]
    change holds j (z/B) (n/B) (if u%B=v%B then _ else _) ↔ _
    rw [eu,ev]
    split
    next e =>
      simp only [holds,e,
        Nat.add_left_cancel_iff,Nat.mul_right_inj bp.ne']
      change z/B+u/B%4=scale j*(n/B)+v/B%4 ↔ _
      rw [Nat.mod_eq_of_lt bd1,Nat.mod_eq_of_lt bd2]
    next e =>
      simp only [holds,false_iff]
      intro h
      exact e (by simpa [Nat.mod_mod] using congrArg (· % B) h)

def scan (d : Codec K) (dir : Bool) : Rule State (bits K) := fun s col =>
  let (z,n,_,_) := d.symm col
  if dir then (s,col) else (fun j => tick K j z.val n.val (s j),col)

theorem stream (d : Codec K) (s : State) (j : Bool) (hz : z < (2^K)^N) (hn : n < (2^K)^N) :
    holds j 0 0 ((walk (scan d false) s (ready d N z n)).1 j) ↔ holds j z n (s j) := by
  induction N generalizing s z n with
  | zero =>
    have ez : z=0 := by simpa using hz
    have en : n=0 := by simpa using hn
    subst z n
    rfl
  | succ N ih =>
    simp only [ready,walk,scan,Equiv.symm_apply_apply,Bool.false_eq_true,ite_false,digit]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ]))
      ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ]))]
    exact one j z n (s j)

def good : Pair → Bool
  | none => false
  | some (a,b) => a==b
def yes (s : State) := good (s false) || good (s true)

theorem check (d : Codec K) (hn : 3 ≤ n) (hz : z < 2*n) (fit : 4*n ≤ (2^K)^N) :
    yes (walk (scan d false) initial (ready d N z n)).1 = true ↔ z+3 ≡ 0 [MOD n] := by
  have iff (j : Bool) (s : Pair) : good s = true ↔ holds j 0 0 s := by
    cases s <;> simp [good,holds,Fin.ext_iff]
  rw [yes,Bool.or_eq_true,iff false,iff true,
    stream d _ _ (by omega) (by omega),stream d _ _ (by omega) (by omega),Nat.modEq_zero_iff_dvd]
  change z+3=1*n+0 ∨ z+3=2*n+0 ↔ _
  constructor
  · rintro (a|a)
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  rintro ⟨m,hm⟩
  have l : m<3 := Nat.lt_of_mul_lt_mul_left (a:=n) (by omega)
  interval_cases m <;> simp_all
  omega

abbrev ReadPC (K : ℕ) := PC State (bits K)
abbrev Addr (K : ℕ) (S : Type) := Place K ⊕ (ReadPC K ⊕ S)
variable {S : Type}
def finish (out : Bool → S) : ReadPC K → Addr K S
  | .done q => .inr (.inr (out (yes q)))
  | p => .inr (.inl p)
def enter : Place K → Addr K S
  | .done q => if q.mark then .inr (.inl (.enter false initial))
      else .inl (.enter false (boot false q.prior))
  | p => .inl p
def machine (d : Codec K) (out : Bool → S) (next : S → Cmd (Addr K S)) : Addr K S → Cmd (Addr K S)
  | .inl p => command (step d) enter p
  | .inr (.inl p) => command (scan d) (finish out) p
  | .inr (.inr s) => next s

def fee (K N : ℕ) := LucasSweep.bill K N + cost (bits K) N
theorem run (d : Codec K) (out : Bool → S) (next : S → Cmd (Addr K S))
    {u a b : Bits} {tree : Tree} (hn : 3 ≤ n) (ho : Odd n) (hN : 0 < N)
    (fit : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (r : ∀ z, z < 2*n → (2^K)^N*z ≡ x*x [MOD n] →
      Runs (machine d out next) (.inr (.inr (out (decide (z+3 ≡ 0 [MOD n]))))) u
        (stack (ready d N z n) a) b tree) :
    Runs (machine d out next) (enter (start K)) u (stack (ready d N x n) a) b
      (timed (fee K N) tree) := by
  have hw : Wired (machine d out next) d enter (.inr (.inl (.enter false initial))) := by
    refine ⟨?_,fun _ => rfl⟩
    intro p hp
    cases p with
    | done q => exact (hp q rfl).elim
    | _ => rfl
  have hc : Connected (machine d out next) (scan d) (finish out) := by
    intro p hp
    cases p with
    | done q => exact (hp q rfl).elim
    | _ => rfl
  rw [fee,timed_add]
  apply square hw hN ho fit hx
  intro z hz eq
  have a1 (s : State) (l : List (Column (bits K))) : (walk (scan d false) s l).2=l := by
    induction l generalizing s with
    | nil => rfl
    | cons c cs ih => simp [walk,scan,ih]
  have a2 (s : State) (l : List (Column (bits K))) : walk (scan d true) s l=(s,l) := by
    induction l with
    | nil => rfl
    | cons c cs ih => simp [walk,scan,ih]
  have len : (ready d N z n).length=N := by
    clear hn ho hN fit hx r hz eq
    induction N generalizing z n with
    | zero => rfl
    | succ N ih => simp [ready,ih]
  have hr := both_runs hc (ready d N z n) (q:=initial) (a:=a) (b:=b) (tree:=tree) (x:=u)
  rw [len] at hr
  apply hr
  have e := Bool.eq_iff_iff.mpr ((check d hn hz fit).trans decide_eq_true_iff.symm)
  simp only [both,a1,a2,Sweep.flip_flip,finish,e]
  exact r z hz eq

end BitRace.Replay.Composite.Third
