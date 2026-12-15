import BitRace.Replay.StretchPairedBatchedStack

/-!
Active hot frames: verify both matrix sweeps of the already linked program.
Observer words are rolling windows of actual input bits, not supplied leading
digits. Signed transfer uses the actual biased carry machine. The program,
real Replay semantics and clock are unchanged. No assumption about readback
is needed at a matrix boundary. The remaining exact-division rescue path,
the cold loader and the full E/F race are separate obligations.
-/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.Active

open Replay Convergent BatchedConvergent

variable {w d L A R D t i n H β : ℕ} {s u : Pair}

def chip (t x : ℕ) := x/2^t%2
def high (t a : ℕ) := (a%2^t).size
def age (d t : ℕ) := min (8*d+1) t
def roll (d t x : ℕ) := x%2^t*2^(8*d+1)/2^t
def held (d t a x : ℕ) := x%2^high t a/2^(high t a-(8*d+1))
def seen (d t a : ℕ) := (decide (8*d+1≤high t a)).toNat
def flag (d t : ℕ) := (decide (age d t=8*d+1)).toNat

theorem age_next (d t : ℕ) : min (8*d+1) (age d t+1)=age d (t+1) := by
  unfold age
  omega

theorem high_next (t a : ℕ) :
    high (t+1) a=if chip t a=1 then t+1 else high t a := by
  unfold high chip
  by_cases h : a/2^t%2=1
  · rw [ite_eq_left h]
    apply Nat.le_antisymm (Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
    apply Nat.lt_size.mpr
    rw [Nat.mod_pow_succ,h,Nat.mul_one]
    exact Nat.le_add_left _ _
  have zero : a/2^t%2=0 := by omega
  rw [ite_eq_right h,Nat.mod_pow_succ,zero,Nat.mul_zero,Nat.add_zero]

theorem seen_next (d t a : ℕ) :
    (if chip t a=1 then flag d (t+1) else seen d t a)=seen d (t+1) a := by
  by_cases e : chip t a=1
  · rw [ite_eq_left e,flag,seen,high_next,ite_eq_left e]
    have p : age d (t+1)=8*d+1 ↔ 8*d+1≤t+1 := by unfold age;omega
    simp only [p]
  rw [ite_eq_right e,seen,seen,high_next,ite_eq_right e]

theorem roll_succ (d t x : ℕ) :
    roll d t x/2+chip t x*2^(8*d)=roll d (t+1) x := by
  have e : x%2^(t+1)*2^(8*d+1)=
      x%2^t*2^(8*d+1)+2^(t+1)*(chip t x*2^(8*d)) := by
    rw [Nat.mod_pow_succ,chip,Nat.pow_succ,Nat.pow_succ]
    ring
  unfold roll
  rw [e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_div_eq_div_mul,
    Nat.pow_succ 2 t]

theorem roll_limit (d t x : ℕ) : roll d t x<2^(8*d+1) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr
  rw [Nat.mul_comm (2^(8*d+1))]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos t)) (Nat.two_pow_pos _)

theorem unshift (d t x : ℕ) :
    roll d t x/2^(8*d+1-age d t)=x%2^t/2^(t-(8*d+1)) := by
  unfold roll age
  rw [Nat.div_div_eq_div_mul,← pow_add]
  by_cases h : t≤8*d+1
  · rw [min_eq_right h,Nat.add_sub_of_le h,Nat.sub_eq_zero_of_le h,pow_zero,
      Nat.div_one,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have u : 8*d+1≤t := by omega
  rw [min_eq_left u,Nat.sub_self,Nat.add_zero]
  have eq : (2:ℕ)^t=2^(8*d+1)*2^(t-(8*d+1)) := by
    rw [← pow_add,Nat.add_sub_of_le u]
  have cancel (a : ℕ) : a*2^(8*d+1)/2^t=a/2^(t-(8*d+1)) := by
    rw [eq,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact cancel (x%2^t)

theorem held_next (d t a x : ℕ) :
    (if chip t a=1 then roll d (t+1) x/2^(8*d+1-age d (t+1)) else held d t a x)=
      held d (t+1) a x := by
  unfold held
  rw [high_next]
  by_cases h : chip t a=1
  · rw [ite_eq_left h,ite_eq_left h,unshift]
  rw [ite_eq_right h,ite_eq_right h]

theorem size_shift (a t : ℕ) : (a/2^t).size=a.size-t := by
  apply Nat.le_antisymm
  · rw [Nat.size_le,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add]
    exact Nat.size_le.mp (by omega)
  rw [Nat.sub_le_iff_le_add,Nat.size_le,pow_add,← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_size_self _

theorem finished_head (d t a x : ℕ) (ax : x≤a) (endA : a<2^t) :
    held d t a x=tiny (grain (2^d) a) x ∧ seen d t a=ulp (grain (2^d) a) := by
  have e : (2^d:ℕ)^8=2^(8*d) := by rw [← pow_mul,Nat.mul_comm]
  have q : high t a=a.size := by rw [high,Nat.mod_eq_of_lt endA]
  have z : a/2^(8*d)=0 ↔ a.size≤8*d := by
    rw [← Nat.size_eq_zero,size_shift,Nat.sub_eq_zero_iff_le]
  have b : x<2^a.size := ax.trans_lt (Nat.lt_size_self _)
  unfold held seen grain
  rw [q,Nat.mod_eq_of_lt b,e,size_shift]
  by_cases small : a/2^(8*d)=0
  · have h := z.mp small
    rw [ite_eq_left small,Nat.sub_eq_zero_of_le (by omega : a.size≤8*d+1),
      pow_zero,Nat.div_one,decide_eq_false (by omega : ¬8*d+1≤a.size)]
    exact ⟨rfl,rfl⟩
  have nz : 8*d+1≤a.size := lt_of_not_ge (mt z.mpr small)
  rw [ite_eq_right small,decide_eq_true nz,Nat.sub_sub,tiny,ulp,
    ite_eq_right (Nat.two_pow_pos _).ne',ite_eq_right (Nat.two_pow_pos _).ne']
  exact ⟨rfl,rfl⟩

def remain (t : ℕ) (x : Bank) : Bank := fun i => x i/2^t

theorem remain_succ (w t : ℕ) (x : Bank) :
    higher w (remain t x)=remain (t+w) x := by
  funext j
  change x j/2^t/2^w=x j/2^(t+w)
  rw [Nat.div_div_eq_div_mul,pow_add]

theorem chip_low (t : ℕ) (i w x : ℕ) (h : i<w) :
    chip i (x/2^t%2^w)=chip (t+i) x := by
  have wp : (2:ℕ)^w=2^i*(2*2^(w-(i+1))) := by
    rw [← pow_succ',← pow_add,show i+(w-(i+1)+1)=w by omega]
  unfold chip
  rw [wp,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul,← pow_add]

/-- Indices 0..5 are the age and the five running registers. The next
five freeze the a,r and D,p,q groups at the leader's last one. -/
def fill (tt a b c p q aa bb cc pp qq g f : ℕ) : Bank :=
  fun j => match j.val with
  | 0 => tt | 1 => a | 2 => b | 3 => c | 4 => p | 5 => q
  | 6 => aa | 7 => bb | 8 => cc | 9 => pp | 10 => qq
  | 11 => g | 12 => f | _ => 0

def book (d t : ℕ) (x : Bank) := fill (age d t)
  (roll d t (x 10)) (roll d t (x 11)) (roll d t (x 8))
  (roll d t (x 12)) (roll d t (x 4))
  (held d t (x 10) (x 10)) (held d t (x 10) (x 11))
  (held d t (x 8) (x 8)) (held d t (x 8) (x 12)) (held d t (x 8) (x 4))
  (seen d t (x 10)) (seen d t (x 8))

theorem book_start (d : ℕ) (x : Bank) : book d 0 x=blank := by
  have f : ∀ v, seen d 0 v=0 := by
    intro v
    simp [seen,high,Nat.mod_one]
  have u : ∀ a v, held d 0 a v=0 := by
    intro a v
    simp [held,high,Nat.mod_one]
  have g : ∀ v, roll d 0 v=0 := by intro v;simp [roll,Nat.mod_one]
  funext j
  simp only [book,g,f,u,age,min_eq_right (Nat.zero_le (8*d+1)),fill,blank]
  split <;> rfl

theorem book_bound (d t : ℕ) (x : Bank) (j : Lane) :
    book d t x j<2^(8*d+1) := by
  have a : age d t < 2^(8*d+1) := (min_le_left _ _).trans_lt Nat.lt_two_pow_self
  have c (n v : ℕ) : held d t n v < 2^(8*d+1) := by
    unfold held
    rw [← unshift]
    exact (Nat.div_le_self _ _).trans_lt (roll_limit _ _ _)
  have f (n : ℕ) : seen d t n < 2^(8*d+1) :=
    (Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow (by omega))
  unfold book fill
  split <;> first | exact a | exact roll_limit _ _ _ | exact c _ _ | exact f _ |
    exact Nat.two_pow_pos _

theorem book_keep (room : 2*d≤w) (t : ℕ) (x : Bank) :
    nums (lows (8*w+8) (book d t x))=book d t x := by
  funext j
  exact Nat.mod_eq_of_lt ((book_bound d t x j).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 8*d+1≤8*w+8)))

theorem sample_exact (d t i : ℕ) (x y : Bank) (eq : ∀ j, chip i (x j)=chip t (y j)) :
    sample d i x (book d t y)=book d (t+1) y := by
  let u (j : Lane) := roll d t (y j)/2+chip i (x j)*2^(8*d)
  let enough := min (8*d+1) (age d t+1)
  let locked (a j : Lane) :=
    if decide (chip i (x a)=1) then u j/2^(8*d+1-enough)
    else held d t (y a) (y j)
  let mark (a : Lane) :=
    if decide (chip i (x a)=1) then (decide (enough=8*d+1)).toNat else seen d t (y a)
  change fill enough (u 10) (u 11) (u 8) (u 12) (u 4) (locked 10 10) (locked 10 11)
    (locked 8 8) (locked 8 12) (locked 8 4) (mark 10) (mark 8)=_
  have r (j : Lane) : u j=roll d (t+1) (y j) := by
    unfold u
    rw [eq,roll_succ]
  have a : enough=age d (t+1) := age_next d t
  have l (j k : Lane) : locked j k=held d (t+1) (y j) (y k) := by
    unfold locked
    rw [eq]
    simp only [decide_eq_true_eq]
    rw [r,a,held_next]
  have m (j : Lane) : mark j=seen d (t+1) (y j) := by
    unfold mark
    rw [eq]
    simp only [decide_eq_true_eq]
    rw [a]
    exact seen_next d t (y j)
  rw [a,r,r,r,r,r,l,l,l,l,l,m,m]
  rfl

theorem column_exact (w d t : ℕ) (x : Bank) (k : ℕ) (small : k≤w) :
    Nat.rec (motive:=fun _ => Bank) (book d t x)
      (fun i c => sample d i (lower w (remain t x)) c) k = book d (t+k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sample d k (lower w (remain t x)) (Nat.rec (motive:=fun _ => Bank) (book d t x)
      (fun i c => sample d i (lower w (remain t x)) c) k)=_
    rw [ih (by omega)]
    exact sample_exact d (t+k) k _ x (fun j => chip_low t k w (x j) small)

theorem observer_result (d t : ℕ) (x : Bank) (s : Pair) (D : ℕ)
    (a : x 10=s.a) (b : x 11=s.r) (c : x 8=D) (p : x 12=s.p) (q : x 4=s.q)
    (ra : s.r≤s.a) (pq : s.p≤s.q) (qd : s.q≤D)
    (boundA : s.a<2^t) (boundD : D<2^t) :
    headTable d (book d t x)=compressed (2^d) D s := by
  obtain ⟨ea,ga⟩ := finished_head d t s.a s.a le_rfl boundA
  obtain ⟨eb,_⟩ := finished_head d t s.a s.r ra boundA
  obtain ⟨ec,gc⟩ := finished_head d t D D le_rfl boundD
  obtain ⟨ep,_⟩ := finished_head d t D s.p (pq.trans qd) boundD
  obtain ⟨eq,_⟩ := finished_head d t D s.q qd boundD
  change Head.mk (seen d t (x 10)) (seen d t (x 8)) (held d t (x 10) (x 10))
    (held d t (x 10) (x 11)) (held d t (x 8) (x 12))
    (held d t (x 8) (x 4)) (held d t (x 8) (x 8)) ident=_
  rw [a,b,c,p,q,ea,eb,ec,ep,eq,ga,gc,compressed]

/- A common lifting rule for sweeps with an explicit one-column output
delay. Relative to the actual finite-control table, a digit proof must
account for every reduction modulo the cache size. -/

def Plain (op : Op w) := ∀ x y, ahead op x y=x

def trans (d : ℕ) (op : Op w) (q : Cache w) (p : Option (Digits w)) (xs : Tape w) :=
  let y := EF09Sweep.flow (rule w d) ⟨op,q,p⟩ xs
  (depart d y.1,y.2)

def Fwd (d : ℕ) (op : Op w) (rel : ℕ → Bank → Bank → Bank → Prop) :=
  ∀ t r x y, rel t r x y →
    let z := localStep d r (lower w x) op
    rel (t+1) (lower (8*w+8) z.1) (higher w x) (higher w y) ∧ lower w z.2=lower w y

theorem straight (d : ℕ) (op : Op w) (plain : Plain op)
    (rel : ℕ → Bank → Bank → Bank → Prop) (go : Fwd d op rel) (port : Port w)
    (done : ∀ r x y, rel L r x y → returnTo d op r=port)
    (n t : ℕ) (count : t+n=L) (q : Cache w) (p : Option (Digits w))
    (x y : Bank) (h : rel t (nums q) x y) :
    trans d op q p (rows w n x)=(port,p.toList.map putCol ++ rows w n y) := by
  induction n generalizing t q p x y with
  | zero =>
    rw [Nat.add_zero] at count
    subst t
    have a := done _ _ _ h
    cases p with
    | none =>
      change (returnTo d op (nums q),[])=_
      rw [a]
      rfl
    | some v =>
      change (returnTo d op (nums q),[putCol (ahead op v (lows w blank))])=_
      rw [a,plain v _]
      rfl
  | succ n ih =>
    let u := localStep d (nums q) (lower w x) op
    let q₁ := lows (8*w+8) u.1
    obtain ⟨body,digit⟩ := go _ _ _ _ h
    have lineOut : lows w u.2=lows w y := by
      funext j
      exact Fin.ext (congrFun digit j)
    have move : (rule w d).step ⟨op,q,p⟩ (putCol (lows w x)) =
        (⟨op,q₁,some (lows w y)⟩,p.map putCol) := by
      change lineStep d ⟨op,q,p⟩ (putCol (lows w x))=_
      rw [lineStep,column_roundtrip]
      change (Control.mk op q₁ (some (lows w u.2)),
        p.map (fun v => putCol (ahead op v (lows w x))))=_
      rw [lineOut]
      cases p with
      | none => rfl
      | some v =>
        change (_,some (putCol (ahead op v (lows w x))))=_
        rw [plain v _]
        rfl
    have next := ih (t+1) (by omega) q₁ (some (lows w y)) (higher w x) (higher w y) body
    have cut : trans d op q p (rows w (n+1) x) =
        let b := trans d op q₁ (some (lows w y)) (rows w n (higher w x))
        (b.1,p.toList.map putCol ++ b.2) := by
      unfold trans
      rw [rows,EF09Sweep.flow,move]
      cases p <;> rfl
    rw [cut,next]
    rfl

def Watching (w d : ℕ) (z : Bank) (t : ℕ) (r x y : Bank) :=
  r=book d (w*t) z ∧ x=remain (w*t) z ∧ y=x

theorem watch_forward (room : 2*d≤w) (z : Bank) (up : Bool) :
    Fwd d (.observe up : Op w) (Watching w d z) := by
  intro t r x y h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨⟨?_,?_,rfl⟩,?_⟩
  · change lower (8*w+8) (Nat.rec (motive:=fun _ => Bank) (book d (w*t) z)
      (fun i r => sample d i (lower w (remain (w*t) z)) r) w)=book d (w*(t+1)) z
    rw [column_exact _ _ _ _ _ le_rfl,Nat.mul_succ]
    exact book_keep room _ _
  · rw [Nat.mul_succ,remain_succ]
  funext j
  exact Nat.mod_mod _ _

theorem observe (room : 2*d≤w) (z : Bank) (up : Bool) (L : ℕ) :
    swept d (.observe up) (rows w L z) =
      (.scan (.transfer up (chooseTile w d (book d (w*L) z))),rows w L z) := by
  have plain : Plain (.observe up : Op w) := fun _ _ => rfl
  let port : Port w := .scan (.transfer up (chooseTile w d (book d (w*L) z)))
  have last : ∀ r x y, Watching w d z L r x y → returnTo d (.observe up : Op w) r=port := by
    intro r x y h
    rw [h.1]
    rfl
  have initial : Watching w d z 0 (nums (lows (8*w+8) blank)) z z := by
    refine ⟨?_,?_,rfl⟩
    · rw [Nat.mul_zero,book_start]
      funext j
      exact Nat.zero_mod _
    rw [Nat.mul_zero]
    funext j
    exact (Nat.div_one _).symm
  exact straight d (.observe up) plain _ (watch_forward room z up) port last
    L 0 (Nat.zero_add L) (lows _ blank) none z z initial

/- Bias is 2β. The same scalar lemma handles a signed difference and
a sum. The guard against truncated subtraction is proved before reducing
the output digit; using mod β alone would not identify the next carry. -/

def Conserved (β c pos neg y : ℕ) := c≤4*β ∧ c+pos=2*β+neg+y

def valueAt (β c p n : ℕ) := c+2*β*(β-1)+p-n

theorem step_value {c p n p' n' y : ℕ} (hb : 0<β)
    (limit : p≤2*β*(β-1)) (debt : n≤β*(β-1))
    (state : Conserved β c (p+β*p') (n+β*n') y) :
    valueAt β c p n%β=y%β ∧
      Conserved β (valueAt β c p n/β) p' n' (y/β) := by
  obtain ⟨cap,h⟩ := state
  have nonneg : n ≤ c+2*β*(β-1)+p := by
    rw [Nat.mul_assoc]
    omega
  have e : valueAt β c p n+n=c+2*β*(β-1)+p := Nat.sub_add_cancel nonneg
  have pad : 2*β*(β-1)+2*β=2*β*β := by
    rw [← Nat.mul_succ]
    exact congrArg (fun j => 2*β*j) (Nat.sub_add_cancel hb)
  have cut : valueAt β c p n+β*p'=y+β*(2*β+n') := by
    linarith only [h,e,pad]
  have bound : valueAt β c p n≤4*β*β := by
    linarith only [cap,e,pad,limit,Nat.zero_le n]
  have hi : valueAt β c p n/β≤4*β := by
    exact (Nat.div_le_div_right bound).trans (Nat.mul_div_cancel _ hb).le
  have residue := congrArg (· % β) cut
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at residue
  have top := congrArg (· / β) cut
  rw [Nat.add_mul_div_left _ _ hb,Nat.add_mul_div_left _ _ hb,Nat.add_comm (y/β)] at top
  exact ⟨residue,hi,top⟩

theorem split_term (β a x : ℕ) :
    a*x=a*(x%β)+β*(a*(x/β)) := by
  calc
    _ = a*(x%β+β*(x/β)) := congrArg (a*·) (Nat.mod_add_div _ _).symm
    _ = _ := by ring

theorem small_term {a : ℕ} (hb : 0<β) (h : a≤β) (x : ℕ) :
    a*(x%β)≤β*(β-1) :=
  Nat.mul_le_mul h (Nat.le_sub_one_of_lt (Nat.mod_lt _ hb))

def Polar (β c : ℕ) (up : Bool) (i x j y z : ℕ) :=
  Conserved β c (if up then i*x else j*y) (if up then j*y else i*x) z

def Both (β c i x j y z : ℕ) := Conserved β c (i*x+j*y) 0 z

def polarWord (β c : ℕ) (up : Bool) (i x j y : ℕ) :=
  valueAt β c (if up then i*(x%β) else j*(y%β)) (if up then j*(y%β) else i*(x%β))

def bothWord (β c i x j y : ℕ) := c+2*β*(β-1)+(i*(x%β)+j*(y%β))

theorem positive_step {c i j x y z : ℕ} (hb : 0<β) (hi : i≤β) (hj : j≤β)
    (h : Conserved β c (i*x) (j*y) z) :
    valueAt β c (i*(x%β)) (j*(y%β))%β=z%β ∧
      Conserved β (valueAt β c (i*(x%β)) (j*(y%β))/β) (i*(x/β)) (j*(y/β)) (z/β) := by
  have p := small_term hb hi x
  rw [split_term β i x,split_term β j y] at h
  exact step_value hb (p.trans (by rw [Nat.mul_assoc];omega)) (small_term hb hj y) h

theorem polar_step {c i j x y z : ℕ} {up : Bool} (hb : 0<β) (hi : i≤β) (hj : j≤β)
    (h : Polar β c up i x j y z) :
    polarWord β c up i x j y%β=z%β ∧
      Polar β (polarWord β c up i x j y/β) up i (x/β) j (y/β) (z/β) := by
  cases up with
  | false => exact positive_step hb hj hi h
  | true => exact positive_step hb hi hj h

theorem both_step {c i j x y z : ℕ} (hb : 0<β) (hi : i≤β) (hj : j≤β)
    (h : Both β c i x j y z) :
    bothWord β c i x j y%β=z%β ∧
      Both β (bothWord β c i x j y/β) i (x/β) j (y/β) (z/β) := by
  have lim : i*(x%β)+j*(y%β)≤2*β*(β-1) := by
    rw [Nat.mul_assoc,two_mul]
    exact Nat.add_le_add (small_term hb hi x) (small_term hb hj y)
  have u : i*x+j*y=i*(x%β)+j*(y%β)+β*(i*(x/β)+j*(y/β)) := by
    rw [split_term β i x,split_term β j y]
    ring
  unfold Both at h
  rw [u,show 0=0+β*0 by simp] at h
  exact step_value hb lim (Nat.zero_le _) h

theorem cache_room (w : ℕ) : 4*2^w<2^(8*w+8) := by
  have h : 4*2^w < 2^(w+3) := by
    rw [pow_add,show (2:ℕ)^3=8 by decide]
    have p := Nat.two_pow_pos w
    omega
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- All non-live lanes, including scratch left by an exact division,
are passed literally through an active jump. -/
def putSix (x : Bank) (a b p q v u : ℕ) : Bank :=
  fun j => match j.val with
  | 10 => a | 11 => b | 12 => p | 4 => q | 13 => v | 5 => u | _ => x j

def install (x : Bank) (s : Pair) := putSix x s.a s.r s.p s.q s.v s.u

theorem six_map (f : ℕ → ℕ) (x : Bank) (a b p q v u : ℕ) :
    (fun j => f (putSix x a b p q v u j)) =
      putSix (fun j => f (x j)) (f a) (f b) (f p) (f q) (f v) (f u) := by
  funext j
  unfold putSix
  split <;> rfl

theorem six_mod (w : ℕ) (x : Bank) (a b p q v u : ℕ) :
    lower w (putSix x a b p q v u) =
      putSix (lower w x) (a%2^w) (b%2^w) (p%2^w) (q%2^w) (v%2^w) (u%2^w) :=
  six_map (· % 2^w) x a b p q v u

theorem six_div (w : ℕ) (x : Bank) (a b p q v u : ℕ) :
    higher w (putSix x a b p q v u) =
      putSix (higher w x) (a/2^w) (b/2^w) (p/2^w) (q/2^w) (v/2^w) (u/2^w) :=
  six_map (· / 2^w) x a b p q v u

def Stable (x y : Bank) := y=putSix x (y 10) (y 11) (y 12) (y 4) (y 13) (y 5)

theorem install_stable (x : Bank) (s u : Pair) : Stable (install x s) (install x u) := by
  change putSix x u.a u.r u.p u.q u.v u.u=putSix (install x s) u.a u.r u.p u.q u.v u.u
  funext j
  obtain ⟨j,hj⟩ := j
  interval_cases j <;> rfl

theorem stable_next {x y : Bank} (fix : Stable x y) (w : ℕ) :
    Stable (higher w x) (higher w y) := by
  have eq := congrArg (higher w) fix
  rw [six_div] at eq
  exact eq

def fromCache (w : ℕ) (r : Bank) (j : Lane) := if r 0=0 then 2*2^w else r j

def Balance (m : Tile w) (r x y : Bank) :=
  Stable x y ∧
  Polar (2^w) (fromCache w r 1) m.up m.i.val (x 10) m.j.val (x 11) (y 10) ∧
  Polar (2^w) (fromCache w r 2) m.up m.l.val (x 11) m.k.val (x 10) (y 11) ∧
  Both (2^w) (fromCache w r 3) m.i.val (x 12) m.j.val (x 4) (y 12) ∧
  Both (2^w) (fromCache w r 4) m.k.val (x 12) m.l.val (x 4) (y 4) ∧
  Both (2^w) (fromCache w r 5) m.i.val (x 13) m.j.val (x 5) (y 13) ∧
  Both (2^w) (fromCache w r 6) m.k.val (x 13) m.l.val (x 5) (y 5)

theorem keep_carry (w : ℕ) (r : Bank) (tag : r 0=1)
    (j : Lane) (b : r j≤4*2^w) :
    fromCache w (lower (8*w+8) r) j = r j := by
  have one : 1<2^(8*w+8) := Nat.one_lt_two_pow (by omega)
  rw [fromCache,lower,tag,Nat.mod_eq_of_lt one,
    ite_eq_right (by decide : ¬(1:ℕ)=0)]
  exact Nat.mod_eq_of_lt (b.trans_lt (cache_room w))

theorem balance_step (m : Tile w) (r x y : Bank) (h : Balance m r x y) :
    let t := signs m (lower w x) r
    Balance m (lower (8*w+8) t.1) (higher w x) (higher w y) ∧ lower w t.2=lower w y := by
  let β := 2^w
  let x₁ := polarWord β (fromCache w r 1) m.up m.i.val (x 10) m.j.val (x 11)
  let x₂ := polarWord β (fromCache w r 2) m.up m.l.val (x 11) m.k.val (x 10)
  let x₃ := bothWord β (fromCache w r 3) m.i.val (x 12) m.j.val (x 4)
  let x₄ := bothWord β (fromCache w r 4) m.k.val (x 12) m.l.val (x 4)
  let x₅ := bothWord β (fromCache w r 5) m.i.val (x 13) m.j.val (x 5)
  let x₆ := bothWord β (fromCache w r 6) m.k.val (x 13) m.l.val (x 5)
  have hb := Nat.two_pow_pos w
  have hi := Nat.le_of_lt_succ m.i.isLt
  have hj := Nat.le_of_lt_succ m.j.isLt
  have hk := Nat.le_of_lt_succ m.k.isLt
  have hl := Nat.le_of_lt_succ m.l.isLt
  obtain ⟨st,a,b,p,q,v,u⟩ := h
  obtain ⟨a₀,a₁⟩ := polar_step hb hi hj a
  obtain ⟨b₀,b₁⟩ := polar_step hb hl hk b
  obtain ⟨p₀,p₁⟩ := both_step hb hi hj p
  obtain ⟨q₀,q₁⟩ := both_step hb hk hl q
  obtain ⟨v₀,v₁⟩ := both_step hb hi hj v
  obtain ⟨u₀,u₁⟩ := both_step hb hk hl u
  let c := (signs m (lower w x) r).1
  have stable : c 0=1 := rfl
  refine ⟨⟨stable_next st w,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [keep_carry w c stable 1 a₁.1]
    exact a₁
  · rw [keep_carry w c stable 2 b₁.1]
    exact b₁
  · rw [keep_carry w c stable 3 p₁.1]
    exact p₁
  · rw [keep_carry w c stable 4 q₁.1]
    exact q₁
  · rw [keep_carry w c stable 5 v₁.1]
    exact v₁
  · rw [keep_carry w c stable 6 u₁.1]
    exact u₁
  have left : (signs m (lower w x) r).2=putSix (lower w x) x₁ x₂ x₃ x₄ x₅ x₆ := rfl
  have right := congrArg (lower w) st
  rw [six_mod] at right
  have same : lower w (lower w x)=lower w x := by
    funext i
    exact Nat.mod_mod _ _
  rw [left,six_mod,same,a₀,b₀,p₀,q₀,v₀,u₀]
  exact right.symm

def ExactTile (m : Tile w) (v : BatchedConvergent.Matrix) :=
  m.i.val=v.i ∧ m.j.val=v.j ∧ m.k.val=v.k ∧ m.l.val=v.l ∧ m.up=v.up

theorem balance_begin {m : Tile w} {v : BatchedConvergent.Matrix}
    (fit : ExactTile m v) (link : BatchedConvergent.Linked v s u) (x : Bank) :
    Balance m blank (install x s) (install x u) := by
  obtain ⟨hi,hj,hk,hl,hup⟩ := fit
  have c (j : Lane) : fromCache w blank j=2*2^w := rfl
  have plus {a b : ℕ} (e : a=b) :
      Conserved (2^w) (2*2^w) a 0 b := ⟨by omega,by rw [e,Nat.add_zero]⟩
  have minus {a b z : ℕ} (e : a=b+z) :
      Conserved (2^w) (2*2^w) a b z := ⟨by omega,by rw [e,Nat.add_assoc]⟩
  refine ⟨install_stable _ _ _,?_,?_,?_,?_,?_,?_⟩
  · rw [Polar,hi,hj,hup,c]
    rcases link.pol with ⟨e,a,_,_⟩|⟨e,a,_,_⟩
    · rw [e]
      exact minus a
    rw [e]
    exact minus a
  · rw [Polar,hl,hk,hup,c]
    rcases link.pol with ⟨e,_,b,_⟩|⟨e,_,b,_⟩
    · rw [e]
      exact minus b
    rw [e]
    exact minus b
  · rw [Both,hi,hj,c]
    exact plus link.p
  · rw [Both,hk,hl,c]
    exact plus link.q
  · rw [Both,hi,hj,c]
    exact plus link.v
  · rw [Both,hk,hl,c]
    exact plus link.u

def outputPC (w d : ℕ) (v : BatchedConvergent.Matrix) (s : Pair) : Port w :=
  if 2^d≤v.l then .scan (.observe s.up) else .beginAt (s.up,3)

theorem transfer {m : Tile w} {v : BatchedConvergent.Matrix}
    (fit : ExactTile m v) (link : BatchedConvergent.Linked v s u) (x : Bank) (d L : ℕ) :
    swept d (.transfer s.up m) (rows w L (install x s)) =
      (outputPC w d v u,rows w L (install x u)) := by
  have plain : Plain (.transfer s.up m) := fun _ _ => rfl
  let rel := fun (_ : ℕ) => Balance m
  have go : Fwd d (.transfer s.up m) rel := by
    intro _ r a b h
    exact balance_step m r a b h
  have out : (if m.up then s.up else !s.up)=u.up := by
    rw [fit.2.2.2.2]
    rcases link.pol with ⟨e,_,_,z⟩|⟨e,_,_,z⟩ <;> rw [e] <;> exact z.symm
  have done : ∀ r a b, rel L r a b →
      returnTo d (.transfer s.up m) r=outputPC w d v u := by
    intro r a b _
    rw [returnTo,outputPC,fit.2.2.2.1,out]
  have beginEq : rel 0 (nums (lows (8*w+8) blank)) (install x s) (install x u) := by
    have eq : nums (lows (8*w+8) blank)=blank := by funext i;exact Nat.zero_mod _
    rw [eq]
    exact balance_begin fit link x
  exact straight d _ plain rel go _ done L 0 (Nat.zero_add L) _ none _ _ beginEq

/- Composition without any per-jump checker. The raw bank y can have
arbitrary contents in the eleven scratch lanes. Its live fields are
replaced by the mathematical row; only the outside lanes are constrained. -/

def Outside (r y : Bank) : Prop :=
  ∀ i, clearAt i≠true → i≠4 → i≠5 → y i=r i

theorem outside_registers (r : Bank) (s : Pair) : Outside r (registers r s) := by
  intro i h a b
  rw [registers,configure,ite_eq_right a,ite_eq_right b,ite_eq_right h]

theorem install_registers (r : Bank) (s : Pair) : install (registers r s) s=registers r s := by
  funext j
  obtain ⟨j,hj⟩ := j
  interval_cases j <;> rfl

variable {r y y' : Bank}

theorem outside_live (ok : Outside r y) (s : Pair) (i : Lane) (e : clearAt i≠true) :
    install y s i=registers r s i := by
  by_cases a : i=4
  · subst i;rfl
  by_cases b : i=5
  · subst i;rfl
  have h := ok i e a b
  rw [registers,configure,ite_eq_right a,ite_eq_right b,ite_eq_right e,← h]
  obtain ⟨i,hi⟩ := i
  interval_cases i <;> first | rfl | exact (e rfl).elim | exact (a rfl).elim | exact (b rfl).elim

theorem final_erase (ok : Outside r y) (s : Pair) :
    lastRow s.up (install y s)=written r (words (Convergent.emit s 0)) := by
  rw [← finish_registers r s]
  funext i
  have same : install y s 11=registers r s 11 := rfl
  unfold lastRow
  rw [same]
  by_cases e : clearAt i=true
  · rw [ite_eq_left e,ite_eq_left e]
  rw [outside_live ok s i e]

theorem ordered_path (v : Valid A R D s) (o : Ordered s) (h : Path D s u) :
    Ordered u := by
  induction h with
  | same => exact o
  | cons hr ok _ ih =>
    exact ih (forward v hr ok) (trial_order o v hr).1

theorem observe_head (hot : Hot w d L r) (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s)
    (o : Ordered s) :
    chooseTile w d (book d (w*L) (install y s))=tile w (readHead (2^d) (r 8) s).mat := by
  have hh : s.a≤r 1 := (Nat.le_mul_of_pos_left _ h.pos).trans
    ((Nat.le_add_right _ _).trans_eq h.det)
  have bound (j : Lane) : r j<2^(w*L) := by rw [pow_mul];exact hot.bounded _
  apply tile_exact
  exact observer_result d (w*L) (install y s) s (r 8) rfl rfl
    (ext 8 (by decide) (by decide) (by decide)) rfl rfl h.ord o.1 h.cut
    (hh.trans_lt (bound 1)) (bound 8)

def beats : List Cue → List Beat
  | [] => []
  | c::cs => c.beats ++ beats cs

def Passage (d : ℕ) (cs : List Cue) (t u : Snap w) :=
  fits d (beats cs) t=true ∧ play d (beats cs) t=u

theorem beats_concat (cs vs : List Cue) : beats (cs++vs)=beats cs++beats vs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,beats,ih,beats,List.append_assoc]

theorem play_concat (d : ℕ) (a b : List Beat) (t : Snap w) :
    play d (a++b) t=play d b (play d a t) := by
  induction a generalizing t with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,play,play,ih]

theorem fit_concat (d : ℕ) (a b : List Beat) (t : Snap w) :
    fits d (a++b) t=true ↔ fits d a t=true ∧ fits d b (play d a t)=true := by
  induction a generalizing t with
  | nil => simp [fits,play]
  | cons c cs ih =>
    rw [List.cons_append,fits,fits,Bool.and_eq_true,Bool.and_eq_true,ih,play,and_assoc]

theorem same_fee (w B : ℕ) (cs : List Cue) : fee w B (beats cs)=debit w B cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [beats,fee_append,ih]
    rfl

theorem Passage.same (d : ℕ) (a : Snap w) : Passage d [] a a := ⟨rfl,rfl⟩

theorem Passage.thenDo {cs vs : List Cue} {a b c : Snap w}
    (u : Passage d cs a b) (v : Passage d vs b c) : Passage d (cs++vs) a c := by
  rw [Passage,beats_concat,play_concat,fit_concat,u.2]
  exact ⟨⟨u.1,v.1⟩,v.2⟩

def atRow (w L : ℕ) (y : Bank) (s : Pair) (pc : Port w) : Snap w :=
  ⟨pc,rows w L (install y s),none⟩

def park (w L : ℕ) (y : Bank) (s : Pair) (stop : Bool) :=
  atRow w L y s (.scan (if stop=true ∨ s.r=0 then .finish s.up else .observe s.up))

def inbound (w L : ℕ) (y : Bank) (k : ℕ) (s : Pair) :=
  if s.r=0 then park w L y s true else
  if k=0 then park w L y s false else atRow w L y s (.beginAt (s.up,⟨min 3 k,by omega⟩))

theorem two_turns {p q : Op w} {b : Port w} {xs ys zs : Tape w}
    (first : swept d p xs=(.scan q,ys)) (second : swept d q ys=(b,zs)) (u : Pair) :
    Passage d [.jump u] ⟨.scan p,xs,none⟩ ⟨b,zs,none⟩ := by
  have one : pulse d ⟨.scan p,xs,none⟩=(some .turn,⟨.scan q,ys,none⟩) := by
    simp only [pulse,first]
  have two : pulse d ⟨.scan q,ys,none⟩=(some .turn,⟨b,zs,none⟩) := by
    simp only [pulse,second]
  change fits d [.turn,.turn] _=true ∧ play d [.turn,.turn] _=_
  simp [fits,play,one,two]

theorem jump (hot : Hot w d L r) (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s)
    (o : Ordered s) (live : 0<s.r) :
    let v := (readHead (2^d) (r 8) s).mat
    Passage d [.jump (v.apply s)] (park w L y s false)
      (atRow w L y (v.apply s) (outputPC w d v (v.apply s))) := by
  have hz : 4≤(2:ℕ)^d := Nat.pow_le_pow_right (n:=2) (by decide) hot.digits
  obtain ⟨aligned,_,_⟩ := read_correct h live hz
  let v := (readHead (2^d) (r 8) s).mat
  have fit : ExactTile (tile w v) v := tile_fits hot.digits hot.room h live
  have f := observe hot.room (install y s) s.up L
  rw [observe_head hot ext h o] at f
  have g := transfer fit aligned.anchor y d L
  have startPC : park w L y s false=atRow w L y s (.scan (.observe s.up)) := by
    rw [park,ite_eq_right (by simp [live.ne'])]
  change Passage d [.jump (v.apply s)] (park w L y s false) _
  rw [startPC]
  exact two_turns f g (v.apply s)

/-- Outstanding local obligation. Execute ONE exact quotient at a valid
live row, with at most two more rescue slots. No jump, initial sweep,
terminal sweep, caller, Runs assertion, timer or bound appears in it.
The returned dirty bank is existential; only outside lanes are fixed. -/
def SingleDigit (w d L : ℕ) (r : Bank) : Prop :=
  ∀ (y : Bank) (s : Pair) (j : ℕ), Outside r y → Valid (r 1) (r 2) (r 8) s →
    Ordered s → 0<s.r → j<3 →
    ∃ z, Outside r z ∧
      if (advance s).q≤r 8 then
        Passage d [.digit (advance s) (extra w (s.a/s.r)) false] (inbound w L y (j+1) s)
          (inbound w L z j (advance s))
      else
        Passage d [.digit s (extra w (s.a/s.r)) true] (inbound w L y (j+1) s)
          (park w L z s true)

theorem fallback (digit : SingleDigit w d L r) (n : ℕ) (small : n≤3)
    (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s) (o : Ordered s) :
    ∃ z, Outside r z ∧
      Passage d (chaseMap (r 8) w n s) (inbound w L y n s)
        (park w L z (chase (r 8) w n s).row (chase (r 8) w n s).done) := by
  induction n generalizing y s with
  | zero =>
    refine ⟨y,ext,?_⟩
    by_cases v : s.r=0
    · rw [chaseMap,inbound,chase,ite_eq_left v,ite_eq_left v]
      exact Passage.same _ _
    rw [chaseMap,inbound,chase,ite_eq_right v,ite_eq_right v,ite_eq_left rfl]
    exact Passage.same _ _
  | succ n ih =>
    by_cases v : s.r=0
    · refine ⟨y,ext,?_⟩
      rw [chaseMap,inbound,chase,ite_eq_left v,ite_eq_left v,ite_eq_left v]
      exact Passage.same _ _
    have live := Nat.pos_of_ne_zero v
    obtain ⟨z,out,step⟩ := digit y s n ext h o live small
    rw [chaseMap,chase,ite_eq_right v,ite_eq_right v]
    by_cases ok : (advance s).q≤r 8
    · rw [ite_eq_left ok] at step
      rw [ite_eq_left ok,ite_eq_left ok]
      obtain ⟨t,e,g⟩ := ih (by omega) out (forward h live ok) (trial_order o h live).1
      exact ⟨t,e,step.thenDo g⟩
    rw [ite_eq_right ok] at step
    rw [ite_eq_right ok,ite_eq_right ok]
    exact ⟨z,out,step⟩

theorem handoff (hot : Hot w d L r) (digit : SingleDigit w d L r)
    (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s) (o : Ordered s) :
    ∃ z, Outside r z ∧ Passage d (stageMap (r 8) (2^d) w s) (park w L y s false)
      (park w L z (stage (r 8) (2^d) w s).row (stage (r 8) (2^d) w s).done) := by
  by_cases gone : s.r=0
  · refine ⟨y,ext,?_⟩
    rw [stageMap,stage,ite_eq_left gone,ite_eq_left gone]
    change Passage d [] (park w L y s false) (park w L y s true)
    have eq : park w L y s false=park w L y s true := by simp [park,gone]
    rw [eq]
    exact Passage.same _ _
  have live := Nat.pos_of_ne_zero gone
  have hz : 4≤(2:ℕ)^d := Nat.pow_le_pow_right (n:=2) (by decide) hot.digits
  obtain ⟨data,_,_⟩ := read_correct h live hz
  let v := (readHead (2^d) (r 8) s).mat
  let u := v.apply s
  have start : Passage d [.jump u] (park w L y s false) (atRow w L y u (outputPC w d v u)) :=
    jump hot ext h o live
  have nonzero : u.r≠0 := data.live.ne'
  simp only [stageMap,stage,ite_eq_right gone]
  by_cases big : 2^d≤v.l
  · have exit : atRow w L y u (outputPC w d v u)=park w L y u false := by
      rw [outputPC,ite_eq_left big,park,ite_eq_right (by simp [nonzero])]
    rw [exit] at start
    rw [ite_eq_left big,ite_eq_left big]
    exact ⟨y,ext,start⟩
  have exit : atRow w L y u (outputPC w d v u)=inbound w L y 3 u := by
    rw [outputPC,ite_eq_right big,inbound,ite_eq_right nonzero,
      ite_eq_right (by decide : ¬(3:ℕ)=0)]
    rfl
  rw [exit] at start
  obtain ⟨t,g,next⟩ := fallback digit 3 le_rfl ext data.inv (ordered_path h o data.line)
  rw [ite_eq_right big,ite_eq_right big]
  exact ⟨t,g,start.thenDo next⟩

theorem complete_route (hot : Hot w d L r) (digit : SingleDigit w d L r)
    (n : ℕ) (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s) (o : Ordered s) :
    ∃ z, Outside r z ∧ Passage d (routeMap (r 8) (2^d) w n s) (park w L y s false)
      (park w L z (route (r 8) (2^d) w n s).row (route (r 8) (2^d) w n s).done) := by
  induction n generalizing y s with
  | zero => exact ⟨y,ext,Passage.same _ _⟩
  | succ n ih =>
    have hz : 4≤(2:ℕ)^d := Nat.pow_le_pow_right (n:=2) (by decide) hot.digits
    obtain ⟨a,_⟩ := stage_correct h hz hot.cutoff w
    obtain ⟨z,g,first⟩ := handoff hot digit ext h o
    rw [routeMap,route]
    by_cases stop : (stage (r 8) (2^d) w s).done=true
    · rw [ite_eq_left stop,ite_eq_left stop,List.append_nil]
      exact ⟨z,g,first⟩
    have step := Bool.eq_false_iff.mpr stop
    rw [step] at first
    obtain ⟨t,e,tail⟩ := ih g a.inv (ordered_path h o a.path)
    rw [ite_eq_right stop,ite_eq_right stop]
    exact ⟨t,e,first.thenDo tail⟩

variable {S : Type} {P : S → Cmd S} {ι : Site w → S} {exit : S}
  {x a b : Bits} {tree : Tree}

theorem pass_run {cs : List Cue} {t v : Snap w}
    (h : BatchedStack.Linked d P ι exit) (go : Passage d cs t v)
    (r0 : Point P ι exit v x a b tree) :
    Point P ι exit t x a b (timed (debit w (span w t.cs.length) cs) tree) := by
  rw [← same_fee]
  exact play_run h _ t go.1 (by rw [go.2];exact r0)

/-- Unconditional real double sweep from any admissible live state,
including an arbitrary dirty scratch bank and two arbitrary suffixes. -/
theorem jump_run (link : BatchedStack.Linked d P ι exit) (hot : Hot w d L r)
    (ext : Outside r y) (h : Valid (r 1) (r 2) (r 8) s) (o : Ordered s) (live : 0<s.r)
    (tail : Point P ι exit (atRow w L y ((readHead (2^d) (r 8) s).mat.apply s)
      (outputPC w d (readHead (2^d) (r 8) s).mat ((readHead (2^d) (r 8) s).mat.apply s)))
      x a b tree) :
    Point P ι exit (park w L y s false) x a b (timed (8*span w L) tree) := by
  have pr := pass_run link (jump hot ext h o live) tail
  have len : (park w L y s false).cs.length=L := row_count _ _ _
  rw [len] at pr
  have cost (j : Pair) : debit w (span w L) [.jump j]=8*span w L := by
    change 4*span w L+(4*span w L+0)+0=_
    omega
  rw [cost] at pr
  exact pr

theorem send_home (h : BatchedStack.Linked d P ι exit) (ok : Outside r y)
    (tail : Runs P exit x (stack (rows w L (written r (words (Convergent.emit s 0)))) a)
      b tree) :
    Point P ι exit (park w L y s true) x a b (timed (4*span w L) tree) := by
  have ret : swept d (.finish s.up) (rows w L (install y s)) =
      (.exit,rows w L (written r (words (Convergent.emit s 0)))) := by
    rw [finish_swept,final_rows,final_erase ok]
  have k := sweep (x:=x) (a:=a) (b:=b) (tree:=tree) h (.finish s.up)
    (rows w L (install y s)) (by rw [ret];exact tail)
  rw [row_count] at k
  rw [park,ite_eq_left (Or.inl rfl)]
  exact k

theorem task_route (hot : Hot w d L r) (digit : SingleDigit w d L r)
    (big : 2≤r 8) :
    ∃ z, Outside r z ∧ Passage d (script d w (r 1) (r 2) (r 8)) (ready d w L r)
      (park w L z (journey d w (r 1) (r 2) (r 8)).row true) := by
  let s := start (r 1) (r 2)
  have st : ready d w L r=park w L (registers r s) s false := by
    rw [hot_ready hot,park,atRow,install_registers]
    have small : ¬r 8<2 := not_lt_of_ge big
    simp only [s,start,small,Bool.false_eq_true,false_or,or_false]
  have done := (journey_ok hot.digits hot.residue big hot.cutoff w).2
  rw [script,ite_eq_right (not_lt_of_ge big),st,← done]
  exact complete_route hot digit _ (outside_registers r s) (valid_start hot.residue big)
    (first_order _ _)

/-- Only the local digit kernel remains as a physical premise on the
active route. No batch carries an assumed checker bit, timer or oracle. -/
theorem active_loaded (link : BatchedStack.Linked d P ι exit)
    (hot : Hot w d L r) (digit : SingleDigit w d L r) (big : 2≤r 8)
    (out : Runs P exit x (stack (image w L r) a) b tree) :
    Runs P (station ι exit (.scan .init)) x (stack (rows w L r) a) b
      (timed (clock w d L r) tree) := by
  unfold image at out
  rw [← same_choice hot.digits hot.residue hot.cutoff w,selected,
    ite_eq_right (not_lt_of_ge big)] at out
  obtain ⟨z,ok,go⟩ := task_route hot digit big
  have tail := send_home (y:=z) link ok out
  have seg := pass_run link go tail
  have n : (ready d w L r).cs.length=L := by rw [hot_ready hot];exact row_count _ _ _
  rw [n,← timed_add] at seg
  have v := sweep (x:=x) (a:=a) (b:=b) (tree:=timed
      (debit w (span w L) (script d w (r 1) (r 2) (r 8))+4*span w L) tree)
    link .init (rows w L r) seg
  rw [row_count,← timed_add] at v
  exact v

theorem hot_program (hot : Hot w d L r) (digit : SingleDigit w d L r)
    (out : Runs P exit x (stack (image w L r) a) b tree) :
    Runs (program w d P exit) (.inl (.inl (.start (fresh .init)))) x
      (stack (rows w L r) a) b (timed (clock w d L r) tree) ∧
    clock w d L r≤allowance (span w L) w (gas d (r 8)) (((r 1).size-1)/w) := by
  by_cases lo : r 8<2
  · exact standalone hot (inactive hot (Or.inr lo)).1 out
  have hw : 0<w := by have := hot.digits;have := hot.room;omega
  exact ⟨active_loaded (controller w d P exit) hot digit (le_of_not_gt lo) (lift w d exit out),
    clock_limit hot.digits hw hot.residue hot.cutoff _⟩

theorem padded_negative :
    roll 2 34 65536=0 ∧ held 2 34 65536 65536=65536 ∧
    held 2 17 1 3=1 ∧ tiny (grain 4 1) 3=3 ∧
    seen 2 17 65536=1 ∧ seen 2 17 65535=0 := by
  decide +kernel

theorem signed_negative :
    valueAt 16 32 1 15%16=2 ∧ (1-15:ℕ)%16=0 ∧
    valueAt 16 64 480 0/16=64 := by
  decide +kernel

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.Active
