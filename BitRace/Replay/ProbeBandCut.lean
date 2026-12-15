import BitRace.Replay.ProbeEmptyCut

/-!
A protected, nonempty B cut. This applies to a specified immediate
read/write schedule with arbitrary hot registers. It does not assert
reachability from a particular cold input or restrict other schedules.
The machine projection below counts actual bit transitions, not rows.
-/
namespace BitRace.Replay.ProbeCold.BandCut

open EmptyCut

variable {k : ℕ} {P : Code k}

/-- True means pop a known B bit by opcode 6, false means write the
current instruction bit to A by opcode 3. There is no move past a
missing bit. The uninspected suffix is deliberately not stored here. -/
inductive Stream (P : Code k) :
    Bits → Bits → Fin (k+1) → Bits → Fin (k+1) → Bits → Prop where
  | done (pc : Fin (k+1)) (a : Bits) : Stream P [] [] pc a pc a
  | pop {ops front a z : Bits} {pc endpc : Fin (k+1)} {b : Bool}
      (read : (P pc).1.val = 6)
      (rest : Stream P ops front ((P pc).2.2 (some b)) a endpc z) :
      Stream P (true :: ops) (b :: front) pc a endpc z
  | put {ops front a z : Bits} {pc endpc : Fin (k+1)}
      (write : (P pc).1.val = 3)
      (rest : Stream P ops front ((P pc).2.2 none) ((P pc).2.1 :: a) endpc z) :
      Stream P (false :: ops) front pc a endpc z

variable {ops front a z : Bits} {pc endpc : Fin (k+1)}

theorem paid (r : Stream P ops front pc a endpc z)
    (coins : Bool) (suffix x y out : Bits) :
    Paid P coins ops.length ⟨pc,x,y,a,front ++ suffix,out⟩
      ⟨endpc,x,y,z,suffix,out⟩ := by
  induction r with
  | done => exact .zero _
  | pop read _ ih =>
    refine Paid.more ?_ ih
    intro α stop go
    simp only [dispatch,read]
    rfl
  | put write _ ih =>
    refine Paid.more ?_ ih
    intro α stop go
    simp only [dispatch,write]

/-- Any actual run from this address and visible input must pay for
exactly these transitions before reaching the specified continuation.
The hidden B data is preserved, and both external streams are untouched. -/
theorem suffix_fuel (r : Stream P ops front pc a endpc z)
    (coins : Bool) (suffix x y out : Bits) (remaining : ℕ) :
    eval P coins (ops.length+remaining) ⟨pc,x,y,a,front ++ suffix,out⟩ =
      eval P coins remaining ⟨endpc,x,y,z,suffix,out⟩ :=
  fuel_exact (paid r coins suffix x y out) remaining

theorem common {q : Fin (k+1)} {w : Bits}
    (r : Stream P ops front pc a endpc z)
    (s : Stream P ops front pc a q w) : z = w :=
  congrArg Frame.a (unique (paid r false [] [] [] []) (paid s false [] [] [] []))

def Writes {β : Type} (P : Code k) (ops front : Bits)
    (read : Bits → β) (target : β) : Prop :=
  ∃ i j : Fin (k+1), ∃ result : Bits, Stream P ops front i [] j result ∧ read result = target

theorem addresses {α β : Type} [Fintype α] (target : α → β) (read : Bits → β)
    (inj : Function.Injective target)
    (hits : ∀ i, Writes P ops front read (target i)) :
    Fintype.card α ≤ k+1 := by
  let whereAt := fun i => Classical.choose (hits i)
  have inject : Function.Injective whereAt := by
    intro i j e
    obtain ⟨u,a,ha,ea⟩ := Classical.choose_spec (hits i)
    obtain ⟨v,b,hb,eb⟩ := Classical.choose_spec (hits j)
    change Stream P ops front (whereAt i) [] u a at ha
    change Stream P ops front (whereAt j) [] v b at hb
    rw [e] at ha
    apply inj
    rw [← ea,← eb,common ha hb]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective whereAt inject

def pattern : Bits := List.replicate 20 true ++ List.replicate 20 false

def sweep : ℕ → Bits
  | 0 => []
  | n+1 => pattern ++ sweep n

theorem ticks (n : ℕ) : (sweep n).length = 40*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep,List.length_append,ih]
    have len : pattern.length = 40 := by decide
    omega

theorem reads (r : Stream P ops front pc a endpc z) :
    front.length = ops.count true ∧ z.length = a.length + ops.count false := by
  induction r with
  | done => simp
  | pop _ _ ih => simp [ih.1,ih.2]
  | put _ _ ih =>
    simp only [List.length_cons] at ih
    simp
    omega

theorem width (n : ℕ) : (sweep n).count true = 20*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep,List.count_append,ih]
    have len : pattern.count true = 20 := by decide
    omega

/- Bit positions 128..191 of five 192-bit bands are written during
the first 64 row groups of the second high sweep. At the boundary the
top of A is the low end of those 64 bits, column zero first. -/
abbrev B : ℕ := 18446744073709551616
abbrev L : ℕ := 2305843009213693952
abbrev J : ℕ := 4611686018427387904
abbrev Large : ℕ := 6277101735386680763835789423207666416102355444464034512896
abbrev ModP : ℕ := Large-1
abbrev fixedQ : ℕ := Large*ModP-3
abbrev ModN : ℕ := Large*ModP*fixedQ-1

theorem sizes :
    B=2^64 ∧ L=2^61 ∧ J=2^62 ∧ Large=2^192 ∧ Large=B^3 ∧
    ModP ≤ fixedQ ∧ fixedQ%2=1 ∧
    ModN+1+2*Large^2+2*Large^3 = Large^4+3*Large := by decide

abbrev Short := Fin L
abbrev Word := Fin B
abbrev Cases := Short × Short × Word × Word × Word
abbrev Payload := ℕ × ℕ × ℕ × ℕ × ℕ

def digit (i : Short) := 2*i.val+1
def liftWord (a : Word) := 2*B+a.val
def sq (i : Short) := digit i * digit i % B
def high (i : Short) (a : Word) := digit i * liftWord a + 3*sq i
def low (i : Short) (a : Word) := digit i * liftWord a - 2*sq i
def packed (i : Short) (a b c : Word) :=
  digit i + liftWord a * Large + liftWord b * Large^2 + liftWord c * Large^3

theorem digit_range (i : Short) : 0 < digit i ∧ digit i < J ∧ ¬ 2 ∣ digit i := by
  have hi := i.isLt
  unfold L at hi
  unfold digit J
  omega

theorem word_range (a : Word) : 2*B ≤ liftWord a ∧ liftWord a < 3*B := by
  have ha := a.isLt
  unfold B at ha
  unfold liftWord B
  omega

theorem canonical (i t : Short) (a b c : Word) :
    packed i a b c < ModN ∧ digit t < ModP := by
  have hi := (digit_range i).2.1
  have ht := (digit_range t).2.1
  have ha := (word_range a).2
  have hb := (word_range b).2
  have hc := (word_range c).2
  unfold packed
  change digit i + liftWord a*Large + liftWord b*(Large*Large) +
      liftWord c*(Large*Large*Large) < ModN ∧ digit t < ModP
  unfold J at hi ht
  unfold B at ha hb hc
  unfold ModN fixedQ ModP Large
  omega

theorem sq_lt (i : Short) : sq i < B :=
  Nat.mod_lt _ (by decide : 0 < B)

theorem safe_sub (i : Short) (a : Word) : 2*sq i ≤ digit i * liftWord a := by
  have one := Nat.le_mul_of_pos_left (liftWord a) (digit_range i).1
  have ha := (word_range a).1
  have hi := sq_lt i
  omega

theorem lanes (i : Short) (a : Word) :
    digit i < B*B ∧ liftWord a < B*B ∧
    digit i*digit i-sq i < B*B ∧ high i a < B*B ∧ low i a < B*B := by
  have hi : digit i ≤ J-1 := by
    have h := (digit_range i).2.1
    omega
  have ha := (word_range a).2
  have hsq := sq_lt i
  have h1 := Nat.mul_le_mul hi hi
  have h2 := Nat.mul_le_mul hi (Nat.le_of_lt ha)
  unfold high low
  unfold J at hi h1 h2
  unfold B at ha hsq h2 ⊢
  omega

/-- The full four-lane expansion for the first Montgomery group.
The auxiliary modulus component has the same trace with one lane. -/
theorem expansion (x a b c q p n : ℕ)
    (hn : n+1+2*p^2+2*p^3=p^4+3*p)
    (hx : q ≤ x*x) (hb : 2*q ≤ x*b) (hc : 2*q ≤ x*c) :
    x*(x+a*p+b*p^2+c*p^3)+q*n =
      (x*x-q)+(x*a+3*q)*p+(x*b-2*q)*p^2+(x*c-2*q)*p^3+q*p^4 := by
  apply Nat.add_right_cancel (m := q+2*q*p^2+2*q*p^3)
  calc
    _ = x*(x+a*p+b*p^2+c*p^3)+q*(n+1+2*p^2+2*p^3) := by ring
    _ = x*x+(x*a+3*q)*p+(x*b)*p^2+(x*c)*p^3+q*p^4 := by rw [hn]; ring
    _ = (x*x-q+q)+(x*a+3*q)*p+(x*b-2*q+2*q)*p^2+
          (x*c-2*q+2*q)*p^3+q*p^4 := by
      rw [Nat.sub_add_cancel hx,Nat.sub_add_cancel hb,Nat.sub_add_cancel hc]
    _ = _ := by ring

theorem raw_n (i : Short) (a b c : Word) :
    digit i * packed i a b c + sq i * ModN =
    (digit i * digit i - sq i) + high i a * Large +
    low i b * Large^2 + low i c * Large^3 + sq i * Large^4 :=
  expansion (digit i) (liftWord a) (liftWord b) (liftWord c) (sq i) Large ModN
    sizes.2.2.2.2.2.2.2
    (Nat.mod_le _ _) (safe_sub i b) (safe_sub i c)

theorem raw_p (t : Short) :
    digit t*digit t + sq t*ModP = (digit t*digit t-sq t)+sq t*Large := by
  have h : sq t ≤ digit t*digit t := Nat.mod_le _ _
  have e : Large = ModP + 1 := by decide
  rw [e,Nat.mul_add,Nat.mul_one]
  omega

theorem separated (i j : Short) (lt : i.val < j.val) (same : sq i = sq j) : False := by
  let a := j.val-i.val
  let b := j.val+i.val+1
  have eq : i.val+a = j.val := by dsimp [a]; omega
  have factor : digit j*digit j = digit i*digit i + 4*(a*b) := by
    unfold digit
    dsimp [b]
    rw [← eq]
    ring
  have div : B ∣ digit j*digit j - digit i*digit i :=
    Nat.ModEq.dvd' (show digit i*digit i ≡ digit j*digit j [MOD B] from same)
  rw [factor,Nat.add_sub_cancel_left] at div
  have div' : J ∣ a*b :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp div
  have hi := i.isLt
  have hj := j.isLt
  unfold L at hi hj
  have la : 0<a ∧ a<J := by dsimp [a]; unfold J; omega
  have lb : 0<b ∧ b<J := by dsimp [b]; unfold J; omega
  have alt : ¬2 ∣ a ∨ ¬2 ∣ b := by dsimp [a,b]; omega
  rcases alt with u | v
  · have co : Nat.Coprime J a :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr u).pow_left 62
    exact (Nat.not_le_of_gt lb.2) (Nat.le_of_dvd lb.1 (co.dvd_of_dvd_mul_left div'))
  · have co : Nat.Coprime J b :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr v).pow_left 62
    exact (Nat.not_le_of_gt la.2) (Nat.le_of_dvd la.1 (co.dvd_of_dvd_mul_right div'))

theorem sq_injective : Function.Injective sq := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact (separated i j lt h).elim
  · exact eq
  · exact (separated j i gt h.symm).elim

theorem cancel_word (i : Short) {a b : Word}
    (h : digit i * liftWord a ≡ digit i * liftWord b [MOD B]) : a = b := by
  have co : Nat.Coprime B (digit i) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (digit_range i).2.2).pow_left 64
  have eq : a.val ≡ b.val [MOD B] :=
    Nat.ModEq.add_left_cancel' (2*B) (Nat.ModEq.cancel_left_of_coprime co h)
  exact Fin.ext (eq.eq_of_lt_of_lt a.isLt b.isLt)

theorem cancel_low (i : Short) {a b : Word} (h : low i a % B = low i b % B) : a = b := by
  have eq := (show low i a ≡ low i b [MOD B] from h).add_right (2*sq i)
  unfold low at eq
  rw [Nat.sub_add_cancel (safe_sub i a),Nat.sub_add_cancel (safe_sub i b)] at eq
  exact cancel_word i eq

def label : Cases → Payload
  | (i,t,a,b,c) => (sq i,sq t,high i a % B,low i b % B,low i c % B)

theorem distinguishes : Function.Injective label := by
  rintro ⟨i,t,a,b,c⟩ ⟨j,u,d,e,f⟩ h
  simp only [label,Prod.mk.injEq] at h
  have ij := sq_injective h.1
  have tu := sq_injective h.2.1
  subst j
  subst u
  have eq : a = d := cancel_word i (Nat.ModEq.add_right_cancel' (3*sq i) h.2.2.1)
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext eq (Prod.ext (cancel_low i h.2.2.2.1)
    (cancel_low i h.2.2.2.2))))

def extract (w : Bits) : Payload :=
  (col w.reverse 17,col w.reverse 18,col w.reverse 14,col w.reverse 15,col w.reverse 16)

/-- For this one read/write order, the asserted availability covers the
specified family of canonical hot inputs. It is not implied by cold starts.
The 1280 visible B bits are common; an arbitrary hidden suffix remains. -/
theorem hot (visible : Bits)
    (supply : ∀ (i t : Short) (a b c : Word), packed i a b c < ModN → digit t < ModP →
      Writes P (sweep 64) visible extract (label (i,t,a,b,c))) :
    visible.length = 1280 ∧ 2^314 ≤ k+1 := by
  have hits : ∀ z : Cases, Writes P (sweep 64) visible extract (label z) := by
    rintro ⟨i,t,a,b,c⟩
    obtain ⟨hn,hp⟩ := canonical i t a b c
    exact supply i t a b c hn hp
  constructor
  · obtain ⟨_,_,_,r,_⟩ := hits (0,0,0,0,0)
    exact (reads r).1.trans (width 64)
  have bound := addresses label extract distinguishes hits
  simp only [Cases,Short,Word,Fintype.card_prod,Fintype.card_fin] at bound
  rw [show (314:ℕ)=157+157 by decide,Nat.pow_add]
  exact bound

end BitRace.Replay.ProbeCold.BandCut
