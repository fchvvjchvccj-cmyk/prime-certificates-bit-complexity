import BitRace.Replay.StretchPairedProducer

/-!
Binary Dickson and mixed traces, valid even over rings with zero divisors.
One ordinary update performs two ring multiplications and two subtractions.
A mixed update uses that ordinary update and two further multiply-subtracts.
The counters charge just those ring multiplications: not modular bit work,
chart initialization, conversion, powers, prime supports, or a machine clock.
The ordinary adjacent pair is also used in the private RacePlusTrace source
R0005. The mixed update needs no roots.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Binary

open Chart Producer

variable {K : Type*} [CommRing K] {n p : ℕ}

theorem mixed (a t c : K) (i k : ℕ) :
    D t i * swing a t c (i+k) = swing a t c (2*i+k) + swing a t c k := by
  induction i using Nat.twoStepInduction generalizing k with
  | zero =>
    simp only [D,zero_add,mul_zero]
    ring
  | one =>
    rw [D,show 1+k=k+1 by omega,show 2*1+k=k+2 by omega]
    have e : swing a t c (k+2) = t*swing a t c (k+1)-swing a t c k := by rw [swing]
    rw [e]
    ring
  | more i ih jh =>
    have lo := ih (k+2)
    have hi := jh (k+1)
    rw [show i+(k+2)=i+2+k by omega,show 2*i+(k+2)=2*i+k+2 by omega] at lo
    rw [show i+1+(k+1)=i+2+k by omega,show 2*(i+1)+(k+1)=2*i+k+2+1 by omega] at hi
    have e : swing a t c (2*i+k+2+2) =
        t*swing a t c (2*i+k+2+1)-swing a t c (2*i+k+2) := by rw [swing]
    have f : swing a t c (k+2) = t*swing a t c (k+1)-swing a t c k := by rw [swing]
    rw [D,show 2*(i+2)+k=2*i+k+2+2 by omega]
    linear_combination t*hi-lo-e-f

theorem evenMixed (a t c : K) (i : ℕ) :
    swing a t c (2*i) = D t i * swing a t c i - a := by
  have h := mixed a t c i 0
  rw [Nat.add_zero,Nat.add_zero,show swing a t c 0=a by rw [swing]] at h
  rw [h,add_sub_cancel_right]

theorem oddMixed (a t c : K) (i : ℕ) :
    swing a t c (2*i+1) = D t i * swing a t c (i+1) - c := by
  have h := mixed a t c i 1
  rw [show swing a t c 1=c by rw [swing]] at h
  rw [h,add_sub_cancel_right]

theorem same (t : K) (i : ℕ) : swing 2 t t i = D t i := by
  induction i using Nat.twoStepInduction with
  | zero => rw [swing,D]
  | one => rw [swing,D]
  | more i ih jh => rw [swing,D,ih,jh]

theorem evenD (t : K) (i : ℕ) : D t (2*i) = D t i * D t i - 2 := by
  simpa only [same] using evenMixed 2 t t i

theorem oddD (t : K) (i : ℕ) : D t (2*i+1) = D t i * D t (i+1) - t := by
  simpa only [same] using oddMixed 2 t t i

def pair (t : K) (i : ℕ) := (D t i,D t (i+1))

def step (t : K) (d : K × K) (b : Bool) : K × K :=
  if b then (d.1*d.2-t,d.2*d.2-2) else (d.1*d.1-2,d.1*d.2-t)

theorem stepPair (t : K) (i : ℕ) (b : Bool) :
    step t (pair t i) b = pair t (Nat.bit b i) := by
  cases b
  · exact Prod.ext (evenD t i).symm (oddD t i).symm
  · have h : D t (2*i+1+1) = D t (i+1)*D t (i+1)-2 := by
      rw [show 2*i+1+1=2*(i+1) by omega,evenD]
    exact Prod.ext (oddD t i).symm h.symm

def row (a t c : K) (i : ℕ) := (pair t i,(swing a t c i,swing a t c (i+1)))

def stepBoth (a t c : K) (z : (K × K) × (K × K)) (b : Bool) :=
  (step t z.1 b,if b then (z.1.1*z.2.2-c,z.1.2*z.2.2-a)
               else (z.1.1*z.2.1-a,z.1.1*z.2.2-c))

theorem stepRow (a t c : K) (i : ℕ) (b : Bool) :
    stepBoth a t c (row a t c i) b = row a t c (Nat.bit b i) := by
  apply Prod.ext
  · exact stepPair t i b
  · cases b
    · exact Prod.ext (evenMixed a t c i).symm (oddMixed a t c i).symm
    · have h : swing a t c (2*i+1+1) = D t (i+1)*swing a t c (i+1)-a := by
        rw [show 2*i+1+1=2*(i+1) by omega,evenMixed]
      exact Prod.ext (oddMixed a t c i).symm h.symm

def scan {S : Type*} (k : ℕ) (f : S → Bool → S) (base : S) (i : ℕ) : S × ℕ :=
  i.bits.reverse.foldl (fun z b => (f z.1 b,z.2+k)) (base,0)

theorem scanEval {S : Type*} (k : ℕ) (f : S → Bool → S) (base : S)
    (r : ℕ → S) (init : base = r 0) (update : ∀ i b, f (r i) b = r (Nat.bit b i))
    (i : ℕ) : scan k f base i = (r i,k*i.size) := by
  induction i using Nat.binaryRec' with
  | zero => simp only [scan,Nat.zero_bits,List.reverse_nil,List.foldl_nil,init,Nat.size_zero,mul_zero]
  | bit b i hi ih =>
    unfold scan at ih ⊢
    rw [Nat.bits_append_bit _ _ hi,List.reverse_cons,List.foldl_append,ih,
        List.foldl_cons,List.foldl_nil,Nat.size_bit (Nat.bit_ne_zero_iff.mpr hi),Nat.mul_succ]
    exact Prod.ext (update i b) rfl

theorem pairEval (t : K) (i : ℕ) : scan 2 (step t) (2,t) i = (pair t i,2*i.size) := by
  exact scanEval 2 (step t) (2,t) (pair t) (by simp [pair,D]) (stepPair t) i

theorem rowEval (a t c : K) (i : ℕ) :
    scan 4 (stepBoth a t c) ((2,t),(a,c)) i = (row a t c i,4*i.size) := by
  exact scanEval 4 (stepBoth a t c) ((2,t),(a,c)) (row a t c)
    (by simp [row,pair,D,swing]) (stepRow a t c) i

def fastD (t : K) (i : ℕ) := (scan 2 (step t) (2,t) i).1.1

theorem fastDEq (t : K) (i : ℕ) : fastD t i = D t i := by
  simp only [fastD,pairEval,pair]

def jointRun (s u : ZMod n) (i j : ℕ) : ZMod n × ℕ :=
  let v := decode s u
  let w := s+(s+u)*(v-2)
  let first := scan 4 (stepBoth s v w) ((2,v),(s,w)) j
  let a := first.1.1.1
  let c := first.1.2.1
  let second := scan 4 (stepBoth a s c) ((2,s),(a,c)) i
  (second.1.2.1,first.2+second.2)

theorem jointEval (s u : ZMod n) (i j : ℕ) :
    jointRun s u i j = (joined s u i j,4*(i.size+j.size)) := by
  simp only [jointRun,rowEval,row,pair,joined,adjacent]
  rw [Nat.mul_add,Nat.add_comm (4*j.size) (4*i.size)]

def pick (fn : ZMod n → ℕ → ZMod n) (H : ℕ) (s : ZMod n) :=
  block H (fun q => fn s ((n+1)/q) ≠ 2)

def fastTrace (H : ℕ) (s u : ZMod n) :=
  let A := pick fastD H s
  let B := H/A
  (jointRun s u ((n+1)/A) ((n+1)/B)).1

theorem fastTraceEq (H : ℕ) (s u : ZMod n) : fastTrace H s u = traceValue H s u := by
  have e : (fastD : ZMod n → ℕ → ZMod n) = D := funext fun t => funext (fastDEq t)
  unfold fastTrace
  rw [e]
  simp only [jointEval,pick,traceValue]

def fastProduce (F H : ℕ) (z : Seeds n) : ZMod n × ZMod n :=
  (powerValue F z.1.1 z.1.2,fastTrace H z.2.1 z.2.2)

def fastTag (F H : ℕ) (a t : ZMod n) : ℕ ⊕ ℕ → ZMod n
  | .inl q => a^(F/q)-1
  | .inr q => fastD t (H/q)-2

theorem tags (F H : ℕ) (a t : ZMod n) : fastTag F H a t = tag F H a t := by
  funext i
  cases i with
  | inl k => rfl
  | inr k => rw [fastTag,tag,fastDEq]

def fastVerify (n : ℕ) (v : ZMod n × ZMod n) : Bool :=
  decide (1 < n ∧ n%2 = 1 ∧ v.1^(n-1) = 1 ∧ fastD v.2 (n+1) = 2 ∧
    (∏ i ∈ labels (n-1) (n+1), fastTag (n-1) (n+1) v.1 v.2 i) ^ (2 ^ Nat.clog 2 n.size) ≠ 0)

theorem sameCheck (v : ZMod n × ZMod n) : fastVerify n v = true ↔ verify n v = true := by
  rw [fastVerify,verify,decide_eq_true_eq,decide_eq_true_eq,fastDEq,tags]

def fastAccept (n : ℕ) (z : Seeds n) : Bool :=
  unitGate z.2.1 z.2.2 && fastVerify n (fastProduce (n-1) (n+1) z)

theorem sameAccept (z : Seeds n) : fastAccept n z = true ↔ accept n z = true := by
  rw [fastAccept,accept,Bool.and_eq_true_iff,Bool.and_eq_true_iff,sameCheck,
      fastProduce,fastTraceEq,produce]

theorem sound {z : Seeds n} (ok : fastAccept n z = true) : n.Prime :=
  acceptSound ((sameAccept z).mp ok)

theorem finiteMass (hp : p.Prime) (odd : Odd p) (big : 216 ≤ p) :
    ∃ W : Finset (Words p), Fintype.card (Words p) < 336*W.card ∧
      ∀ w ∈ W, fastAccept p (unpack p w) = true := by
  obtain ⟨W,h,all⟩ := wordMass hp odd big
  exact ⟨W,h,fun w hw => (sameAccept _).mpr (all w hw)⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Binary
