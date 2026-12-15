import BitRace.Replay.StretchSwitch
import BitRace.Replay.StretchLedger
import Mathlib.Data.Nat.Sqrt

/-! The packet has nine physical tracks. Its register order is a
parameter of the codec, not an assumption about Fintype.equivFin.
Only the saved input and the raw marker need to be decoded. -/
namespace BitRace.PowerClass.Stretch.Exchange

structure Rail where
  row : Bool → Bool → Bool → Column 9
  get : Column 9 → Bool × Bool
  restore : ∀ n f x, get (row n f x) = (n,x)

namespace Rail
variable (R : Rail)

def odd (n : ℕ) := decide (n%2=1)

def wire : ℕ → ℕ → ℕ → ℕ → Bits
  | 0, _, _, _ => []
  | k+1,n,f,x => (R.row (odd n) (odd f) (odd x)).val ++ wire k (n/2) (f/2) (x/2)

theorem length (k n f x : ℕ) : (R.wire k n f x).length = 9*k := by
  induction k generalizing n f x with
  | zero => simp [wire]
  | succ k ih => rw [wire,List.length_append,ih,(R.row _ _ _).property,Nat.mul_succ,add_comm]

theorem split (k l n f x : ℕ) :
    R.wire (k+l) n f x =
      R.wire k n f x ++ R.wire l (n/2^k) (f/2^k) (x/2^k) := by
  induction k generalizing n f x with
  | zero => simp [wire]
  | succ k ih =>
    rw [Nat.succ_add,wire,wire,ih,List.append_assoc,pow_succ',
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]

theorem chop (k n f x : ℕ) :
    R.wire k (n%2^k) f (x%2^k) = R.wire k n f x := by
  induction k generalizing n f x with
  | zero => rfl
  | succ k ih =>
    have atBit (y : ℕ) : odd (y%2^(k+1)) = odd y := by
      rw [odd,Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero k))]
      rfl
    rw [wire,wire,atBit,atBit,pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_div_self,ih]

def head (l : Bits) : Column 9 :=
  if h : 9 ≤ l.length then ⟨l.take 9,by rw [List.length_take,min_eq_left h]⟩
  else ⟨List.replicate 9 false,by simp⟩

theorem head_eq (c : Column 9) (l : Bits) : head (c.val++l)=c := by
  have h : 9 ≤ (c.val++l).length := by rw [List.length_append,c.property];omega
  rw [head,dite_eq_left h]
  apply Subtype.ext
  change (c.val++l).take 9 = c.val
  have take : (c.val++l).take c.val.length = c.val := by rw [List.take_left]
  rwa [c.property] at take

def fetch : ℕ → Bits → ℕ × ℕ
  | 0,_ => (0,0)
  | k+1,l =>
    let r := R.get (head l)
    let t := fetch k (l.drop 9)
    (r.1.toNat + 2*t.1,r.2.toNat + 2*t.2)

theorem odd_eq (n : ℕ) : (odd n).toNat = n%2 := by
  by_cases h : n%2=1
  · rw [odd,decide_eq_true h,h];rfl
  · rw [odd,decide_eq_false h,show n%2=0 by omega];rfl

theorem unpack (k n f x : ℕ) :
    R.fetch k (R.wire k n f x) = (n%2^k,x%2^k) := by
  induction k generalizing n f x with
  | zero => simp [fetch,Nat.mod_one]
  | succ k ih =>
    have drop (c : Column 9) (l : Bits) : (c.val++l).drop 9 = l := by
      have dr : (c.val++l).drop c.val.length = l := by rw [List.drop_left]
      rwa [c.property] at dr
    rw [wire,fetch]
    simp only [head_eq,R.restore,drop,ih,odd_eq,pow_succ',Nat.mod_mul]

end Rail
end BitRace.PowerClass.Stretch.Exchange

namespace BitRace.PowerClass.Stretch.Exchange.Rail
variable {I : Type} {K u m : ℕ} (R : Rail) (hk : 0 < K) (A : Adapter I K u m)

def fill (n f x : ℕ) : Column (9*K-1+1) :=
  ⟨R.wire K n f x,by rw [R.length,Nat.sub_add_cancel (by omega : 1 ≤ 9*K)]⟩

def codec : Exchange.Codec u (9*K-1) where
  write first c :=
    let d := A.pro.read c
    R.fill hk d.1.val first.toNat d.2.val
  read c :=
    let d := R.fetch K c.val
    A.raw.write (low K d.1) (low K d.2)
  pad := R.fill hk 0 0 0

theorem faithful (J n x : ℕ) (first : Bool)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) :
    (R.codec hk A).Correct first (Trim.frame A.raw J n x) := by
  induction J generalizing n x first with
  | zero => trivial
  | succ J ih =>
    rw [Trim.frame] at src ⊢
    cases src with
    | cons h t =>
      rw [Exchange.Codec.Correct]
      refine ⟨?_,ih _ _ false t⟩
      have again (z : Block K) : low K (z.val%2^K) = z := by
        apply Fin.ext
        change z.val%2^K%2^K=z.val
        rw [Nat.mod_eq_of_lt z.isLt,Nat.mod_eq_of_lt z.isLt]
      simp only [codec,h,fill,unpack,again]

theorem payload (J n x : ℕ) (first : Bool)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (nf : n < (2^K)^J) (xf : x < (2^K)^J) (headOK : J=0 → first=false) :
    input false ((R.codec hk A).pack first (Trim.frame A.raw J n x)) =
      R.wire (K*(J+1)) n first.toNat x := by
  induction J generalizing n x first with
  | zero =>
    rw [pow_zero] at nf xf
    rw [headOK rfl,show n=0 by omega,show x=0 by omega]
    simp [input,codec,Exchange.Codec.pack,Trim.frame,sentinel,fill]
  | succ J ih =>
    rw [Trim.frame] at src ⊢
    cases src with
    | cons h t =>
      have higher (p : ℕ) (fit : p < (2^K)^(J+1)) : p/2^K < (2^K)^J := by
        rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
        exact fit
      have eq := ih (n/2^K) (x/2^K) false t (higher _ nf) (higher _ xf) (fun _ => rfl)
      have lo : first.toNat/2^K=0 := Nat.div_eq_of_lt
        (lt_of_le_of_lt (by cases first <;> decide : first.toNat ≤ 1) (Nat.one_lt_two_pow hk.ne'))
      have join {v : ℕ} (c : Column (v+1)) (cs : List (Column (v+1))) :
          input false (c::cs) = c.val++input false cs := by simp [input]
      rw [Exchange.Codec.pack,join,eq,show K*(J+1+1)=K+K*(J+1) by ring,R.split,lo]
      simp only [codec,h,fill,Bool.toNat_false]
      exact congrArg (fun l => l ++ R.wire (K*(J+1)) (n/2^K) 0 (x/2^K)) (R.chop K n first.toNat x)

end BitRace.PowerClass.Stretch.Exchange.Rail

/-! The single extra test with c=16 and d=3 detects precisely two
affine pairs above 22. It is not a test of primality. -/
namespace BitRace.PowerClass.Stretch.Exchange.Screen
open Nineteen

def flag (n : ℕ) := decide (22<n ∧ Nat.sqrt (16*n+9)^2 = 16*n+9)

theorem iff_square (n : ℕ) :
    flag n=true ↔ 22<n ∧ ∃ t : ℕ, 16*n+9=t^2 := by
  rw [flag,decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun h => ⟨_,h.symm⟩,by
    rintro ⟨t,h⟩
    rw [h,Nat.sqrt_eq']⟩

theorem residues {t n : ℕ} (h : 16*n+9=t^2) : t%8=3 ∨ t%8=5 := by
  have test (u : ℕ) (small : u<8) (same : u^2%16=9) : u=3 ∨ u=5 := by
    have all : ∀ i : Fin 8, i.val^2%16=9 → i.val=3 ∨ i.val=5 := by decide +kernel
    exact all ⟨u,small⟩ same
  apply test _ (Nat.mod_lt t (by decide))
  let a := t%8
  let b := t/8
  have decomp : t^2 = a^2+16*(a*b+4*b^2) := by
    have e : t=a+8*b := (Nat.mod_add_div _ _).symm
    conv => lhs;rw [e]
    ring
  have congr := congrArg (fun z : ℕ => z%16) (h.trans decomp)
  rw [add_comm (16*n),Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at congr
  exact congr.symm

theorem pairs (n : ℕ) :
    flag n=true ↔ 22<n ∧ (∃ u, n=Blind.product u ∨ n=u*(4*u+3)) := by
  rw [iff_square]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,h⟩
    let u := t/8
    refine ⟨u,?_⟩
    have dec : t%8+8*u=t := Nat.mod_add_div t 8
    rcases residues h with low|low
    · right
      have val : t^2 = 16*(u*(4*u+3))+9 := by rw [show t=3+8*u by omega];ring
      omega
    · left
      have val : t^2=16*Blind.product u+9 := by rw [show t=5+8*u by omega,Blind.product];ring
      omega
  · rintro ⟨u,rfl|rfl⟩
    · exact ⟨8*u+5,by rw [Blind.product];ring⟩
    · exact ⟨8*u+3,by ring⟩

theorem safe {n : ℕ} (h : flag n=true) : ¬ n.Prime := by
  obtain ⟨big,u,eq|eq⟩ := (pairs n).mp h
  · rw [eq]
    apply Blind.composite
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,show Blind.product 0=1 by decide] at eq
    omega
  · have large : 1 < u := by
      by_contra! hu
      have sm := Nat.mul_le_mul hu (by omega : 4*u+3 ≤ 7)
      omega
    rw [eq]
    intro prime
    have bad := (Nat.dvd_prime prime).mp (Nat.dvd_mul_right u (4*u+3))
    have smaller : u<u*(4*u+3) := lt_mul_of_one_lt_right (by omega) (by omega)
    omega

end BitRace.PowerClass.Stretch.Exchange.Screen
