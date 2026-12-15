import BitRace.Replay.CancelCompare
import BitRace.Replay.CancelBoth
import BitRace.Replay.CancelWay

/-! The mark starts L positions from the top. Its exit signals
that enough powers of the fixed radix have been cancelled. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
open Shift.Cyclic Replay
variable {K N x y t m n i L : ℕ}
  (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))

theorem advance (pos : 0 < N) (ys : y < (2^K)^N) (ns : n < (2^K)^N)
    (ts : t < (2^K)^N) (ms : m < 2^N) :
    let z := both (rule e s) (Mont.initial K) (strip s N t y n m)
    z.2 = strip s N (Mont.raw K n (2^K-1) y t/2^K) y n (2*m) ∧
    z.1.mark.toNat = 2*m/2^N := by
  have hp : 0 < (2^K)^N := by positivity
  obtain ⟨a,b⟩ := dual e s ys ns ts ms
  obtain ⟨v,k⟩ := Mont.single (x:=(2^K)^N-1) e (by omega) ys ns ts ms
  have bottom : ((2^K)^N-1)%2^K = (2^K-1)%2^K := by
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [eq,(mask (by positivity) j).1,digit]
  have same : Mont.raw K n ((2^K)^N-1) y t=Mont.raw K n (2^K-1) y t := by
    rw [Mont.raw,Mont.raw,bottom]
  dsimp only
  rw [b,v,reduced,same,a,k]
  exact ⟨rfl,rfl⟩

def data (L N n x y i : ℕ) :=
  strip s N (value K n y x i) y n (2^(N-L+i))

theorem each (odd : Odd n) (xs : x < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (budget : L≤N) (step : i < L) :
    let z := both (rule e s) (Mont.initial K) (data s L N n x y i)
    z.2 = data s L N n x y (i+1) ∧ (z.1.mark=true ↔ i+1=L) := by
  have lt : N-L+i < N := by omega
  have small := fits odd xs space i
  have hn := odd.pos
  have ly : y < (2^K)^N := by omega
  obtain ⟨out,hit⟩ := advance e s (by omega) ly ns small (Nat.pow_lt_pow_right (by decide) lt)
  unfold data
  dsimp only
  have last := after_mark lt
  rw [← hit,Nat.mod_eq_of_lt (Bool.toNat_lt _)] at last
  rw [out,← Bool.toNat_eq_one,last,value,← Nat.add_assoc (N-L) i 1,← pow_succ']
  exact ⟨rfl,by omega⟩

theorem final (L N n x y : ℕ) (len : L≤N) :
    data s L N n x y L = strip s N (value K n y x L) y n 0 := by
  unfold data
  rw [Nat.sub_add_cancel len,← chop, Nat.mod_self,← collapsed]

end BitRace.PowerClass.Degree.Projective.Cancel


/-! An exact three-track clock for arbitrary quotient lengths.
On return, y and n are intact. The first track is the remainder
representative, and the mark has left the strip. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Cyclic Replay
variable {K N x y n i L : ℕ} {S : Type}
  (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
  {a b u : Bits} {tree : Tree}

abbrev Place (K : ℕ) := PC (Mont.State K) (span K)
def link (q : S) : Place K → Place K ⊕ S
  | .done v => if v.mark then .inr q else .inl (.enter false (Mont.initial _))
  | r => .inl r

def program (q : S) (P : S → Cmd S) : Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl r => command (Cancel.rule e s) (link q) r
  | .inr y => Frame.Watch.lift (P y)

theorem connected (q : S) (P : S → Cmd S) :
    Connected (program e s q P) (Cancel.rule e s) (link q) := by
  intro r yes
  cases r with
  | done v => exact (yes v rfl).elim
  | _ => rfl

theorem enter (q : S) {P : S → Cmd S} {p : S} (r : Runs P p u a b tree) :
    Runs (program e s q P) (.inr p) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [program,h];rfl)
  | read h _ ih => exact .read (by rw [program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [program,h];rfl) ih

theorem run (q : S) {P : S → Cmd S}
    (odd : Odd n) (xs : x < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (budget : L≤N) (steps : 0 < L)
    (r : Runs P q u (stack (strip s N (value K n y x L) y n 0) a) b tree) :
    Runs (program e s q P) (.inl (.enter false (Mont.initial K))) u
      (stack (strip s N x y n (2^(N-L))) a) b (timed (L*cost (span K) N) tree) := by
  have call := series (cs:=data s L N n x y) (done:=Mont.State.mark)
    (N:=N) (L:=L) (i:=0) (exit:=.inr q) (q:=Mont.initial K) (connected e s q P)
    (fun _ => rfl) (fun _ j => each e s odd xs space ns budget j)
    (fun _ _ => length_strip _ _ _ _ _ _)
    (by rw [final _ _ _ _ _ _ budget];exact enter e s q r) steps
  simpa only [data,Nat.add_zero,Nat.sub_zero,value,link] using call

abbrev Port (K : ℕ) (S : Type) := Place K ⊕ (PC (Compare K) (span K) ⊕ S)

noncomputable def machine (go : Bool → S) (P : S → Cmd S) : Port K S → Cmd (Port K S) :=
  program e s (.inl (.enter false (beginTest K)))
    (Frame.Watch.table (act (Frame.Watch.plain (observe s))) (go ∘ flag) P)

theorem finite [Fintype S] : Nonempty (Fintype (Port K S)) := ⟨inferInstance⟩

def bill (K N L : ℕ) := (L+1)*((12*K+8)*N+4)

theorem compare (go : Bool → S) {P : S → Cmd S} (hk : 0<K)
    (odd : Odd n) (xs : x < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (budget : L≤N) (steps : 0 < L)
    (xnear : x < y+(2^K)^L*n) (ynear : y < x+(2^K)^L*n)
    (r : Runs P (go (decide (x%n=y%n))) u (stack (strip s N (value K n y x L) y n 0) a) b tree) :
    Runs (machine e s go P) (.inl (.enter false (Mont.initial K))) u
      (stack (strip s N x y n (2^(N-L))) a) b (timed (bill K N L) tree) := by
  have eq : bill K N L = L*cost (span K) N + cost (span K) N := by
    unfold bill cost span
    ring
  rw [eq,timed_add]
  apply Cancel.run e s _ odd xs space ns budget steps
  have ys : y < (2^K)^N := by have := odd.pos;omega
  let rows := strip s N (value K n y x L) y n 0
  have done' : flag (rows.foldl (observe s) (beginTest K))=decide (x%n=y%n) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (finish s hk (fits odd xs space L) ys ns).trans
      (criterion odd K L xnear ynear).symm
  rw [← show cost (span K) rows.length=cost (span K) N from
    congrArg (cost (span K)) (length_strip _ _ _ _ _ _)]
  apply Frame.Watch.observe (observe s) (go ∘ flag) (beginTest K)
  rw [Function.comp_apply,done']
  exact r

end BitRace.PowerClass.Degree.Projective.Cancel


/-! A convenient placement of the travelling marker, and the
cost of one comparison of full-width projective coefficients. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Cyclic Replay
open Shift.Packed
variable {K N w a b h x y n L : ℕ} [NeZero h]

theorem range (f g : ZMod h → ℕ) (small : ∀ i, f i ≤ 2*2^a)
    (other : ∀ i, g i ≤ 2*2^b) (lim : size h a b ≤ w)
    (i : ZMod h) : cyc f g i < 2^(w-1) := by
  have := Projective.bound f g small other i
  apply this.trans_lt
  have e := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self h)
    (show 0<(2*2^a)*(2*2^b) by positivity)
  have r : a+b+h.size+2 ≤ w-1 := by unfold size at lim;omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) r)
  rw [pow_add,pow_add,pow_add]
  nlinarith only [e]

omit [NeZero h] in
theorem distances (pos : 0<n) (width : w ≤ K*L+n.size) (sizeN : n.size < w)
    (align : w ≤ K*N) (hx : x < 2^(w-1)) (hy : y < 2^(w-1)) :
    x < (2^K)^N ∧ y+n ≤ (2^K)^N ∧ n < (2^K)^N ∧
      x < y+(2^K)^L*n ∧ y < x+(2^K)^L*n := by
  have sz : 0 < n.size := Nat.lt_size.mpr (by omega)
  have lo := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have high : n < 2^(w-1) := Nat.size_le.mp (by omega)
  have fit : 2^(w-1)*2 ≤ (2^K)^N := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ w),← pow_mul]
    exact Nat.pow_le_pow_right (by decide) align
  have large : 2^(w-1) ≤ (2^K)^L*n := by
    rw [← pow_mul]
    apply le_trans _ (Nat.mul_le_mul_left _ lo)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

omit [NeZero h] in
theorem place (hk : 0 < K) (fit : w ≤ K*N) (lower : b < w) :
    0 < N-b/K ∧ N-b/K ≤ N ∧ w ≤ K*(N-b/K)+b := by
  have cut := (Nat.div_lt_iff_lt_mul hk).mpr (show b < N*K by rw [mul_comm];omega)
  refine ⟨Nat.sub_pos_of_lt cut,Nat.sub_le _ _,?_⟩
  rw [Nat.mul_sub_left_distrib]
  have := Nat.div_mul_le_self b K
  rw [mul_comm (b/K)] at this
  omega

theorem charge13 :
    bill 16384 12 4=11796980 ∧
    12*bill 16384 12 4=141563760 ∧
    Output.charge 16384 156+12*bill 16384 12 4=5018427660 ∧
    Output.charge 16384 228+18*bill 16384 12 4=10567718052 := by decide +kernel

end BitRace.PowerClass.Degree.Projective.Cancel
