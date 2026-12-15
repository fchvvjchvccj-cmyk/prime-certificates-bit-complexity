import BitRace.Replay.StretchEarlyReturn
import BitRace.Replay.BulkCut
import BitRace.Replay.BulkJudge

/-! Combine the parallel cancellation and the final vote.
Both exits use exactly the same number of stack commands. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Degree.Projective Replay
variable {K h N L n y : ℕ} {x : Vector h} {cs : Sheet h K} {S : Type}
  (e : Code h K) (s : Cell K ≃ Column (span K)) (d : MulDigit.Lane K ≃ Column (MulDigit.width K))
  {a b u : Bits} {tree : Tree}

variable [NeZero h]
abbrev Port (h K : ℕ) (S : Type) := GroupPC h K ⊕ (PC (Verdict h K) (width h K) ⊕ S)

noncomputable def checkCode (go : Bool → S) (P : S → Cmd S) : Port h K S → Cmd (Port h K S) :=
  reduceCode e s d (.inl (.enter false (initialTest h K)))
    (Frame.Watch.table (act (Frame.Watch.plain (watch e s))) (go ∘ good) P)

theorem testAll (go : Bool → S) {P : S → Cmd S} (hk : 0<K)
    (ok : View e s cs N x y n (2^(N-L)))
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (limit : L≤N) (steps : 0<L)
    (left : ∀ j, x j < y+(2^K)^L*n) (right : ∀ j, y < x j+(2^K)^L*n)
    (r : ∀ out, View e s out N (rest K n y L x) y n 0 →
      Runs P (go (agree n x y)) u (stack out a) b tree) :
    Runs (checkCode e s d go P) (.inl (.enter false (enter h K))) u
      (stack cs a) b (timed (price h K N (L+1)) tree) := by
  have st := atRest e s d ok odd xs space ns limit
  rw [price,add_mul,one_mul,timed_add]
  apply reduceAll e s d _ ok odd xs space ns limit steps
  rw [← show cost (width h K) (path e s d cs L).length = cost (width h K) N from
    congrArg (cost (width h K)) (len e s st)]
  apply Frame.Watch.observe (watch e s) (go ∘ good) (initialTest h K)
  rw [Function.comp_apply,verdict e s hk st odd xs space ns left right]
  exact r _ st

end BitRace.PowerClass.Parallel


/-! A fixed number of slots in block-major order. The charged
interval includes multiplication, repacking, all cancellation
passes, and the common final decision. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Shift.Packed Degree.Projective Replay
variable {K h N R n A B w : ℕ} [NeZero h] {S : Type}
  (e : Code h K) (s : Cell K ≃ Column (span K)) (d : MulDigit.Lane K ≃ Column (MulDigit.width K))
  {a b u : Bits} {tree : Tree}

abbrev State (h K : ℕ) (S : Type) := Bank h K (Port h K S)
noncomputable def machine (j : ZMod h) (go : Bool → S) (P : S → Cmd S) :
    State h K S → Cmd (State h K S) :=
  front e j (.inl (.enter false (enter h K))) (checkCode e s d go P)

theorem finiteState [Fintype S] : Nonempty (Fintype (State h K S)) := ⟨inferInstance⟩

omit [NeZero h] in
theorem clock (lt : R<N) :
    price h K N (R+1)+price h K N (N-R+1)=price h K N (N+2) := by
  unfold price
  rw [← add_mul,show R+1+(N-R+1)=N+2 by omega]

theorem run (go : Bool → S) {P : S → Cmd S} (hk : 0<K)
    (f g : Vector h) (j : ZMod h) (odd : Odd n)
    (pos : 0<R) (lt : R<N) (fits : ∀ i, f i < (2^K)^R)
    (xs : ∀ i, cyc f g i < (2^K)^N) (space : cyc f g j+n ≤ (2^K)^N)
    (ns : n < (2^K)^N)
    (near : ∀ i, cyc f g i < cyc f g j + (2^K)^(N-R)*n)
    (back : ∀ i, cyc f g j < cyc f g i + (2^K)^(N-R)*n)
    (r : ∀ out, View e s out N (rest K n (cyc f g j) (N-R) (cyc f g)) (cyc f g j) n 0 →
      Runs P (go (agree n (cyc f g) (cyc f g j))) u (stack out a) b tree) :
    Runs (Parallel.machine e s d j go P) (.inl (.enter false (init h K))) u
      (stack (rows e N f g (fun _ => 0) n 1 (2^(N-R))) a) b
      (timed (price h K N (N+2)) tree) := by
  rw [← clock (h:=h) (K:=K) lt,timed_add]
  apply prepare e s f g n j pos lt.le fits
  intro cs ok
  apply testAll e s d go hk _ odd xs space ns (Nat.sub_le _ _) (Nat.sub_pos_of_lt lt) near back r
  rwa [Nat.sub_sub_self lt.le]

theorem projective (go : Bool → S) {P : S → Cmd S} (hk : 0<K)
    (f g : Vector h) (j : ZMod h) (odd : Odd n)
    (sx : ∀ i, f i ≤ 2*2^A) (sy : ∀ i, g i ≤ 2*2^B)
    (lim : Degree.Projective.size h A B ≤ w) (high : n.size < w) (fit : w ≤ K*N)
    (small : A+2 ≤ K*(n.size/K))
    (r : ∀ out, View e s out N
        (rest K n (cyc f g j) (N-n.size/K) (cyc f g)) (cyc f g j) n 0 →
      Runs P (go (agree n (cyc f g) (cyc f g j))) u (stack out a) b tree) :
    Runs (Parallel.machine e s d j go P) (.inl (.enter false (init h K))) u
      (stack (rows e N f g (fun _ => 0) n 1 (2^(N-n.size/K))) a) b
      (timed (price h K N (N+2)) tree) := by
  obtain ⟨steps,_,width⟩ := Cancel.place hk fit high
  have info (i) := Cancel.distances odd.pos width high fit
    (Cancel.range f g sx sy lim i) (Cancel.range f g sx sy lim j)
  have pos : 0 < n.size/K := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,mul_zero] at small
    omega
  have fits (i) : f i < (2^K)^(n.size/K) := by
    rw [← pow_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) small)
    rw [pow_add]
    have := sx i
    have p : 0 < 2^A := by positivity
    omega
  exact run e s d go hk f g j odd pos (by omega) fits (fun i => (info i).1)
    (info j).2.1 (info j).2.2.1 (fun i => (info i).2.2.2.1) (fun i => (info i).2.2.2.2) r

theorem prices :
    price 13 16384 12 14=440412728 ∧
    price 17 16384 12 14=572535992 ∧
    price 19 16384 12 14=638597624 := by decide +kernel

end BitRace.PowerClass.Parallel

namespace BitRace.PowerClass.Parallel
open Shift.Packed Degree.Projective
variable {n h A B : ℕ} [Fact h.Prime] [Nontrivial (ZMod n)]

theorem accepted {F : Degree.Piece n} {f g : Vector h} (cp : n.Coprime h)
    (p : Represents F.left A f) (q : Represents F.right B g)
    (total : F.left.natDegree+F.right.natDegree=h.totient)
    (lu : IsUnit F.left.leadingCoeff) (ru : IsUnit F.right.leadingCoeff)
    (cut : Nat.gcd F.left.natDegree h.totient ∣ period n h)
    (j : ZMod h) (yes : agree n (cyc f g) (cyc f g j)=true) : Restricts n h := by
  rw [agree,decide_eq_true_eq] at yes
  exact Degree.Projective.conclude (F:=F) cp p q total lu ru cut j yes

end BitRace.PowerClass.Parallel
