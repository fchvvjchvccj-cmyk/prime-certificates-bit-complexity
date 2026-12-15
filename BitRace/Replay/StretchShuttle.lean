import BitRace.Replay.StretchTracks

/-! Insert one registered quadratic test ahead of a framed program.
The raw interface is deliberately the trace of a packet test, not an
assumption that the residual program already decides primality. -/
namespace BitRace.PowerClass.Stretch.Exchange
open Replay

structure Square (S T : Type) where
  attach : (S → Cmd S) → S → T → Cmd T
  entry : T

variable {I S T : Type} {K J n x u m : ℕ}

def Square.RunsOnce (D : Square S T) (R : Rail) (B : ℕ) : Prop :=
  ∀ (P : S → Cmd S) (s : S) (w : Bits) (t : Tree) (k N n x : ℕ),
    1 < B → 0 < k → (B^2)^k = 2^N → n < 2^N → 1 < 2^N → x < 2^N → 16*n+9 < 2^N →
    (Screen.flag n = false → Runs P s w (R.wire N n 1 x) [] t) →
    Runs (D.attach P s) D.entry w (R.wire N n 1 x) []
      (timed ((3*k+3)*(36*N+2)) (if Screen.flag n then .halt false else t))

abbrev Return (K u : ℕ) (S : Type) := Positions (Option (Column u)) (9*K-1) (u+1) S
abbrev Outer (K u : ℕ) (T : Type) := Positions Bool u (9*K-1+1) T

theorem finite_return [Fintype S] : Nonempty (Fintype (Return K u S)) := by
  let : Fintype (Column u) := (List.finite_length_eq Bool u).fintype
  exact ⟨inferInstance⟩

theorem finite_outer [Fintype T] : Nonempty (Fintype (Outer K u T)) := ⟨inferInstance⟩

def roundtrip (D : Square (Return K u S) T) (C : Codec u (9*K-1))
    (P : S → Cmd S) (s : S) : Outer K u T → Cmd (Outer K u T) :=
  table C.encode (fun _ => D.entry) (D.attach
    (table C.decode (fun _ => s) P) (.inl (.next none)))

theorem fits (h : 5 ≤ K) (fit : n < (2^K)^J) :
    n < 2^(K*(J+1)) ∧ 1 < 2^(K*(J+1)) ∧ 16*n+9 < 2^(K*(J+1)) := by
  have radix := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have enough : 16*(n+1) ≤ 2^(K*(J+1)) := by
    rw [pow_mul,pow_succ']
    exact Nat.mul_le_mul (by exact le_trans (by decide : 16 ≤ 2^5) radix) fit
  omega

theorem half_radix (h : 5 ≤ K) (even : 2 ∣ K) (J : ℕ) :
    1 < 2^(K/2) ∧ ((2^(K/2))^2)^(J+1) = 2^(K*(J+1)) := by
  refine ⟨Nat.one_lt_two_pow (by omega),?_⟩
  rw [← pow_mul (2:ℕ) (K/2) 2,Nat.div_mul_cancel even,← pow_mul]

def price (u K J n t : ℕ) :=
  pre u (9*K-1) J + (roots K J + if Screen.flag n then 0 else post u (9*K-1) J + t)

def answer (n : ℕ) (a : Bool) := if Screen.flag n then false else a

theorem shuttle {D : Square (Return K u S) T} {R : Rail} {A : Adapter I K u m}
    (ok : D.RunsOnce R (2^(K/2))) (hk : 0 < K) (large : 5 ≤ K) (even : 2 ∣ K)
    (pos : 0 < J) (nf : n < (2^K)^J) (xf : x < (2^K)^J)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {P : S → Cmd S} {s : S} {w : Bits} {a : Bool} {t : ℕ}
    (tail : Screen.flag n=false → Runs P s w (stack (Trim.frame A.raw J n x) []) []
      (timed t (.halt a))) :
    Runs (roundtrip D (R.codec hk A) P s) (.inl (.next true)) w
      (stack (Trim.frame A.raw J n x) []) []
      (timed (price u K J n t) (.halt (answer n a))) := by
  let C := R.codec hk A
  let cs := Trim.frame A.raw J n x
  let back := table C.decode (fun _ => s) P
  have raw : C.raw cs = R.wire (K*(J+1)) n 1 x :=
    R.payload hk A J n x true src nf xf (fun h => (pos.ne' h).elim)
  have after (miss : Screen.flag n=false) : Runs back (.inl (.next none))
      w (R.wire (K*(J+1)) n 1 x) []
      (timed (post u (9*K-1) J) (timed t (.halt a))) := by
    have ret := C.inward P s cs (R.faithful hk A J n x true src) (tail miss)
    rw [raw,show cs.length=J from Trim.frame_length _ _ _ _] at ret
    exact ret
  obtain ⟨hb,eq⟩ := half_radix large even J
  obtain ⟨hn,hf,ht⟩ := fits large nf
  have stage := ok back (.inl (.next none)) w _ (J+1) _ n x hb (Nat.succ_pos _) eq hn hf
    (fits large xf).1 ht after
  rw [← raw] at stage
  have enter := C.outward _ _ cs stage
  rw [show cs.length=J from Trim.frame_length _ _ _ _] at enter
  unfold price answer
  rw [timed_add,timed_add]
  cases b : Screen.flag n <;> rw [b] at enter
  · simp only [Bool.false_eq_true,ite_false,timed_add]
    exact enter
  · exact enter

end BitRace.PowerClass.Stretch.Exchange
