import BitRace.Replay.LocalRead

/-! A single round trip compares two arbitrary slots, returning
the Boolean result to an arbitrary continuation. The modulus is
odd and may be composite. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Cyclic Replay
variable {K N x y n : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

theorem verdict (e : Cell K ≃ Column (span K)) (A : Digit K) (odd : Odd n)
    (cap : 2*A.val < 2^K) (left : x ≤ A.val*n) (right : y ≤ A.val*n)
    (many : 0 < N) (hx : x < (2^K)^N) (hy : y < (2^K)^N) (hn : n < (2^K)^N) :
    done' ((strip e N x y n 1).foldl (read e A) (start K)) = true ↔ x ≡ y [MOD n] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero many.ne'
  rw [pow_succ] at hx hy hn
  rw [strip,List.foldl_cons,tail _ _ _ _ _ _ _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hx)
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hy)
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hn)]
  simp only [read,Equiv.symm_apply_apply]
  have scanned := one A (start K) x y n 1
  dsimp only at scanned
  rw [scanned,exact_iff A odd cap left right]
  simp [start,val]

def price (K N : ℕ) := (12*K+8)*N+4

noncomputable def observer (e : Cell K ≃ Column (span K)) (A : Digit K)
    (go : Bool → S) (P : S → Cmd S) :=
  Frame.Watch.table (act (Frame.Watch.plain (read e A))) (go ∘ done') P

theorem compare_slots (e : Cell K ≃ Column (span K)) (A : Digit K)
    {P : S → Cmd S} (go : Bool → S) (odd : Odd n)
    (cap : 2*A.val < 2^K) (left : x ≤ A.val*n) (right : y ≤ A.val*n)
    (many : 0 < N) (hx : x < (2^K)^N) (hy : y < (2^K)^N) (hn : n < (2^K)^N)
    (later : Runs P (go (decide (x%n=y%n))) u (stack (strip e N x y n 1) a) b tree) :
    Runs (observer e A go P) (.inl (.enter false (start K))) u
      (stack (strip e N x y n 1) a) b (timed (price K N) tree) := by
  have ans : done' ((strip e N x y n 1).foldl (read e A) (start K)) = decide (x%n=y%n) :=
    Bool.eq_iff_iff.mpr ((verdict e A odd cap left right many hx hy hn).trans decide_eq_true_iff.symm)
  have eq : cost (span K) (strip e N x y n 1).length=price K N := by
    rw [length_strip]
    unfold cost span price
    ring
  rw [← eq]
  apply Frame.Watch.observe (read e A) (go ∘ done') (start K)
  rw [Function.comp_apply,ans]
  exact later

end BitRace.PowerClass.Shift.Packed.LocalTest


/-! On half-width data the quotient is bounded by an
auxiliary-modulus constant. One anchored comparison per
non-anchor slot suffices. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open Finset Polynomial EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Cyclic
variable {n h K N a : ℕ} [NeZero h]

def offset (h n : ℕ) := h*2^((n.size+1)/2)

theorem low (odd : Odd n) (x y : ZMod h → ℕ)
    (sx : Flat (offset h n) x) (sy : Flat (offset h n) y) (i : ZMod h) :
    cyc x y i ≤ 8*h^3*n := (cap x y sx sy i).trans (halfBound odd.pos)

theorem criterion [Nontrivial (ZMod n)] (_odd : Odd n) (cp : n.Coprime h)
    (x : ZMod h → ℕ) (sx : Flat (offset h n) x) (unit : a.Coprime h)
    (j : ZMod h) :
    let f := pol (centred n (offset h n) x)
    let c := cyc x (x ∘ rotate unit)
    X^h-1 ∣ f*perm h a f ↔ ∀ i, c i ≡ c j [MOD n] := by
  let y := x ∘ rotate unit
  have sy := same_mass x sx (rotate unit)
  dsimp only
  rw [permutes _ unit,Packed.check,anchor _ _ sx sy cp j]
  apply forall_congr'
  intro i
  change cyc (centred n (offset h n) x) (centred n (offset h n) y) i=0 ↔ _
  rw [correct _ _ sx sy,sub_eq_zero,ZMod.natCast_eq_natCast_iff]

theorem full [Nontrivial (ZMod n)] (e : Cell K ≃ Column (span K)) (A : Digit K)
    (odd : Odd n) (cp : n.Coprime h) (size : A.val=8*h^3) (fits : 2*A.val < 2^K)
    (pos : 0 < N) (space : A.val*n < (2^K)^N)
    (x : ZMod h → ℕ) (sx : Flat (offset h n) x) (unit : a.Coprime h)
    (j : ZMod h) :
    let f := pol (centred n (offset h n) x)
    let c := cyc x (x ∘ rotate unit)
    X^h-1 ∣ f*perm h a f ↔
      ∀ i, i ≠ j → done' ((strip e N (c i) (c j) n 1).foldl (read e A) (start K))=true := by
  let c := cyc x (x ∘ rotate unit)
  have bound (i) : c i ≤ A.val*n := by
    rw [size]
    exact low odd _ _ sx (same_mass x sx (rotate unit)) i
  have hi : 0 < h := NeZero.pos h
  have amount : 0 < A.val := by rw [size];positivity
  have limit := (Nat.le_mul_of_pos_left n amount).trans_lt space
  have check (i) := verdict e A odd fits (bound i) (bound j) pos
    ((bound i).trans_lt space) ((bound j).trans_lt space) limit
  dsimp only
  have reduction := criterion odd cp x sx unit j
  dsimp only at reduction
  rw [reduction]
  refine ⟨fun all i _ => (check i).mpr (all i),?_⟩
  intro tests i
  by_cases eq : i=j
  · subst i
    exact Nat.ModEq.refl _
  exact (check i).mp (tests i eq)

theorem example_cost :
    price 16384 9 = 1769548 ∧ 12*price 16384 9 = 21234576 ∧
      22*price 16384 9 = 38930056 := by decide +kernel

end BitRace.PowerClass.Shift.Packed.LocalTest
