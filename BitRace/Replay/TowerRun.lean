import BitRace.Replay.TowerTable

/-! 由当前值决定是否继续。第一次达到或超过目标就退出，包含最后一次可能的超越。 -/

namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Frame.Factor.Half

variable {K N x y z t i m c s L : ℕ} {e : Lane K ≃ Column (width K)}

def grow (c x : ℕ) := x*(x+c)

def term (c x : ℕ) (s : ℕ) := (grow c)^[s] x

theorem advance (c x s : ℕ) : term c x (s+1)=term c (grow c x) s :=
  Function.iterate_succ_apply _ _ _

theorem last (c x s : ℕ) : term c x (s+1)=grow c (term c x s) :=
  Function.iterate_succ_apply' _ _ _

theorem rises (hx : 2 ≤ x) (c : ℕ) : x < grow c x := by
  unfold grow
  nlinarith

theorem high (hx : 2 ≤ x) (c s : ℕ) : 2 ≤ term c x s := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [last];exact ih.trans (rises ih _).le

theorem power (hx : 2 ≤ x) (c s : ℕ) : 2^(2^s) ≤ term c x s := by
  induction s with
  | zero => exact hx
  | succ s ih =>
    rw [pow_succ,pow_mul,last,grow,sq]
    exact Nat.mul_le_mul ih (ih.trans (Nat.le_add_right _ _))

structure FirstCross (c x z s : ℕ) : Prop where
  prior : ∀ i < s, term c x i < z
  endAt : z ≤ term c x s

theorem locate (c : ℕ) (hx : 2 ≤ x) (lt : x < z) :
    ∃ s, 0 < s ∧ FirstCross c x z s := by
  have h : ∃ i, z ≤ term c x i := by
    refine ⟨z.size.size,?_⟩
    exact ((Nat.lt_size_self z).le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.lt_size_self z.size).le)).trans (power hx _ _)
  have h₀ := Nat.find_spec h
  refine ⟨Nat.find h,?_,fun i hi => lt_of_not_ge (Nat.find_min h hi),h₀⟩
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le] at h₀
  exact lt.not_ge h₀

theorem stop_bound (hx : 2 ≤ x) (cross : FirstCross c x z s) : s ≤ z.size.size := by
  by_contra! bad
  have lt := cross.prior _ bad
  exact lt.not_ge (((Nat.lt_size_self z).le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.lt_size_self z.size).le)).trans (power hx _ _))

def bill (K N c x : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => price K N x + bill K N c (grow c x) s

def ready (e : Lane K ≃ Column (width K)) (N c x z : ℕ) :=
  frame e N x (x+c) z 0

variable {S : Type} (e : Lane K ≃ Column (width K)) (go : Bool → S) (P : S → Cmd S)
  {u a b : Bits} {tree : Tree}

theorem run (hk : 0<K) (hx : 2≤x) (hc : c<2^K) (pos : 0<s)
    (cross : FirstCross c x z s) (fit : grow c z < (2^K)^N)
    (r : Runs P (go (decide (term c x s=z))) u
      (stack (ready e N c (term c x s) z) a) (List.replicate s true ++ b) tree) :
    Runs (code e c go P) (.inl (again K)) u (stack (ready e N c x z) a) b
      (timed (bill K N c x s) tree) := by
  induction s generalizing x b with
  | zero => omega
  | succ s ih =>
    have xz : x<z := cross.prior 0 (by omega)
    have safe : x*(x+c)<(2^K)^N :=
      (Nat.mul_le_mul xz.le (Nat.add_le_add_right xz.le c)).trans_lt fit
    have hz : z<(2^K)^N := (rises (by omega : 2≤z) c).trans fit
    rw [bill,timed_add]
    refine step e c go P hk (by omega) hc safe hz ?_
    rw [advance,List.replicate_succ',List.append_assoc] at r
    cases s with
    | zero =>
      have ge : z ≤ x*(x+c) := cross.endAt
      rw [verdict,ite_eq_right (not_lt.mpr ge)]
      exact resume e c go P r
    | succ s =>
      have lt : x*(x+c)<z := cross.prior 1 (by omega)
      rw [verdict,ite_eq_left lt]
      have sub : FirstCross c (grow c x) z (s+1) := by
        refine ⟨fun i hi => ?_,?_⟩
        · rw [← advance];exact cross.prior _ (by omega)
        · rw [← advance];exact cross.endAt
      exact ih (hx.trans (rises hx c).le) (by omega) sub r

end BitRace.Tower
