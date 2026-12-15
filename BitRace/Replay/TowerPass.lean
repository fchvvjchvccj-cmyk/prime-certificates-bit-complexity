import BitRace.Replay.HalfGate
import BitRace.EF.Criterion.ProductTime

/-! 整数递推的乘法只扫到最高有效块。往返中同时检查标志以上是否全为零。 -/

namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Frame.Factor.Half

variable {K N x y z t i m c s L : ℕ} {e : Lane K ≃ Column (width K)}

abbrev Scan := Bool × Bool

def look (e : Lane K ≃ Column (width K)) : Frame.Watch.Observe Scan (width K) :=
  fun q col =>
    let (a,_,_,_,mark) := e.symm col
    (q.1 || mark, q.2 && (!q.1 || decide (a.val=0)))

theorem higher (e : Lane K ≃ Column (width K)) (y z t : ℕ)
    (small : x < (2^K)^N) :
    ((rows e N x y z t 0).foldl (look e) (true,true)).2 = true ↔ x=0 := by
  suffices aux : ∀ b : Bool, ((rows e N x y z t 0).foldl (look e) (true,b)).2 = true ↔
      b=true ∧ x=0 by simpa using aux true
  induction N generalizing x y z t with
  | zero => simp only [pow_zero] at small;simp [rows,show x=0 by omega]
  | succ N ih =>
    have up : x/2^K < (2^K)^N := by
      rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    intro b
    simp only [rows,List.foldl_cons,look,Equiv.symm_apply_apply,lane,digit,
      Bool.true_or,Bool.not_true,Bool.false_or,Nat.zero_div]
    rw [ih _ _ _ up]
    have := Nat.mod_add_div x (2^K)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h,a⟩,l⟩
      rw [a,l,mul_zero] at this
      exact ⟨h,by omega⟩
    · rintro ⟨h,rfl⟩
      simp [h]

theorem found (e : Lane K ≃ Column (width K)) (y z t : ℕ)
    (small : x < (2^K)^N) (hi : i < N) :
    ((rows e N x y z t (2^i)).foldl (look e) (false,true)).2 = true ↔ x < (2^K)^(i+1) := by
  induction i generalizing N x y z t with
  | zero =>
    cases N with
    | zero => omega
    | succ N =>
      have up : x/2^K < (2^K)^N := by
        rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
      simp [rows,look,lane]
      exact (higher e _ _ _ up).trans (Nat.div_eq_zero_iff_lt (by positivity))
  | succ i ih =>
    cases N with
    | zero => omega
    | succ N =>
      have up : x/2^K < (2^K)^N := by
        rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
      have he : 2^(i+1)%2=0 := by rw [pow_succ,Nat.mul_mod_left]
      have hv : 2^(i+1)/2=2^i := by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
      simp [rows,look,lane,he,hv]
      rw [ih _ _ _ up (by omega),Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]

def sweep (e : Lane K ≃ Column (width K)) :=
  act (Frame.Watch.watch (rule e) (look e))

def initial (K : ℕ) : Control K × Scan := (init K,false,true)

theorem turn (e : Lane K ≃ Column (width K)) (y z : ℕ) (small : x < (2^K)^N) (hi : i<N) :
    let w := both (sweep e) (initial K) (frame e N x y z i)
    w.2 = frame e N x y z (i+1) ∧ (w.1.2.2=true ↔ x < (2^K)^(i+1)) := by
  simp only [both,sweep,initial,walk_back,EF.Criterion.Sweep.flip_flip,
    show act (Frame.Watch.watch (rule e) (look e)) false = Frame.Watch.watch (rule e) (look e) from rfl,
    Frame.Watch.watched]
  exact ⟨(round_spec e x y z hi).1,found e _ _ _ small hi⟩

def digits (K x : ℕ) := columns K x.size

theorem limits (hk : 0<K) (hx : 0<x) (small : x < (2^K)^N) :
    0 < digits K x ∧ digits K x ≤ N ∧ x < (2^K)^digits K x ∧
    ∀ i < digits K x, x < (2^K)^(i+1) ↔ i+1=digits K x := by
  obtain ⟨a,b,c⟩ := columns_bounds hk (Nat.size_pos.mpr hx)
  unfold digits
  rw [← pow_mul] at small
  have g := Nat.size_le.mpr small
  have eq (j : ℕ) : x < (2^K)^j ↔ x.size ≤ K*j := by rw [← pow_mul,Nat.size_le]
  have d : columns K x.size ≤ N := by
    by_contra! bad
    have h := Nat.mul_le_mul_left K bad
    rw [Nat.mul_succ] at h
    omega
  refine ⟨a,d,(eq _).mpr b,?_⟩
  intro j hj
  rw [eq]
  constructor
  · intro l
    by_contra ne
    have h := Nat.mul_le_mul_left K (show j+1+1 ≤ columns K x.size by omega)
    rw [Nat.mul_succ K (j+1)] at h
    omega
  · rintro e
    rwa [e]

end BitRace.Tower
