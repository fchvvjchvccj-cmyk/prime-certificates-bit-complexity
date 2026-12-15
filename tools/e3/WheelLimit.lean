import tools.e3.WheelTrace

/-! 整张试除表分成任意多批。显式乘积流不满足时限，模 n 累积保持判定。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384}

theorem batches (J : Dispatch.Job e d M A)
    (hm : 131072 ≤ M) (hx : 0 < x) (b c : ℕ) (f : Octant.Target 16384)
    (scan : ∀ n z, Dispatch.reached 16384 M n z → Octant.pick f n z = true →
      x.Coprime n → rest n 3 < root n 3 →
      (∀ q ≤ n.size^2, Nat.Prime q → ¬ q ∣ n) → Listed J n z) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ (∀ a, 1 < a → a ≤ 2^(n.size/53) → ¬ a ∣ n) ∧
      ¬ (J.core le_rfl hm).Deadline n c := by
  obtain ⟨n,p,m,sz,h,no⟩ := Interval.family hm hx (b+c)
  obtain ⟨z,_,pick,live,fit⟩ := h.chosen f
  obtain ⟨xs,cover,w⟩ := scan n z live pick h.wheel fit
    (fun q le hp => no q hp.one_lt (le.trans (missed h.trap.big)))
  refine ⟨n,z,by omega,h.trap.comp,live,pick,no,?_⟩
  intro ok
  have cap := compressed hm J live (by omega : c ≤ n.size)
    ((J.exact_deadline le_rfl hm live.1 c).mp ok) xs cover
  have := w.length_le
  omega

def roll (n : ℕ) (xs : List ℕ) (a : ℕ) :=
  xs.foldl (fun u v => (u*(v%n))%n) (a%n)

theorem roll_eq (xs : List ℕ) (a : ℕ) : roll n xs a = (a*xs.prod)%n := by
  induction xs generalizing a with
  | nil => simp [roll]
  | cons x xs ih =>
    rw [roll,List.foldl_cons,← Nat.mul_mod,← roll,ih,List.prod_cons,mul_assoc]

theorem roll_test (xs : List ℕ) : n.Coprime (roll n xs 1) ↔
    ∀ a ∈ xs, n.Coprime a := by
  have eq : n.Coprime (roll n xs 1) ↔ n.Coprime xs.prod := by
    rw [roll_eq,one_mul,Nat.Coprime,Nat.Coprime,Nat.gcd_comm n (_%_),← Nat.gcd_rec]
  rw [eq]
  clear eq
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.prod_cons,Nat.coprime_mul_iff_right,ih,List.forall_mem_cons]

theorem no_hit (hn : 0 < n) (no : ∀ a, 1 < a → a ≤ 2^(n.size/53) → ¬ a ∣ n)
    (xs : List ℕ) (factors : ∀ a ∈ xs, ∀ q, Nat.Prime q → q ∣ a → q ≤ 2^(n.size/53)) :
    roll n xs 1 < n ∧ n.Coprime (roll n xs 1) := by
  refine ⟨by rw [roll_eq];exact Nat.mod_lt _ hn,(roll_test xs).mpr ?_⟩
  intro a ha
  exact Nat.coprime_of_dvd fun q hq qn qa => no q hq.one_lt (factors a ha q hq qa) qn

end BitRace.Replay.Composite.Early
