import tools.e3.SingleLate
import BitRace.Replay.FrameDigest
import BitRace.FixedFraction

/-! 在复位后的真实交错帧读任一固定轮模数。命中时保留整帧并直接停机。 -/
namespace BitRace.Replay.Composite.SingleLate.Wheel

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Marked.MontGuard
open BitRace.Frame.Watch

variable {t : ℕ} {S : Type} {m n M : ℕ} {z : Bits}
    {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}

def back (L : S → Cmd S) : Unit ⊕ S → Cmd (Unit ⊕ S)
  | .inl _ => .halt false
  | .inr s => Frame.Watch.lift (L s)

theorem keep {L : S → Cmd S} {s : S} {u a b : Bits} {tree : Tree}
    (r : Runs L s u a b tree) : Runs (back L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [back,h];rfl)
  | read h _ ih => exact .read (by rw [back,h];rfl) ih
  | toss h _ _ jh kh => exact .toss (by rw [back,h];rfl) jh kh
  | putA h _ ih => exact .putA (by rw [back,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [back,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [back,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [back,h];rfl) ih

abbrev Board (m : ℕ) (S : Type) := Sweep.PC (Info m) (Mont.wide 16384) ⊕ (Unit ⊕ S)

theorem finite [NeZero m] [Fintype S] : Nonempty (Fintype (Board m S)) :=
  (Frame.Watch.fixed (K:=16384) (m:=m) (S:=Unit ⊕ S)).1

def route (m : ℕ) (s : S) (r : ℕ) : Unit ⊕ S :=
  if m.Coprime r then .inr s else .inl ()

def toll (n : ℕ) := Sweep.cost (Mont.wide 16384) (limbs n.size 16384)

variable (J : Dispatch.Job e d M S)

def attach (m : ℕ) [NeZero m] (hm : 131072 ≤ M) : Dispatch.Job e d M (Board m S) where
  L := Frame.Watch.table (act (plain (readMod m e d))) (exit (route m J.q)) (back J.L)
  q := .inl (.enter false (init m))
  yes n z := if m.Coprime n then J.yes n z else false
  steps n z := toll n + if m.Coprime n then J.steps n z else 0
  run n z live := by
    have hb := hm.trans live.1
    have fit := fits le_rfl (by omega : 8*16384 ≤ n.size)
    have hn := live.2.1.pos
    unfold toll
    rw [← Frame.timed_ticks]
    apply extract _ _ (by omega : n < (2^16384)^limbs n.size 16384)
    have cp : m.Coprime (n%m) ↔ m.Coprime n := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm m (n%m),← Nat.gcd_rec]
    unfold route
    by_cases h : m.Coprime n
    · simp only [cp,ite_eq_left h]
      exact keep (J.run n z live)
    · simp only [cp,h,ite_false,TwoTests.ticks]
      exact .halt rfl

theorem preserve [NeZero m] (hm : 131072 ≤ M) (hp : n.Prime) (lt : m < n) :
    (attach J m hm).yes n z = J.yes n z ∧
    (attach J m hm).steps n z = toll n + J.steps n z := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) lt)).symm
  simp only [attach,ite_eq_left hc,and_self]

theorem caught [NeZero m] (hm : 131072 ≤ M) (h : Period t) (hd : 65537 ∣ m) :
    (attach J m hm).yes (input t) z = false ∧
    (attach J m hm).steps (input t) z = (20*16384+8)*limbs (input t).size 16384+4 ∧
    (attach J m hm).steps (input t) z ≤ 26*(input t).size := by
  have no : ¬ m.Coprime (input t) := fun hc =>
    (by decide : 65537 ≠ 1) (Nat.eq_one_of_dvd_coprimes hc hd h.dv)
  have ht := h.big
  have hb := h.large
  simp only [attach,no,ite_false,add_zero,toll]
  exact ⟨trivial,price,linear le_rfl (by omega)⟩

theorem remaining [NeZero m] (hm : 131072 ≤ M) (no : ¬ m.Coprime n) :
    (attach J m hm).Remaining n 0 := by
  intro z live
  have hb := hm.trans live.1
  have pre := Dispatch.Job.fixed_share (K:=16384) le_rfl (q:=69) (by decide) hb
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have sq : 131072*n.size ≤ n.size^2 := by
    rw [sq];exact Nat.mul_le_mul_right _ hb
  have low : (attach J m hm).steps n z ≤ 26*n.size := by
    simp only [attach,no,ite_false,add_zero,toll]
    exact linear le_rfl hb
  omega

theorem deadline [NeZero m] (hm : 131072 ≤ M) (no : ¬ m.Coprime n) (big : M ≤ n.size) :
    ((attach J m hm).core le_rfl hm).Deadline n 0 :=
  ((attach J m hm).exact_deadline le_rfl hm big 0).mpr (remaining J hm no)

theorem resolved [NeZero m] (hm : 131072 ≤ M) (h : Period t) (hd : 65537 ∣ m)
    (big : M ≤ (input t).size) :
    ((attach J m hm).core le_rfl hm).Deadline (input t) 0 :=
  deadline J hm (fun hc => (by decide : 65537 ≠ 1) (Nat.eq_one_of_dvd_coprimes hc hd h.dv)) big

end BitRace.Replay.Composite.SingleLate.Wheel
