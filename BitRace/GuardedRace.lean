import BitRace.Replay.ScoutTransfer
import BitRace.Replay.FrameDigest

/-! The modulus is a fixed parameter of the finite control.
All its prime factors must lie below the input threshold.
The product itself need not fit an input of that width. -/
namespace BitRace.Focus.Scout
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep EF.Criterion.Mont
open BitRace.Frame.Watch Marked.MontGuard
variable {K m M p n h : ℕ}

def FilterSize (M m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p.size < M

theorem FilterSize.of_small (positive : 0 < m) (low : m.size < M) : FilterSize M m := by
  intro p _ dv
  have up := (Nat.le_of_dvd positive dv).trans_lt (Nat.lt_size_self _)
  exact (Nat.size_le.mpr up).trans_lt low

theorem FilterSize.merge {r : ℕ} (a : FilterSize M m) (b : FilterSize M r) :
    FilterSize M (m*r) := by
  intro p hp dv
  exact (hp.dvd_mul.mp dv).elim (a p hp) (b p hp)

theorem FilterSize.skip (a : FilterSize M m) (hp : p.Prime) (big : M ≤ p.size) :
    p.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun dv => (a p hp dv).not_ge big

variable (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)

def sieve (m : ℕ) [NeZero m] (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : FilterSize M m) :
    Scout e d M (Info m) where
  init := Frame.Watch.init m
  read := readMod m e d
  stop s := decide (Nat.gcd m s.1.val ≠ 1)
  kill n := decide (Nat.gcd m n ≠ 1)
  report n x big _ := by
    have low : n < (2^K)^(limbs n.size K) := by
      have bound := Marked.MontGuard.fits hk (hm.trans big)
      have := pow_pos (by positivity : 0 < 2^K) (limbs n.size K)
      omega
    unfold Frame.ready Frame.Watch.init
    simp only [read_fold _ _ low,one_mul,zero_add,ZMod.val_natCast]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Nat.gcd_comm m (n%m),← Nat.gcd_rec]
  sound n big _ hit hp :=
    (of_decide_eq_true hit) (safe.skip hp big).symm.gcd_eq_one

theorem sieve_iff (m : ℕ) [NeZero m] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : FilterSize M m) :
    (sieve e d m hk hm safe).kill n=false ↔ n.Coprime m := by
  simp [sieve,Nat.Coprime,Nat.gcd_comm m n]

theorem rejects (m : ℕ) [NeZero m] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : FilterSize M m) (factor : 1<h) (small : h ∣ m) (hit : h ∣ n) :
    (sieve e d m hk hm safe).kill n=true := by
  rw [← Bool.not_eq_false,sieve_iff]
  intro cp
  have eq := Nat.dvd_one.mp (show h ∣ 1 by
    rw [← cp.gcd_eq_one]
    exact Nat.dvd_gcd hit small)
  omega

end BitRace.Focus.Scout


/-! A hit is rejected before the five modular operations.
The charge includes the original sampled bit, frame and reader,
with the verifier tail test itemized separately. -/
namespace BitRace.Focus.Scout
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K M n m c : ℕ} {Q S : Type}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
  (hk : 16384 ≤ K) (hm : 8*K ≤ M)

theorem hit_cost (large : M ≤ n.size) (odd : Odd n) (hit : D.kill n=true)
    (z : Bits) (len : z.length = Sample.width 0 n.size) :
    let R := (D.plan T (Sample.regular 0) hk hm (Brief.fits hk hm)).tree n
    R.accept z=false ∧ R.time z + (5*limbs n.size K+5)*trip K n.size =
      Sample.common 0 K n.size := by
  have h := D.book T (Sample.regular 0) hk hm (Brief.fits hk hm)
  have eq := D.spared T large odd hit z
  rw [T.exact_work large odd len] at eq
  have r := h.time n z len
  rw [cost] at r
  refine ⟨(h.accepts n z len).trans (D.short T large odd hit z).1,?_⟩
  rw [r,Sample.common]
  omega

theorem short_time {e' : Lane 16384 ≃ Column (MulDigit.width 16384)} {d' : Mont.Ext 16384}
    (D : Scout e' d' 131072 Q)
    (T : Engine e' d' (Brief.keep 16384) 131072 (Sample.width 0) S)
    (b : n.size=131072) (odd : Odd n) (hit : D.kill n=true) (z : Bits) (len : z.length=1) :
    let R := (D.plan T (Sample.regular 0) le_rfl (by decide) (Brief.fits le_rfl (by decide))).tree n
    R.accept z=false ∧ R.time z=10868578 := by
  have length : z.length=Sample.width 0 n.size := by rw [Brief.one,len]
  obtain ⟨no,t⟩ := D.hit_cost T le_rfl (by decide) (by omega) odd hit z length
  have front : Sample.generated 0 16384 131072=158328379 := Brief.tiny_words.2.2.1
  rw [Sample.generated,Brief.one] at front
  have count : limbs 131072 16384 = 9 := by decide +kernel
  have turn : trip 16384 131072 = 2949196 := by decide +kernel
  rw [b,count,turn] at t
  exact ⟨no,by omega⟩

end BitRace.Focus.Scout
