import RaceInlineSix

/-! 两因子末乘沿用原四轨蒙哥马利帧，回扫检查累积轨是否与零或模数相等。 -/
namespace BitRace.OrbitEnd.Inline.Narrow
open EF.Criterion Replay Sweep MulDigit Hardware
open LucasWatch (attach attached)

variable {K N x y n : ℕ} (e : Full K)

def observe (c : Col K) (s : Flags) : Flags :=
  let (_,_,n,t,_) := e.symm c
  (decide (t.val=0) && s.1,decide (t=n) && s.2)

theorem flags (hx : x<(2^K)^N) (hn : n<(2^K)^N) (y : ℕ) :
    (rows e N 0 y n x 0).foldr (observe e) init=(decide (x=0),decide (x=n)) := by
  induction N generalizing x y n with
  | zero =>
    rw [pow_zero] at hx hn
    rw [show x=0 by omega,show n=0 by omega];rfl
  | succ N ih =>
    rw [pow_succ] at hx hn
    have hx' := (Nat.div_lt_iff_lt_mul (show 0<2^K by positivity)).mpr hx
    have hn' := (Nat.div_lt_iff_lt_mul (show 0<2^K by positivity)).mpr hn
    have h₁ : x%2^K=0 ∧ x/2^K=0 ↔ x=0 := by
      constructor
      · rintro ⟨a,b⟩;simpa [a,b] using (Nat.mod_add_div x (2^K)).symm
      · rintro rfl;simp
    have h₂ : x%2^K=n%2^K ∧ x/2^K=n/2^K ↔ x=n := by
      constructor
      · rintro ⟨a,b⟩
        exact (Nat.mod_add_div x (2^K)).symm.trans (by rw [a,b,Nat.mod_add_div])
      · rintro rfl;exact ⟨rfl,rfl⟩
    simp only [rows,List.foldr_cons,Nat.zero_div,ih hx' hn']
    simp only [observe,Equiv.symm_apply_apply,lane,Fin.ext_iff,digit,Prod.mk.injEq]
    constructor <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true,decide_eq_true_eq,h₁,h₂]

def hit (n x y : ℕ) := decide ((x:ZMod n)*y≠0)

theorem verdict {z : ℕ} (ho : Odd n) (hR : 4*n≤(2^K)^N) (hz : z<2*n)
    (hc : (2^K)^N*z ≡ x*y [MOD n]) :
    accept ((rows e N 0 y n z 0).foldr (observe e) init) = hit n x y := by
  obtain ⟨d⟩ := codecs K
  have hv := Hardware.verdict e d (by omega : 0<n) hR hz y 0 0
  simp only [entry,Hardware.frame,Mont.frame,pow_zero,Nat.div_one,Mont.running] at hv
  rw [Hardware.flags e d (by omega : z<(2^K)^N) (by omega : n<(2^K)^N)] at hv
  rw [flags e (by omega : z<(2^K)^N) (by omega : n<(2^K)^N),hv]
  have hu := (ZMod.isUnit_iff_coprime ((2^K)^N) n).mpr (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  rw [Nat.cast_mul,Nat.cast_mul] at h
  apply Bool.eq_iff_iff.mpr
  rw [hit,decide_eq_true_eq,decide_eq_true_eq,←h]
  exact ⟨fun ne bad => ne (hu.mul_left_cancel (bad.trans (mul_zero _).symm)),
    fun ne bad => ne (by rw [bad,mul_zero])⟩

end BitRace.OrbitEnd.Inline.Narrow
