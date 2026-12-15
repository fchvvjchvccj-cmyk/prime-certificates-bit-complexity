import RaceInlineRelay

/-! 只看下一次入口的 x 与 n 两轨。冗余代表小于 2n，零类有 0 和 n 两种写法。 -/
namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep MulDigit

abbrev Flags := Bool × Bool
def init : Flags := (true,true)
def accept (s : Flags) := !(s.1 || s.2)

variable {K N x y n f g : ℕ} (e : Full K) (d : Codec K)

def observe (w : Wide K) (b : Flags) : Flags :=
  let (x,_,n,_,_) := e.symm (d.symm w).1
  (decide (x.val=0) && b.1,decide (x=n) && b.2)

theorem flags (hx : x<(2^K)^N) (hn : n<(2^K)^N) (y f g m : ℕ) :
    (List.zipWith (join d) (rows e N x y n 0 m) (spare K N f g m)).foldr (observe e d) init =
      (decide (x=0),decide (x=n)) := by
  induction N generalizing x y n f g m with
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
    simp only [rows,spare,List.zipWith_cons_cons,List.foldr_cons,Nat.zero_div,ih hx' hn']
    simp only [observe,join,Equiv.symm_apply_apply,lane,Fin.ext_iff,digit,Prod.mk.injEq]
    constructor <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true,decide_eq_true_eq,h₁,h₂]

theorem verdict (hn : 0<n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (y f g : ℕ) :
    accept ((entry e d N x y n f g).foldr (observe e d) init) = decide ((x:ZMod n)≠0) := by
  simp only [entry,frame,Mont.frame,pow_zero,Nat.div_one,Mont.running]
  rw [flags e d (by omega : x<(2^K)^N) (by omega : n<(2^K)^N)]
  have h : n ∣ x ↔ x=0 ∨ x=n := by
    constructor
    · rintro ⟨m,rfl⟩
      have le : m<2 := by
        by_contra! ge
        have := Nat.mul_le_mul_left n ge
        omega
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp
    · rintro (rfl|rfl) <;> simp
  apply Bool.eq_iff_iff.mpr
  simp [accept,ZMod.natCast_eq_zero_iff,h]

end BitRace.OrbitEnd.Inline.Hardware
