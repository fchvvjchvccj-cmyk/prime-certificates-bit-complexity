import tools.e3.QuartExit
import tools.e3.QuartCarry

/-! 九阶门的整帧计价和反例子族。计价给出排程的代数界，不假定已将它编译到逐条指令。 -/
namespace BitRace.Quart
open Finset BitRace.Replay.Composite

def ninePrice (b : ℕ) (pure : Bool) :=
  let N := ForceLoop.cols b
  let W := (9*16384+2)*N+1
  let trips := if pure then 4*N+16 else 3*N+7
  16384+3+3*b+1+3*W+1+4*W*trips+1

theorem nine_cap {b : ℕ} (big : 131072 ≤ b) (pure : Bool) :
    50*ninePrice b pure ≤ b^2 ∧ ninePrice b pure < CM.V b := by
  have hi : 8*16384*ForceLoop.cols b ≤ 9*b+8 := by unfold ForceLoop.cols;omega
  have a := Nat.mul_le_mul hi hi
  have g := Nat.mul_le_mul big (le_refl b)
  have h : 50*ninePrice b pure ≤ b^2 := by
    cases pure <;> simp only [ninePrice,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hi,a,g,big,Nat.zero_le (ForceLoop.cols b)]
  have := CM.V_lower (by omega : 65 ≤ b)
  exact ⟨h,by omega⟩

theorem carry_limit {B n z x u v : ℕ} (hb : 0 < B) (hz : z < 3*n) (hx : x < 2*n)
    (hu : u < B) (hv : v < B) : (z+u*x+v*n)/B < 3*n := by
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  nlinarith [Nat.mul_le_mul (show u+1 ≤ B by omega) hx.le,
    Nat.mul_le_mul_right n (show v+1 ≤ B by omega)]

theorem block {n L G : ℕ} {S : Finset ℕ} (hg : 0 < G) (hl : 0 < L)
    (co : G.Coprime L) (gn : G.factorization 3=1)
    (hn : 1 < n) (defn : n=value G S) (ds : ∀ d ∈ S, d ∣ L)
    (pr : ∀ d ∈ S, (1+G*d).Prime) (sum : 3 ∣ ∑ d ∈ S,d) :
    9 ∣ n-1 ∧ ∀ x : ZMod n, poly 3 1 x ≠ 0 := by
  have rg : 3 ∣ G := by
    by_contra nd
    rw [Nat.factorization_eq_zero_of_not_dvd nd] at gn
    contradiction
  have a := linear G S
  rw [← defn,show n=1+(n-1) by omega] at a
  have b := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) a
  have nine : 9 ∣ n-1 := (b.dvd_iff (Nat.mul_dvd_mul rg rg)).mpr (Nat.mul_dvd_mul rg sum)
  have ne : S.Nonempty := by
    by_contra! no
    simp [no,value] at defn
    omega
  obtain ⟨d,hd⟩ := ne
  have cn : Nat.Coprime 3 n := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    have q : 1 ≡ n [MOD 3] := (Nat.modEq_iff_dvd' hn.le).mpr
      (dvd_trans (by decide : 3 ∣ 9) nine)
    exact fun h => (by decide : ¬3 ∣ 1) ((q.dvd_iff dvd_rfl).mpr h)
  have dv : 1+G*d ∣ n := by rw [defn,value];exact dvd_prod_of_mem _ hd
  refine ⟨nine,?_⟩
  intro x good
  have h := required Nat.prime_three cn (pr d hd) dv good
  rw [Nat.add_sub_cancel_left,Nat.prime_three.pow_dvd_iff_le_factorization
    (Nat.mul_pos hg (Nat.pos_of_dvd_of_pos (ds d hd) hl)).ne',
    local_val hg hl co (ds d hd) Nat.prime_three rg,gn] at h
  omega

end BitRace.Quart
