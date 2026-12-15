import Mathlib

/-! 完整素数幂的阶是否可用，只取决于一次线性和。 -/
namespace BitRace.Quart
open Finset
variable {G n r d L : ℕ} {S P : Finset ℕ}

def value (G : ℕ) (S : Finset ℕ) := ∏ i ∈ S, (1+G*i)
def packet (n : ℕ) (P : Finset ℕ) := ∏ r ∈ P, r^(n-1).factorization r

theorem linear (G : ℕ) (S : Finset ℕ) :
    value G S ≡ 1+G*(∑ i ∈ S,i) [MOD G*G] := by
  induction S using Finset.induction_on with
  | empty => simp [value,Nat.ModEq]
  | @insert i S hi ih =>
    rw [value,prod_insert hi,sum_insert hi]
    refine ((ih.mul_left (1+G*i))).trans ?_
    rw [show (1+G*i)*(1+G*(∑ j ∈ S,j)) =
      1+G*(i+∑ j ∈ S,j)+G*G*(i*∑ j ∈ S,j) by ring]
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (G*G) (i*∑ j ∈ S,j)))).trans (by rw [add_zero])

theorem carry (hg : 0 < G) (hn : 1 < n) (defn : n = value G S)
    (pr : r.Prime) (rg : r ∣ G) :
    (n-1).factorization r = G.factorization r ↔ ¬r ∣ ∑ i ∈ S,i := by
  have a := linear G S
  rw [← defn,show n=1+(n-1) by omega] at a
  have b := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) a
  have dvd : G ∣ n-1 := (b.dvd_iff (dvd_mul_right G G)).mpr (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := dvd
  rw [hk] at b
  have ne : k ≠ 0 := by intro e;rw [e,mul_zero] at hk;omega
  rw [hk,Nat.factorization_mul hg.ne' ne,Finsupp.add_apply,
    ← (Nat.ModEq.mul_left_cancel' hg.ne' b).dvd_iff rg]
  by_cases dv : r ∣ k
  · have := pr.factorization_pos_of_dvd ne dv
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd dv];simp [dv]

theorem local_val (hg : 0 < G) (hl : 0 < L) (co : G.Coprime L)
    (dd : d ∣ L) (pr : r.Prime) (rg : r ∣ G) :
    (G*d).factorization r = G.factorization r := by
  have u := pr.coprime_iff_not_dvd.mp ((co.of_dvd_left rg).of_dvd_right dd)
  rw [Nat.factorization_mul hg.ne' (Nat.pos_of_dvd_of_pos dd hl).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd u,add_zero]

theorem complete (hg : 0 < G) (hl : 0 < L) (co : G.Coprime L)
    (hn : 1 < n) (defn : n = value G S) (ds : ∀ d ∈ S, d ∣ L)
    (ps : ∀ r ∈ P, r.Prime ∧ r ∣ G) :
    (∀ d ∈ S, packet n P ∣ (1+G*d)-1) ↔ (∑ i ∈ S,i).Coprime (∏ r ∈ P,r) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro passes r hr
    obtain ⟨pr,rg⟩ := ps r hr
    apply Nat.Coprime.symm
    rw [pr.coprime_iff_not_dvd,← carry hg hn defn pr rg]
    have ne : S.Nonempty := by
      by_contra! no
      simp [no,value] at defn
      omega
    obtain ⟨d,hd⟩ := ne
    have dv := passes d hd
    rw [Nat.add_sub_cancel_left] at dv
    have dl : G ∣ n-1 := by
        have e := linear G S
        rw [← defn,show n=1+(n-1) by omega] at e
        have x := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) e
        exact (x.dvd_iff (dvd_mul_right G G)).mpr (dvd_mul_right _ _)
    have ub := (pr.pow_dvd_iff_le_factorization
      (Nat.mul_pos hg (Nat.pos_of_dvd_of_pos (ds d hd) hl)).ne').mp
      ((dvd_prod_of_mem (fun j => j^(n-1).factorization j) hr).trans dv)
    rw [local_val hg hl co (ds d hd) pr rg] at ub
    exact le_antisymm ub ((Nat.factorization_le_iff_dvd hg.ne' (by omega : n-1 ≠ 0)).mpr dl r)
  · intro ok d hd
    rw [Nat.add_sub_cancel_left]
    have eq : packet n P = ∏ r ∈ P, r^G.factorization r := by
      apply prod_congr rfl
      intro r hr
      obtain ⟨pr,rg⟩ := ps r hr
      rw [(carry hg hn defn pr rg).mpr (pr.coprime_iff_not_dvd.mp (ok r hr).symm)]
    rw [eq]
    apply dvd_mul_of_dvd_left
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hg.ne']
    apply prod_dvd_prod_of_subset
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨(ps r hr).1,(ps r hr).2,hg.ne'⟩

end BitRace.Quart
