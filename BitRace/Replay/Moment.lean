import BitRace.Replay.Uneven

/-! 对所有普通短整数求约数函数的高次矩。每次把一个约数和余商送入对应的位长箱，不调用素数分布定理。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

def moment (W j : ℕ) := ∑ x ∈ range (2^W), x.divisors.card^j
def boxes (W : ℕ) := (range W).sigma fun l => range (2^(l+1)) ×ˢ range (2^(W-l))

theorem split_moment (W j : ℕ) :
    moment W (j+1) ≤ ∑ l ∈ range W, moment (l+1) j * moment (W-l) j := by
  let S := (range (2^W)).sigma fun x => x.divisors
  let code (x : Σ _i : ℕ, ℕ) : Σ _i : ℕ, ℕ × ℕ := ⟨x.2.size-1,x.2,x.1/x.2⟩
  have facts {x : Σ _i : ℕ, ℕ} (hx : x ∈ S) :
      code x ∈ boxes W ∧ x.1/x.2*x.2=x.1 := by
    obtain ⟨mem,div⟩ := mem_sigma.mp hx
    obtain ⟨hd,ne⟩ := Nat.mem_divisors.mp div
    have pos := Nat.pos_of_ne_zero ne
    have lo := Nat.size_pos.mpr (Nat.pos_of_dvd_of_pos hd pos)
    have lt := mem_range.mp mem
    have up : x.2.size ≤ W := Nat.size_le.mpr ((Nat.le_of_dvd pos hd).trans_lt lt)
    have eq := Nat.div_mul_cancel hd
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr ?_,mem_product.mpr
      ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩,eq⟩
    · dsimp [code]; omega
    · dsimp [code]; exact Nat.size_le.mp (by omega)
    · dsimp [code]
      by_contra! too
      have h := Nat.mul_le_mul too (Nat.lt_size.mp (show x.2.size-1<x.2.size by omega))
      rw [← pow_add,Nat.sub_add_cancel (by omega),eq] at h
      omega
  calc
    _ = ∑ x ∈ S, x.1.divisors.card^j := by
      unfold moment S
      rw [sum_sigma]
      simp [pow_succ',smul_eq_mul]
    _ ≤ ∑ y ∈ boxes W, y.2.1.divisors.card^j*y.2.2.divisors.card^j := by
      apply sum_le_sum_of_injOn code
      · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy eq
        have a := (facts hx).2
        have b := (facts hy).2
        have hd := congrArg (fun z : Σ _i : ℕ, ℕ × ℕ => z.2.1) eq
        have hv := congrArg (fun z : Σ _i : ℕ, ℕ × ℕ => z.2.2) eq
        dsimp [code] at hd hv a b
        subst e
        rw [hv,b] at a
        rw [a]
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (facts hx).1
      · intro x hx
        rw [← mul_pow]
        apply Nat.pow_le_pow_left
        have g : x.1 = (code x).2.1*(code x).2.2 := by
          rw [mul_comm];exact (facts hx).2.symm
        rw [g,Nat.divisors_mul]
        exact card_mul_le
      · intros; exact Nat.zero_le _
    _ = _ := by
      unfold boxes moment
      simp only [sum_sigma,sum_product,sum_mul_sum]

theorem moment_le (j W : ℕ) : moment W j ≤ 2^W * (2*W)^(2^j-1) := by
  induction j generalizing W with
  | zero => simp [moment]
  | succ j ih =>
    apply (split_moment W j).trans
    calc
      _ ≤ ∑ _l ∈ range W, 2^(W+1)*((2*W)^(2^j-1))^2 := by
        apply sum_le_sum
        intro l hl
        have lt := mem_range.mp hl
        apply (Nat.mul_le_mul (ih _) (ih _)).trans
        rw [mul_mul_mul_comm,← pow_add,show l+1+(W-l)=W+1 by omega, sq]
        gcongr <;> omega
      _ = _ := by
        rw [sum_const,card_range,smul_eq_mul,←pow_mul,
          show 2^(j+1)-1=(2^j-1)*2+1 by rw [pow_succ]; have := Nat.one_le_two_pow (n:=j);omega,
          pow_succ (2*W),pow_succ 2 W]
        ring

end BitRace.ShortOrder.Triples
