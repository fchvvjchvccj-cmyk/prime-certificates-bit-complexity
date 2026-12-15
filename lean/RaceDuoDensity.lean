import RaceStripBill

/-! 第七轮联合模数入口的计数上界。只使用整除和立方门槛，
    不依赖选择底数的方式，不要求输入为素数。 -/
namespace BitRace.PlusTrace.Duo
open Finset

def Eligible (n : ℕ) := ∃ j e : ℕ, 3^j ∣ n-1 ∧ 2^e ∣ n+1 ∧ n < (2^e*3^j)^3

theorem eligible {n s u j : ℕ} (hn : n+1=2^(s+2)*u) (hd : 3^j ∣ n-1)
    (hs : EuclidStrip.useStrip n s u (3^j) = true) : Eligible n := by
  simp only [EuclidStrip.useStrip,decide_eq_true_eq] at hs
  exact ⟨j,s+2,hd,⟨u,hn⟩,hs.1⟩

theorem spacing {a b i j : ℕ} (ha : 1<a) (hab : a<b)
    (h₁ : 3^j ∣ a-1) (h₂ : 3^j ∣ b-1) (h₃ : 2^i ∣ a+1) (h₄ : 2^i ∣ b+1) :
    2^i*3^j ≤ b-a := by
  apply Nat.le_of_dvd (by omega)
  apply (((show Nat.Coprime 2 3 by decide).pow_left i).pow_right j).mul_dvd_of_dvd_of_dvd
  · simpa using Nat.dvd_sub h₄ h₃
  · rw [show b-a=b-1-(a-1) by omega];exact Nat.dvd_sub h₂ h₁

theorem density {b : ℕ} (hb : 2 ≤ b) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n.size=b ∧ Eligible n) :
    S.card ≤ b*2^(b-(b-1)/3) := by
  classical
  let t := (b-1)/3
  let D := 2^t
  have hn (n : ℕ) (h : n ∈ S) : 1<n := Nat.lt_size.mp (by rw [(hs n h).1];omega : 1<n.size)
  choose! j e h using (show ∀ n ∈ S, Eligible n from fun n h => (hs n h).2)
  have large (n : ℕ) (hm : n ∈ S) : D < 2^(e n)*3^(j n) := by
    apply lt_of_not_ge
    intro he
    have he' := Nat.pow_le_pow_left he 3
    unfold D at he'
    rw [← pow_mul] at he'
    exact (h n hm).2.2.not_ge (he'.trans (Nat.lt_size.mp (by rw [(hs n hm).1];unfold t;omega)))
  have sep (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hl : x<y) (he : j x=j y) : D<y-x := by
    obtain ⟨hx₁,hx₂,_⟩ := h x hx
    obtain ⟨hy₁,hy₂,_⟩ := h y hy
    rw [← he] at hy₁
    rcases le_total (e x) (e y) with ht|ht
    · exact (large x hx).trans_le (spacing (hn x hx) hl hx₁ hy₁ hx₂ ((pow_dvd_pow _ ht).trans hy₂))
    · rw [he] at hx₁ hy₁
      exact (large y hy).trans_le (spacing (hn x hx) hl hx₁ hy₁ ((pow_dvd_pow _ ht).trans hx₂) hy₂)
  have hd : 0<D := by unfold D;positivity
  have cap := card_le_card_of_injOn (s:=S) (t:=(range b) ×ˢ (range (2^(b-t))))
    (fun n => (j n,n/D)) (by
      intro n hm
      have he := (hs n hm).1
      have hx := hn n hm
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩
      · rw [← he,Nat.lt_size]
        exact (Nat.pow_le_pow_left (by decide : 2≤(3:ℕ)) _).trans
          ((Nat.le_of_dvd (by omega : 0<n-1) (h n hm).1).trans (by omega))
      · rw [Nat.div_lt_iff_lt_mul hd]
        unfold D
        rw [← pow_add,Nat.sub_add_cancel (by unfold t;omega : t ≤ b),← Nat.size_le]
        exact he.le) (by
      intro x hx y hy he
      obtain ⟨ha,hb'⟩ := Prod.mk.inj he
      have hx' := Nat.mod_add_div x D
      have hy' := Nat.mod_add_div y D
      rw [hb'] at hx'
      have := Nat.mod_lt x hd
      have := Nat.mod_lt y hd
      rcases lt_trichotomy x y with hl|hl|hl
      · have := sep x y hx hy hl ha;omega
      · exact hl
      · have := sep y x hy hx hl ha.symm;omega)
  simpa [t] using cap

end BitRace.PlusTrace.Duo
