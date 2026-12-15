import BitRace.PrefixOrder
import BitRace.Replay.Composite.WideGap

/-! 对比按需认证接口。这个模块只引用 R0088 和 E3 已有间距族。 -/
namespace BitRace.Replay.Composite.Request

open BitRace.EF.Criterion BitRace.ShortOrder BitRace.WordScan
open Spaced

variable {p n a q u e f c : ℕ} {auth : ℕ → Bool} {l : List ℕ}

theorem zeros (w : ℕ) : OrderSample.base (List.replicate w false) = 2^w := by
  unfold OrderSample.base
  induction w with
  | zero => rfl
  | succ w ih => rw [List.replicate_succ,StackSaving.prepend,ih,pow_succ']; rfl

theorem first (hn : 5 ≤ n.size) (ha : 0 < a) (hb : a < n) (hq : 2 ≤ q)
    (hd : q ∣ n-1) (auth : ℕ → Bool) (l : List ℕ) :
    ∃ rest, (Prefix.test auth n a (q::l)).powers = (n-1)/q :: rest := by
  have h₁ : ¬ Prefix.Long n 1 := by unfold Prefix.Long; rw [Nat.size_one]; omega
  have h₂ : Prefix.Long n (n-1) := by
    have ht : 1 < n := by
      by_contra! h
      have := Nat.size_le.mpr (show n < 2^1 by omega)
      omega
    unfold Prefix.Long
    have := Binary.pred_size ht
    omega
  rw [Prefix.test,ite_eq_left ⟨ha,hb⟩,Prefix.scan,ite_eq_right h₁,ite_eq_left h₂]
  simp only [hq,hd,one_dvd,true_and,↓reduceIte,Prefix.withPower]
  exact ⟨_,rfl⟩

theorem prime_cap (hp : 3 ≤ p) (hq : q.Prime) (hd : q ∣ rep 256 p-1) :
    q ≤ 2^(4*(p-1))+1 := by
  let r := 2^(4*(p-1))
  have hr : 256 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 8 ≤ 4*(p-1) by omega)
  have hx : 256^(p-1) = r^2 := by
    unfold r
    rw [show 256 = (2:ℕ)^8 by decide,← pow_mul,← pow_mul]
    congr 1
    ring
  have h : 255*rep 256 (p-1)+1 = r^2 := (geom (by decide : 1 < 256) (p-1)).trans hx
  have he : rep 256 p-1 = 256*rep 256 (p-1) := by
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep,Nat.add_sub_cancel]
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with hq'|hq'
  · exact (Nat.le_of_dvd (by decide) hq').trans (by omega)
  have hh : q ∣ (r+1)*(r-1) := by
    rw [Nat.mul_sub,mul_one,show (r+1)*r=r^2+r by ring,show r^2+r-(r+1) = 255*rep 256 (p-1) by omega]
    exact dvd_mul_of_dvd_right hq' _
  change q ≤ r+1
  rcases hq.dvd_mul.mp hh with h'|h' <;> have := Nat.le_of_dvd (by omega) h' <;> omega

theorem first_cost (hp : 3 ≤ p) (hq : q.Prime) (hd : q ∣ rep 256 p-1) :
    let n := rep 256 p
    n.size ≤ 2*Binary.calls ((n-1)/q)+3 := by
  let n := rep 256 p
  let r := 2^(4*(p-1))
  have hx : r^2 ≤ n := by
    have h : r^2 = 256^(p-1) := by
      unfold r
      rw [show 256 = (2:ℕ)^8 by decide,← pow_mul,← pow_mul]
      congr 1
      ring
    rw [h]
    exact (bounds (by decide : 1 < 256) (by omega : 1 ≤ p)).1
  have hr : 0 < r := by unfold r; positivity
  have hm : r-1 ≤ (n-1)/q := by
    apply (Nat.le_div_iff_mul_le hq.pos).mpr
    apply (Nat.mul_le_mul_left _ (prime_cap hp hq hd)).trans
    change (r-1)*(r+1) ≤ n-1
    rw [Nat.sub_mul,one_mul,show r*(r+1)=r^2+r by ring]
    omega
  have hs : 4*(p-1) ≤ ((n-1)/q).size := by
    have h := Nat.lt_size_self ((n-1)/q)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change r ≤ _
    omega
  have hb : n.size = 8*(p-1)+1 := size_eq (by decide : 1 ≤ 8) (by omega)
  have := (Binary.spec n 1 ((n-1)/q)).2.1
  change n.size ≤ 2*Binary.calls ((n-1)/q)+3
  omega

theorem full_first (hp : 3 ≤ p) (hn : 5 ≤ (rep 256 p).size)
    (h : Prefix.Covers (rep 256 p) auth l) (ha : 0 < a) (hb : a < rep 256 p) :
    let n := rep 256 p
    ∃ j rest, (Prefix.test auth n a l).powers = j::rest ∧ n.size ≤ 2*Binary.calls j+3 := by
  let n := rep 256 p
  change Prefix.Covers n auth l at h
  obtain ⟨u,⟨he,hq⟩,hu,_⟩ := h
  cases l with
  | nil =>
    simp only [List.prod_nil,mul_one] at he
    have hh : n.size/256 + 1 < n.size := by change 5 ≤ n.size at hn; omega
    have ht := Nat.lt_size.mp hh
    rw [pow_succ] at ht
    have hr : 2 ≤ 2^(n.size/256) ∨ 2^(n.size/256) = 1 := by
      have : 0 < 2^(n.size/256) := by positivity
      omega
    have hl : 4 ≤ n := Nat.lt_size.mp (show 2 < n.size by change 5 ≤ n.size at hn; omega)
    omega
  | cons q l =>
    have hs := hq q (by simp)
    have hd : q ∣ n-1 := by
      rw [he,Nat.add_sub_cancel,List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨r,hr⟩ := first hn ha hb hs.two_le hd auth l
    exact ⟨_,r,hr,first_cost hp hs hd⟩

end BitRace.Replay.Composite.Request
