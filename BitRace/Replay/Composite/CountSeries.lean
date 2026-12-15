import BitRace.Replay.Composite.CountInput

/-! 每趟读出两个计数的下一位。更高位不同就替换比较结果，否则沿用旧结果。 -/
namespace BitRace.Replay.Composite.CountGap

open Radix Radix.Pre Columns
noncomputable section

def wins (w : Bool) (a b : ℕ) := b < a ∨ (a = b ∧ w = true)
def larger (w x y : Bool) := if x = y then w else x

theorem compare_step (a b : ℕ) (w : Bool) :
    wins (larger w (tag a).1 (tag b).1) (a/2) (b/2) ↔ wins w a b := by
  cases w <;> by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;>
    simp [wins,larger,tag,ha,hb] <;> omega

def beginThin (ok w : Bool) : Phase := .thin ok w (tag 0) (tag 0)

def again : Phase → Option Phase
  | .probe a b => if yes a b then some (.seed true (tag 0)) else none
  | .seed _ s => some (beginThin s.2 false)
  | .thin ok w a b =>
    if a.2 || b.2 then some (beginThin ok (larger w a.1 b.1)) else none

def reject : Phase → Bool
  | .thin ok w a b => ok && larger w a.1 b.1
  | _ => false

theorem half (a : ℕ) : (a/2).size = a.size-1 := by
  rw [← Nat.div2_val,← Nat.size_eq_bits_len,Nat.div2_bits_eq_tail,List.length_tail,Nat.size_eq_bits_len]

theorem last_round {s y : Phase} {rs ys : Frame}
    (h : walk run s rs = (y,ys)) (hx : again y = none) :
    Series run again s rs 1 y ys := by
  have z := Series.last (f := run) (again := again) (q := s) (rs := rs) (by rw [h]; exact hx)
  rw [h] at z
  exact z

theorem next_round {s y x v : Phase} {rs ys zs : Frame} {i : ℕ}
    (h : walk run s rs = (y,ys)) (hx : again y = some x)
    (ht : Series run again x ys i v zs) :
    Series run again s rs (i+1) v zs :=
  .next (by rw [h]; exact hx) (by rw [h]; exact ht)

theorem reduce (ok w : Bool) (a b : ℕ) (rs : Frame)
    (ha : marked .s rs = a) (hb : marked .p rs = b) (hp : 0 < max a b) :
    ∃ v, Series run again (beginThin ok w) rs (max a b).size v (erase rs) ∧
      again v = none ∧ (reject v = true ↔ ok = true ∧ wins w a b) := by
  generalize hm : max a b = m at *
  induction m using Nat.strong_induction_on generalizing a b w rs with
  | ind m ih =>
    obtain ⟨ys,h,he,hs,ht⟩ := thin_scan rs ok w 0 0
    simp only [ha,hb,zero_add,Nat.zero_div] at h hs ht
    let y := Phase.thin ok w (tag a) (tag b)
    let d := larger w (tag a).1 (tag b).1
    have hw : walk run (beginThin ok w) rs = (y,ys) := h
    have hhalf : max (a/2) (b/2) = m/2 := by omega
    have hc : wins d (a/2) (b/2) ↔ wins w a b := compare_step _ _ _
    by_cases small : m < 2
    · have a0 : a/2 = 0 := by omega
      have b0 : b/2 = 0 := by omega
      have ht' : again y = none := by
        simp [y,again,tag,show ¬ 2 ≤ a by omega,show ¬ 2 ≤ b by omega]
      have hx : ys = erase rs := (emptied ys (hs.symm.trans a0) (ht.symm.trans b0)).symm.trans he
      refine ⟨y,?_,ht',?_⟩
      · rw [show m = 1 by omega,Nat.size_one,← hx]
        exact last_round hw ht'
      · rw [← hc,a0,b0]
        simp [wins,reject,y,d]
    · have step : again y = some (beginThin ok d) := by
        have hv : (tag a).2 || (tag b).2 := by simp [tag]; omega
        simp [y,again,hv,d]
      obtain ⟨v,hv,hx,hz⟩ := ih (m/2) (by omega) d _ _ ys hs.symm ht.symm hhalf (by omega)
      refine ⟨v,?_,hx,hz.trans (and_congr_right fun _ => hc)⟩
      have hsize : m.size = (m/2).size+1 := by
        rw [half,Nat.sub_add_cancel (Nat.size_pos.mpr hp)]
      rw [hsize]
      rw [he] at hv
      exact next_round hw step hv

open Classical in
def passes (n k u : ℕ) := if top n u then (max (ones n) k).size+2 else 1

theorem scans {n k u N : ℕ} (hn : n < 2^N) (hu : u < 2^N) (hk : k < N) (hp : 0 < k) :
    let rs := GapCheck.data N n (2^k) u
    ∃ v, Series run again initial rs (passes n k u) v rs ∧
      again v = none ∧ (reject v = true ↔ hit n k u) := by
  classical
  let rs := GapCheck.data N n (2^k) u
  obtain ⟨x,y,he,hh⟩ := probe_scan (.seek true) (.seek false) hn hu (2^k)
  rw [init_check] at hh
  by_cases ho : top n u
  · obtain ⟨b,ys,hs,ha,h₁,h₂⟩ := seed_scan rs true 0
    have hf : lead true rs = k := lead_ok hk n u
    have ⟨hc,hd⟩ : erase rs = rs ∧ dots rs = ones n := input_ok hn _ _
    rw [hf,zero_add] at hs
    obtain ⟨v,hv,hx,hz⟩ := reduce (tag k).2 false _ _ ys (h₁.trans hd) (h₂.trans hf) (by omega)
    rw [ha,hc] at hv
    refine ⟨v,?_,hx,?_⟩
    · rw [passes,ite_eq_left ho]
      exact next_round he (by simp [again,hh.mpr ho]) (next_round hs rfl hv)
    · simp [hz,tag,wins,hit,ho]
  · refine ⟨.probe x y,?_,by simp [again,hh,ho],by simp [reject,hit,ho]⟩
    rw [passes,ite_eq_right ho]
    exact last_round he (by simp [again,hh,ho])

end
end BitRace.Replay.Composite.CountGap
