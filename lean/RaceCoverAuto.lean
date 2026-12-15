import RaceCoverHint

/-! 用两个固定阶乘的最大公因数选候选，避免把外部提示视为免费输入。
    窗口可以替换。所有候选仍须通过乘积和素性检查。 -/
namespace BitRace.PlusTrace.Cover

def suggest (n : ℕ) : ℕ × List ℕ :=
  let r := Nat.gcd (n-1) (Nat.factorial 32)
  let m := (n-1)/r
  let q := Nat.gcd m (Nat.factorial 1024)
  if q=1 ∨ q=m then (r,[m]) else (r,[m/q,q])

def auto (n a : ℕ) : Bool :=
  if n.size<36 ∨ a=0 ∨ n≤a then run n a
  else
    let h := suggest n
    useHint n h.1 h.2 a

theorem auto_eq (n a : ℕ) : auto n a=useHint n (suggest n).1 (suggest n).2 a := by
  rw [auto]
  split
  next h => rw [useHint,ite_eq_left h]
  · rfl

theorem auto_safe {n a : ℕ} (h : auto n a=true) : n.Prime := by
  rw [auto_eq] at h
  exact hintSafe h

open Finset Replay

theorem auto_rate {n : ℕ} [Fact n.Prime] (hb : 36 ≤ n.size) :
    (8*n.size-1)*2^n.size ≤ 16*n.size*
      ((range (2^n.size)).filter fun a => auto n a=true).card := by
  simp only [auto_eq]
  exact hintRate hb _ _

theorem auto_complete {p : ℕ} (hp : p.Prime) :
    ∃ a<2^Duo.width p, auto p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p.size<36
  · exact ⟨0,by positivity,by simp [auto,h,run,EuclidStrip.correct,hp]⟩
  have hb : 36 ≤ p.size := by omega
  have ht := auto_rate hb
  have hv : 0<(8*p.size-1)*2^p.size := Nat.mul_pos (by omega) (by positivity)
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hv.trans_le ht))
  obtain ⟨hl,he⟩ := mem_filter.mp ha
  rw [show Duo.width p=p.size by unfold Duo.width;omega]
  exact ⟨a,mem_range.mp hl,he⟩

/-- 直接将自动选择或其他经过认证的候选源接到同一重放收费公式。 -/
theorem selection (n : ℕ) (_ : n.Prime) (hb : 36 ≤ n.size) :
    ∃ r l, Part n r l ∧ Enough n r l ∧ ∀ a, auto n a=check n r l a := by
  simp only [auto_eq]
  exact hintSpec hb _ _

theorem baseline (n : ℕ) (_ : n.Prime) (hb : 36 ≤ n.size) :
    ∃ r l, Part n r l ∧ Enough n r l ∧ ∀ a, choose n a=check n r l a :=
  ⟨_,_,(parts_spec hb).1,(parts_spec hb).2,choose_eq hb⟩

end BitRace.PlusTrace.Cover
