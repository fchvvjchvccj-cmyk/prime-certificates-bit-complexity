import BitRace.Replay.TripleCut
import BitRace.Replay.SignedCheck

/-! 固定一个素数，例外集合不依赖分解切口、因子表或移位参数。 -/
namespace BitRace.ShortOrder.Triples
open Prefix.Shift

variable {K p s u j t : ℕ} {c : ZMod p} {auth : ℕ → Bool} {l : List Move} {z : Bits}

/-- 除给定的余因子外，因子表覆盖选定的奇数部分。允许随字变化。 -/
def Cover (auth : ℕ → Bool) (p j u s : ℕ) (l : List Move) : Prop :=
  u*2^s = p-1 ∧ Source auth l ∧ ∃ t, t ≤ 2^j ∧ u = t*mass l

def value (p : ℕ) (c : ZMod p) (z : Bits) := ((Marked.base z : ZMod p)*c).val

theorem good (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (len : z.length = WordScan.width p.size)
    (hi : 2^top p.size j < orderOf ((Marked.base z : ZMod p)*c))
    (h : Cover auth p j u s l) :
    check auth p (value p c z) u s l = true := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨eq,src,_,bound,m⟩ := h
  obtain ⟨positive,lt⟩ := Frame.raw_base hb len
  have nonzero : (Marked.base z : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt positive lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have pos : 0 < value p c z := Nat.pos_of_ne_zero fun h =>
    mul_ne_zero nonzero hc ((ZMod.val_eq_zero _).mp h)
  refine complete hp (Dispatch.Job.no_even_prime hp hb) pos (ZMod.val_lt _) eq bound ?_ src m
  rw [value,ZMod.natCast_zmod_val]
  exact hi

/-- 任一合法选择失败就计入这个字。 -/
def Miss (p j : ℕ) (c : ZMod p) (z : Bits) : Prop :=
  ∃ auth u s l, Cover auth p j u s l ∧ check auth p (value p c z) u s l = false

theorem low_of_miss (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (len : z.length = WordScan.width p.size) (bad : Miss p j c z) :
    orderOf ((Marked.base z : ZMod p)*c) ≤ 2^top p.size j := by
  obtain ⟨_,_,_,_,sp,fail⟩ := bad
  exact le_of_not_gt fun hi => Bool.false_ne_true
    (fail.symm.trans (good hp hb hc len hi sp))

theorem uniform_signed (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Miss p (loose p.size) c z) :
    2*p.size*D.card < 2^WordScan.width p.size :=
  loose_rate hp hb hc len fun x hx => low_of_miss hp hb hc (len x hx) (bad x hx)

theorem quarter (hp : p.Prime) (hb : 131072 ≤ p.size) (hc : c ≠ 0)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Miss p (p.size/4) c z) :
    2*p.size*D.card < 2^WordScan.width p.size := by
  refine uniform_signed hp (by omega) hc len ?_
  rwa [loose,ite_eq_left hb]

end BitRace.ShortOrder.Triples
