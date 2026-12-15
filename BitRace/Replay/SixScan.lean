import BitRace.Replay.SixRoot
import BitRace.Replay.SignedShift

/-! 后继扫描的累计寄存器只需保持其生成的理想。
    单位差值可直接忘掉，等价性覆盖合数和非法请求表。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion EF.Criterion.LargeOrder Shift

variable {n a e f c d v : ℕ} {auth : ℕ → Bool} {l : List ℕ} {seen : Bool}

theorem red_zero (lt : c < n) : (c : ZMod n) = 0 ↔ c = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => by have := Nat.mod_eq_zero_of_dvd h; rwa [Nat.mod_eq_of_lt lt] at this,
    fun h => h ▸ dvd_zero _⟩

theorem acc_cast (hn : 0 < n) (c v : ℕ) :
    (accumulate n c v : ZMod n) = c * ((v : ZMod n)-1) := by
  rw [accumulate,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ v+n),
    Nat.cast_add,ZMod.natCast_self,add_zero,Nat.cast_one]

theorem same_scan (lc : c < n) (ld : d < n) (same : Same (c : ZMod n) d) :
    scan auth n a l e f c seen = scan auth n a l e f d seen := by
  have hz : c=0 ↔ d=0 := (red_zero lc).symm.trans (same.zero.trans (red_zero ld))
  induction l generalizing e f c d seen with
  | nil => simp only [scan,hz]
  | cons q l ih =>
    have next (v : ℕ) :
        Same (accumulate n c v : ZMod n) (accumulate n d v) := by
      rw [acc_cast (by omega),acc_cast (by omega)]
      exact same.mul ⟨dvd_refl _,dvd_refl _⟩
    have step (e f : ℕ) (s : Bool) :
        scan auth n a l e f c s = scan auth n a l e f d s := ih lc ld same hz
    have keep (e f v : ℕ) :
        scan auth n a l e f (accumulate n c v) true =
        scan auth n a l e f (accumulate n d v) true := by
      have h₁ : accumulate n c v < n := Nat.mod_lt _ (by omega)
      have h₂ : accumulate n d v < n := Nat.mod_lt _ (by omega)
      exact ih h₁ h₂ (next v) ((red_zero h₁).symm.trans ((next v).zero.trans (red_zero h₂)))
    conv => lhs; rw [scan]
    conv => rhs; rw [scan]
    simp only [hz,step,keep]

theorem reset (hn : 1 < n) (lc : c < n) (u : IsUnit (c : ZMod n)) :
    scan auth n a l e f c seen = scan auth n a l e f 1 seen := by
  apply same_scan lc hn
  rw [Nat.cast_one]
  exact ⟨u.dvd,one_dvd _⟩

theorem acc_unit (hn : 1 < n) (lc : IsUnit (c : ZMod n)) (hv : IsUnit ((v : ZMod n)-1)) :
    scan auth n a l e f (accumulate n c v) seen = scan auth n a l e f 1 seen := by
  apply reset (c := accumulate n c v) hn (Nat.mod_lt _ (by omega))
  rw [acc_cast (by omega)]
  exact lc.mul hv

end BitRace.ShortOrder.Prefix.Reuse.Sixth
