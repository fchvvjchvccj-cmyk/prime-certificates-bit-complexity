import BitRace.Replay.RootWidth
import BitRace.Replay.FocusMass
import BitRace.Replay.SquareRate

/-! 任意改写 r 个低位后的真实蒙哥马利解释。固定方幂投影和前筛共同计入失败。
    字长已改变，不能直接套用固定宽度扫描器的轨迹。 -/

namespace BitRace.ShortOrder.SquarePart.Tiny
open Dispatch Replay Prefix.Reuse Triples EF.Criterion EF.Criterion.MulDigit
open Marked.MontGuard EF.Criterion.Mont EF.Criterion.Sweep Finset
variable {K p n q k v r w : ℕ} {z : Bits}

def width (b r : ℕ) := short b r (rootLimit b)

theorem parameters (hb : 131072 ≤ n) (hr : r ≤ n.size) :
    r ≤ width n r ∧ width n r ≤ 24*n.size^2+56*n.size+80 ∧
    PowerRoom n (depth n r (rootLimit n)) (width n r) r (rootLimit n) := by
  have ld : rootLimit n ≤ 3*n/4+6 := by unfold rootLimit;omega
  refine ⟨?_,logarithmic hb hr ld,short_room hb hr ld⟩
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem raw (lo : 2*(w+4) ≤ n.size) (len : z.length = w) :
    0 < Marked.base z ∧ Marked.base z < n := by
  obtain ⟨hl,hh⟩ := Marked.interval z
  rw [len] at hh
  exact ⟨lt_of_lt_of_le (by positivity) hl,hh.trans_le (Nat.lt_size.mp (by omega))⟩

theorem clean (hp : p.Prime) (hb : 131072 ≤ p.size) (lo : 2*(w+4) ≤ p.size)
    (len : z.length = w) (K : ℕ) :
    0 < current K p z ∧ current K p z < p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨pos,lt⟩ := raw lo len
  have nz : (Marked.base z : ZMod p) ≠ 0 :=
    fun eq => (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  refine ⟨?_,ZMod.val_lt _⟩
  by_contra! h
  have eq := congrArg (Nat.cast : ℕ → ZMod p) (Nat.eq_zero_of_le_zero h)
  rw [current,decode,ZMod.natCast_zmod_val,Nat.cast_zero] at eq
  exact mul_ne_zero nz (scale_ne hp (by omega) K) eq

def test (K n q k v : ℕ) (z : Bits) :=
  !Frame.reject K n (Marked.base z) && probe n (current K n z) (q^k) v

theorem sound (h : Fits n q k v) (hit : test K n q k v z = true) : n.Prime :=
  SquarePart.sound h.prime h.pos h.eq h.small (Bool.and_eq_true _ _ |>.mp hit).2

theorem lost (hp : p.Prime) (hb : 131072 ≤ p.size) (h : Fits p q k v)
    (lo : 2*(w+4) ≤ p.size) (len : z.length = w) (miss : test K p q k v z ≠ true) :
    ((Marked.base z:ZMod p)*scale K p)^12 = 1 ∨
    ((Marked.base z:ZMod p)*scale K p)^(v*q^k) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : (current K p z : ZMod p) = (Marked.base z:ZMod p)*scale K p := by
    rw [current,decode,ZMod.natCast_zmod_val,scale]
  rw [← cast]
  obtain ⟨pos,lt⟩ := raw lo len
  obtain ⟨a,b⟩ := clean hp hb lo len K
  by_cases front : Frame.reject K p (Marked.base z) = true
  · exact Or.inl (orderOf_dvd_iff_pow_eq_one.mp ((exit_iff hp pos lt).mp front))
  right
  by_contra ne
  exact miss (Bool.and_eq_true _ _ |>.mpr
    ⟨by simp [Bool.eq_false_iff.mpr front], (iff_prime h.prime h.pos h.eq h.small a b).mpr ⟨hp,ne⟩⟩)

theorem count {D : Finset Bits} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (h : Fits p q k v) (hr : r ≤ p.size.size)
    (len : ∀ z ∈ D, z.length = width p.size r)
    (bad : ∀ z ∈ D, test K p q k v z ≠ true) :
    2*p.size*2^r*D.card < 2^width p.size r := by
  have room := (parameters hb hr).2.2
  have size := SquarePart.width h.eq h.small
  have pos : 0<v*q^k := by
    have he := h.eq
    have hv : 0<v := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at he;have := hp.two_le;omega
    exact Nat.mul_pos hv (pow_pos h.prime.pos _)
  have cap := room.save
  have raised : (v*q^k).size+4 ≤ rootLimit p.size := Nat.add_le_add_right size _
  exact either_kernel hp pos (scale_ne hp (by omega) K)
    (h := depth p.size r (rootLimit p.size)) ⟨room.short,room.fit,(Nat.add_le_add_left raised _).trans cap⟩ len
    (fun z hz => lost hp hb h room.short (len _ hz) (bad z hz))

theorem focused {D : Finset Bits} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (h : Fits p q k v) (hr : r ≤ p.size.size) (f : Focus.Pattern K r)
    (len : ∀ z ∈ D, z.length = width p.size r)
    (bad : ∀ z ∈ D, test K p q k v (Focus.replace f p z) ≠ true) :
    2*p.size*D.card < 2^width p.size r := by
  have wide := (parameters hb hr).1
  apply Focus.pull (f := f) (n := p) wide len
  apply count (K := K) hp hb h hr
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [Focus.replace,List.length_append,(f _).property,List.length_drop,len _ hx]
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact bad x hx

end BitRace.ShortOrder.SquarePart.Tiny
