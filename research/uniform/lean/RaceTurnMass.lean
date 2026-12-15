import RaceTurnProfile

/-! 允许逐字逐轮选择栈与缩放。一次性去掉所有曾有短差值的字。 -/
namespace BitRace.PlusTrace.Turn
open Step Finset Replay

def reserve (b : ℕ) := 6*b.size+10

variable {p : ℕ}

structure Choice (p : ℕ) where
  weights : ℕ → Finset (ZMod p)
  size : ∀ i, (weights i).card ≤ p.size+1
  unit : ∀ i, ∀ u ∈ weights i, u≠0

def factors (c : Choice p) (i : ℕ) :=
  ((c.weights i) ×ˢ range (p.size+1)).image (fun w => (2:ZMod p)^w.2*w.1)

theorem many (c : Choice p) (i : ℕ) : (factors c i).card ≤ (p.size+1)^2 := by
  apply card_image_le.trans
  rw [card_product,card_range,sq]
  exact Nat.mul_le_mul_right _ (c.size i)

variable {t : Tree} (a : Profile p) (c : Choice p)

def close (t : Tree) (i j : ℕ) (uv : ZMod p × ZMod p) :=
  t.good.filter fun z => uv.2*base p z^a.exp j - uv.1*base p z^a.exp i
    ∈ small p (a.score i j-reserve p.size)

def danger (t : Tree) (ij : ℕ × ℕ) : Finset Bits :=
  if ij.1 < ij.2 ∧ ij.2≤ a.stop ∧ reserve p.size ≤ a.score ij.1 ij.2 then
    (factors c ij.1 ×ˢ factors c ij.2).biUnion (close a t ij.1 ij.2)
  else ∅

def exceptions (t : Tree) :=
  (range (p.size+1) ×ˢ range (p.size+1)).biUnion (danger a c t)

theorem union {α β : Type} [DecidableEq β] {s : Finset α} {f : α → Finset β} {k : ℕ}
    (h : ∀ i ∈ s, (f i).card ≤ k) : (s.biUnion f).card ≤ s.card*k := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

variable [Fact p.Prime] (hb : 4096≤p.size) (hw : Fold.pick p=p.size-1)
  (spec : Fold.Uniform p t)
include hb hw spec

theorem hitCard (ij : ℕ × ℕ) :
    (danger a c t ij).card ≤ (p.size+1)^4 * (8*2^(p.size-reserve p.size)) := by
  unfold danger
  split
  next h =>
    obtain ⟨hi,hj,hc⟩ := h
    have hd : (factors c ij.1 ×ˢ factors c ij.2).card ≤ (p.size+1)^4 := by
      rw [card_product,show 4=2+2 by decide,pow_add]
      exact Nat.mul_le_mul (many _ _) (many _ _)
    apply le_trans _ (Nat.mul_le_mul_right _ hd)
    apply union
    intro uv hh
    have nz (i) (u) (hu : u ∈ factors c i) : u≠0 := by
      obtain ⟨⟨v,k⟩,hm,rfl⟩ := mem_image.mp hu
      have h2 : 2<p := by
        have hh := Nat.lt_size.mp (show 2<p.size by omega)
        omega
      have hn : (2:ZMod p)≠0 := by
        simpa using (show ((2:ℕ):ZMod p)≠0 from
          fun h => Nat.not_dvd_of_pos_of_lt (by decide) h2 ((ZMod.natCast_eq_zero_iff _ _).mp h))
      exact mul_ne_zero (pow_ne_zero k hn) (c.unit i v (mem_product.mp hm).1)
    have hm : close a t ij.1 ij.2 uv ⊆ t.leaves := (filter_subset _ _).trans (filter_subset _ _)
    have hn (z) (hz : z ∈ close a t ij.1 ij.2 uv) : base p z≠0 := by
      have hv := Duo.bound z
      rw [(spec.len _).mp (hm hz),hw] at hv
      exact fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
        (lt_of_le_of_lt hv (Solo.lower (by omega))) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply (a.bound _ _ hi hj _ _ (nz _ _ (mem_product.mp hh).1) (nz _ _ (mem_product.mp hh).2)
      _ _ ((distinct spec hw (by omega)).mono hm) hn (fun _ hz => (mem_filter.mp hz).2)).trans
    apply (Nat.mul_le_mul_right _ (small_card _ _)).trans
    rw [mul_mul_mul_comm,←pow_add,show a.score ij.1 ij.2-reserve p.size+(p.size-a.score ij.1 ij.2)=
      p.size-reserve p.size by have := a.cap _ _ hi hj;omega]
    exact le_rfl
  · simp

theorem density : 64*(exceptions a c t).card ≤ t.leaves.card := by
  have hm := Solo.log_control (by omega : 192≤p.size)
  have h := union (s:=range (p.size+1) ×ˢ range (p.size+1))
    (f:=danger a c t) (fun ij _ => hitCard a c hb hw spec ij)
  rw [spec.card,hw]
  apply (Nat.mul_le_mul_left _ h).trans
  rw [card_product,card_range,←sq,←mul_assoc _ _ (8*_),
    ←pow_add]
  have hi : p.size+1≤2^p.size.size := Nat.lt_size_self _
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi 6))).trans
  rw [show 64=(2:ℕ)^6 by decide,show 8=(2:ℕ)^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve;omega

theorem most : 31*t.good.card ≤ 32*(t.good \ exceptions a c t).card := by
  have hr := density a c hb hw spec
  have h := spec.losses (by omega)
  have hm : 1≤Solo.scale p-1 := by unfold Solo.scale;omega
  have hh := (Nat.le_mul_of_pos_left _ hm).trans h
  have he := card_sdiff_add_card_eq_card (show t.good ⊆ t.leaves from filter_subset _ _)
  have hi := le_card_sdiff (t:=t.good) (s:=exceptions a c t)
  omega

end BitRace.PlusTrace.Turn
