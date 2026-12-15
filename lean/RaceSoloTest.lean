import RaceSoloFactor

/-! 只有一次阶检查。先用 H 的两行余类筛，模幂后只比较一与非一。 -/
namespace BitRace.PlusTrace.Solo
open Finset Polynomial
variable {n p a : ℕ} {c : Job}

def test (n : ℕ) (c : Job) (a : ℕ) :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    if 0<a ∧ a<n ∧ Cover.rows c.H n=false then
      let x := EuclidStrip.binary (a:ZMod n) c.E
      if x=1 then false else decide (EuclidStrip.binary x c.Q=1)
    else false
  else false

theorem spec (hn : 0<n) :
    test n c a=true ↔ 0<a ∧ a<n ∧ Cover.rows c.H n=false ∧
    (a:ZMod n)^c.E≠1 ∧ ((a:ZMod n)^c.E)^c.Q=1 := by
  let : NeZero n := ⟨hn.ne'⟩
  simp only [test,dite_eq_left hn,EuclidStrip.binary_eq]
  split
  next hx =>
    split <;> simp_all
  next hx => simp only [Bool.false_eq_true,Ne];tauto

theorem sound (h : Valid n c) (ht : test n c a=true) : n.Prime := by
  have hn := h.large
  let : NeZero n := ⟨by omega⟩
  obtain ⟨_,_,hr,hx,hw⟩ := (spec (by omega : 0<n)).mp ht
  obtain ⟨d,hp,hd,hf⟩ := h.oneFactor _ hx hw
  by_contra hc
  have hs : EuclidStrip.sieve c.H n=false := by
    rwa [Cover.shortSieve h.height hn h.divides]
  obtain ⟨m,hm⟩ := hd
  have hm₁ : 1 < m := by
    by_contra! he
    rcases (by omega : m=0 ∨ m=1) with rfl|rfl
    · simp at hm;omega
    · simp at hm;exact hc (hm.symm ▸ hp)
  exact EuclidStrip.exclude (by have := h.height;omega) h.room hs ⟨d,m,hp.one_lt,hm₁,hm,hf⟩

variable [Fact p.Prime]

theorem prime_iff (h : Valid p c) (ha : 0<a) (hl : a<p) :
    test p c a=true ↔ (a:ZMod p)^c.E ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  have hn : (a:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt ha hl
  have hw : ((a:ZMod p)^c.E)^c.Q=1 := by
    rw [← pow_mul,← h.split,ZMod.pow_card_sub_one_eq_one hn]
  simp [spec hp.pos,ha,hl,Cover.rows,EuclidStrip.clearRow hp,hw]

theorem exactRoots (h : Valid p c) :
    (nthRootsFinset c.E (1:ZMod p)).card=c.E := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have hr := IsPrimitiveRoot.orderOf (z:ZMod p)
  rw [orderOf_units,hz,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card] at hr
  exact (hr.pow (by have := h.large;omega) (h.split.trans (mul_comm _ _))).card_nthRootsFinset

def bad (p : ℕ) (c : Job) (X : ℕ) :=
  (Icc 1 X).filter fun a => test p c a=false

theorem bad_spec (h : Valid p c) {X : ℕ} (hx : X<p) :
    a ∈ bad p c X ↔ a ∈ Icc 1 X ∧ (a:ZMod p)^c.E=1 := by
  rw [bad,mem_filter]
  apply and_congr_right
  intro ha
  obtain ⟨ha,hl⟩ := mem_Icc.mp ha
  rw [← Bool.not_eq_true,prime_iff h ha (hl.trans_lt hx),not_not]

theorem exactBad (h : Valid p c) : (bad p c (p-1)).card=c.E := by
  have hp := h.large
  have he : (bad p c (p-1)).image (fun a : ℕ => (a:ZMod p))=nthRootsFinset c.E 1 := by
    ext x
    rw [mem_image,mem_nthRootsFinset h.period]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ((bad_spec h (by omega : p-1<p)).mp ha).2
    · intro hx
      have h₀ : x≠0 := by
        intro hz
        rw [hz,zero_pow h.period.ne'] at hx
        exact zero_ne_one hx
      refine ⟨x.val,(bad_spec h (by omega : p-1<p)).mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,
        ZMod.natCast_zmod_val x⟩
      · exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h₀)
      · have := ZMod.val_lt x;omega
      · rwa [ZMod.natCast_zmod_val]
  have hi : Set.InjOn (fun a : ℕ => (a:ZMod p)) (↑(bad p c (p-1))) := by
    intro a ha b hb heq
    have h₁ := (mem_Icc.mp (mem_filter.mp ha).1).2
    have h₂ := (mem_Icc.mp (mem_filter.mp hb).1).2
    have hu := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<p),
      Nat.mod_eq_of_lt (by omega : b<p)] using hu
  rw [← card_image_of_injOn hi,he,exactRoots h]

end BitRace.PlusTrace.Solo
