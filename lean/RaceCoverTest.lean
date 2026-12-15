import RaceCoverWalk

/-! 只要求已知部分的各项为素数。余因子 R 无需分解，也不要求与已知部分互素。 -/
namespace BitRace.PlusTrace.Cover

structure Part (n r : ℕ) (l : List ℕ) : Prop where
  split : n-1=r*l.prod
  prime : ∀ q ∈ l, Nat.Prime q

variable {n r f a : ℕ} {l : List ℕ}

def rows (f n : ℕ) := EuclidStrip.row f n 1 1 true || EuclidStrip.row f n 0 f false

theorem shortSieve (hf : 1<f) (hn : 1<n) (hd : f ∣ n-1) :
    EuclidStrip.sieve f n=rows f n := by
  have hm : n%f=1 := by
    rw [← Nat.mod_eq_of_lt hf]
    exact ((Nat.modEq_iff_dvd' hn.le).mpr hd).symm
  have h : 0<f.size := Nat.size_pos.mpr (by omega)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ 2*f.size)
  rw [EuclidStrip.sieve,hm,hi,add_comm,EuclidStrip.run]
  cases i <;> simp [EuclidStrip.run,rows,Nat.mod_one]

def check (n r : ℕ) (l : List ℕ) (a : ℕ) : Bool :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let x := EuclidStrip.binary (a:ZMod n) r
    let w := walk x 1 l
    decide (1<n ∧ 0<a ∧ a<n ∧ EuclidStrip.binary x l.prod=1 ∧ n<w.1^3 ∧
      w.2.val.Coprime n ∧ rows w.1 n=false)
  else false

theorem spec (hn : 0<n) :
    let x := (a:ZMod n)^r
    let w := walk x 1 l
    check n r l a=true ↔ 1<n ∧ 0<a ∧ a<n ∧ x^l.prod=1 ∧ n<w.1^3 ∧
      IsUnit w.2 ∧ rows w.1 n=false := by
  let : NeZero n := ⟨hn.ne'⟩
  simp only [check,dite_eq_left hn,decide_eq_true_eq,EuclidStrip.binary_eq,
    ← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]

theorem sound (h : Part n r l) (ha : check n r l a=true) : n.Prime := by
  have hn : 0<n := by by_contra! hz;rw [Nat.eq_zero_of_le_zero hz] at ha;simp [check] at ha
  obtain ⟨h₁,_,_,ht,hw,hu,hrow⟩ := (spec hn).mp ha
  let x := (a:ZMod n)^r
  let f := (walk x 1 l).1
  have hf : 1<f := by
    change n<f^3 at hw
    by_contra! hh
    have := Nat.pow_le_pow_left hh 3
    omega
  have hd : f ∣ n-1 := by
    rw [h.split]
    have he := divisor x 1 l
    rw [one_mul] at he
    exact he.trans (dvd_mul_left _ _)
  have rule : Cross.LeftRule n f := by
    intro p hp hv
    let : Fact p.Prime := ⟨hp⟩
    let g := ZMod.castHom hv (ZMod p)
    have hx : (g x)^l.prod=1 := by rw [← map_pow,show x^l.prod=1 from ht,map_one]
    have hne : g x ≠ 0 := by
      have hl : l.prod ≠ 0 := by intro hz;have := h.split;rw [hz,mul_zero] at this;omega
      intro he
      rw [he,zero_pow hl] at hx
      exact zero_ne_one hx
    have he := exactOrder x g h.prime (by decide : 0<1) (one_dvd _)
      (by rw [one_mul];exact orderOf_dvd_iff_pow_eq_one.mpr hx) hu
    rw [show f=orderOf (g x) from he]
    exact ZMod.orderOf_dvd_card_sub_one hne
  apply (EuclidStrip.minus h₁ (by omega) rule hw).mp
  rwa [shortSieve hf h₁ hd]

theorem success (h : Part n r l) [Fact n.Prime] (x : ZMod n) (hx : x≠0)
    (hw : n < (orderOf (x^r))^3) : check n r l x.val=true := by
  have hp := (Fact.out : n.Prime)
  apply (spec hp.pos).mpr
  rw [ZMod.natCast_zmod_val]
  have ht : (x^r)^l.prod=1 := by rw [← pow_mul,← h.split,ZMod.pow_card_sub_one_eq_one hx]
  have hu := nonzero (x^r) 1 l
  have he := exactOrder (x^r) (RingHom.id _) h.prime (by decide : 0<1) (one_dvd _)
    (by rw [one_mul];exact orderOf_dvd_iff_pow_eq_one.mpr ht) hu
  change (walk (x^r) 1 l).1=orderOf (x^r) at he
  refine ⟨hp.one_lt,Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr hx),ZMod.val_lt x,ht,
    by rwa [he],hu,?_⟩
  simp [rows,EuclidStrip.clearRow hp]

end BitRace.PlusTrace.Cover
