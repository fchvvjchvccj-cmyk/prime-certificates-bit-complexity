import tools.e0a.JoinSame
import tools.e3.StrideFrozen
import BitRace.Replay.PeriodAll

/-! 强伪素数与试除族分开。前者不光有一个短字，所有改写后的短字都能通过原低阶前筛。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

open Early
variable {P : Pattern K 3} {hk : 6 ≤ K}

theorem no_bank (st : Stress M W n p m) :
    Early.auto n=false ∧ ¬ Stride.detects n := by
  have bad {u : ℕ} (hu : 0<u) := avoid (h:=u) (combine st) st.trap.big hu
  refine ⟨Bool.eq_false_iff.mpr ?_,?_⟩
  · intro hit
    obtain ⟨h,lo,_,t,eq⟩ := (Early.auto_iff st.trap.odd st.trap.big).mp hit
    exact bad (by omega : 0<h) _ eq
  · rintro ⟨h,r,lo,_,form⟩
    apply bad (by omega : 0<h) (h*r)
    rw [form]
    exact Early.one (by omega) r

theorem one_unit (a : Liar h r n) (wide : 1024≤2*r) (P : Pattern K 3) :
    ∃ z : Bits, z.length=Sample.width 3 n.size ∧ replace P n z=z ∧
      (Marked.base z).Coprime n ∧ (current K n z).Coprime n := by
  let w := Sample.width 3 n.size
  have long : 5≤w := by
    have := (Sample.logarithm a.big).1
    unfold w Sample.width Sample.amount
    nlinarith
  obtain ⟨c,y,pc,sm,cp,can⟩ := Interval.candidates (by omega : 2≤w-3)
    (slot_lt P n) (a.cop (by decide) (by omega))
  obtain ⟨i,lt,eq⟩ := can c (Or.inl rfl)
  obtain ⟨z,len,keep,base⟩ := realize P n lt
  have val : Marked.base z = c*y := base.trans eq
  have unit : (Marked.base z).Coprime n := val.symm ▸ (a.cop pc (by omega)).mul_left cp
  refine ⟨z,by change z.length=w; omega,keep,unit,?_⟩
  rw [current,decode_eq _ _ _ a.odd]
  exact (Nat.mod_modEq _ _).gcd_eq.trans (unit.mul_left (invert a.odd K))

def Escape (h r n W : ℕ) :=
  Liar h r n ∧ W.Coprime n ∧ 1024 ≤ 2*r ∧ 20*h≤n.size ∧
  Early.auto n=false ∧ Stride.detects n ∧ root n 3 ≤ rest n 3

set_option exponentiation.threshold 512 in
theorem strong_family (hw : 0<W) (b : ℕ) :
    ∃ n r, b<n.size ∧ Escape 367 r n W := by
  obtain ⟨r,n,gt,sz,a⟩ := Early.family (by decide : 2 ≤ 367) (by decide)
    (b+W+1024+367^2)
  obtain ⟨t,eq⟩ := a.hit
  refine ⟨n,r,by omega,a,a.cop hw (by omega),by omega,by omega,?_,?_,
    (Period.no_three a.big (by decide) eq).2⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨k,hk,lk,hit⟩ := (Early.auto_iff a.odd a.big).mp yes
    exact separate hk (by omega : k<367) (Nat.lt_size.mp (by omega)) a.hit hit
  · obtain ⟨j,f⟩ := Early.exponent a.hit (by decide)
    refine ⟨367,j,by decide,?_,f⟩
    by_contra! le
    have eq' := Early.one (by decide : 0<367) j
    rw [←f] at eq'
    have low : n < 2^(367*j) := by
      have := Nat.le_mul_of_pos_left n (by decide : 0<(2:ℕ)^367-1)
      omega
    have := Nat.size_le.mpr low
    omega

theorem passes_all (a : Escape h r n W) (ph : 0<h) (hk' : 16384 ≤ K)
    (big : 20*K ≤ n.size) (hm : M ≤ n.size)
    (len : z.length=Sample.width 3 n.size) :
    Focus.live (set hk P) M (Sample.width 3) n z := by
  obtain ⟨t,eq⟩ := a.1.hit
  exact Period.live hk' big hm ph a.2.2.2.1 a.1.odd eq len

end BitRace.Focus.Link
