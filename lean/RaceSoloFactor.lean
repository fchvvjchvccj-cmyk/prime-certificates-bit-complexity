import RaceCoverAuto

/-! 一个非平凡单位根就能在某个素因子上产生阶证据。几何级数只用于证明。 -/
namespace BitRace.PlusTrace.Solo
open Finset
variable {n q j s r D : ℕ}

/-- 即使 n 有重因子，也不可能在每个素因子上都退化为一。 -/
theorem witness [NeZero n] {Q : ℕ} (hQ : Q.Coprime n) (x : ZMod n)
    (hx : x≠1) (ht : x^Q=1) :
    ∃ d : ℕ, d.Prime ∧ ∃ hd : d ∣ n, ZMod.castHom hd (ZMod d) x ≠ 1 := by
  let y := ∑ i ∈ range Q, x^i
  have hy : ¬y.val.Coprime n := by
    intro h
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr h
    rw [ZMod.natCast_zmod_val] at hu
    apply hx
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    rw [mul_zero,show y = _ from rfl]
    exact (geom_sum_mul x Q).trans (by rw [ht,sub_self])
  obtain ⟨d,hp,hd,h₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp hy
  refine ⟨d,hp,h₁,?_⟩
  let g := ZMod.castHom h₁ (ZMod d)
  intro he
  change g x=1 at he
  have hz : g y=0 := by
    rw [← ZMod.natCast_zmod_val y,map_natCast,ZMod.natCast_eq_zero_iff]
    exact hd
  have hc : (Q:ZMod d)=0 := by
    simpa [y,map_sum,map_pow,he] using hz
  exact hp.not_dvd_one (hQ.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff Q d).mp hc) h₁)

theorem force (hq : q.Prime) (hd : D ∣ r*q^j*q^s) (hn : ¬D ∣ r*q^j) :
    q^(j+1) ∣ D := by
  rw [mul_assoc,← pow_add] at hd
  obtain ⟨u,v,hu,hv,h⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
  subst D
  have hi : j < i := by
    by_contra! hle
    exact hn (Nat.mul_dvd_mul hu (pow_dvd_pow _ hle))
  exact (pow_dvd_pow q hi).trans (dvd_mul_left _ _)

structure Job where
  q : ℕ
  j : ℕ
  s : ℕ
  r : ℕ
deriving Repr, DecidableEq

def Job.H (c : Job) := c.q^(c.j+1)
def Job.Q (c : Job) := c.q^c.s
def Job.E (c : Job) := c.r*c.q^c.j

structure Valid (n : ℕ) (c : Job) : Prop where
  large : 1<n
  prime : c.q.Prime
  pos : 0<c.s
  split : n-1=c.E*c.Q
  room : n<c.H^3

namespace Valid
variable {c : Job} (h : Valid n c)
include h

theorem period : 0<c.E := Nat.pos_of_mul_pos_right (by rw [← h.split];exact Nat.sub_pos_of_lt h.large)
theorem height : 1<c.H := by
  have := h.prime.one_lt
  exact Nat.one_lt_pow (by omega : c.j+1≠0) this

theorem divides : c.H ∣ n-1 := by
  rw [h.split,Job.H,Job.E,Job.Q,mul_assoc,← pow_add]
  exact (pow_dvd_pow _ (Nat.add_le_add_left h.pos _)).trans (dvd_mul_left _ _)

theorem oneFactor [NeZero n] (a : ZMod n) (ha : a^c.E≠1) (hw : (a^c.E)^c.Q=1) :
    ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ c.H ∣ d-1 := by
  have hn := h.large
  have hh : c.Q.Coprime n :=
    ((Nat.coprime_self_sub_left hn.le).mpr (Nat.coprime_one_left n)).of_dvd_left
      (by rw [h.split];exact dvd_mul_left _ _)
  obtain ⟨d,hp,hd,hx⟩ := witness hh _ ha hw
  let : Fact d.Prime := ⟨hp⟩
  let g := ZMod.castHom hd (ZMod d)
  change g (a^c.E) ≠ 1 at hx
  rw [map_pow] at hx
  have ht : (g a)^(n-1)=1 := by
    rw [← map_pow,h.split,pow_mul,hw,map_one]
  have hz : g a ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : n-1≠0)] at ht
    exact zero_ne_one ht
  have hf : c.H ∣ orderOf (g a) :=
    force h.prime (s:=c.s) (r:=c.r)
      (by rw [← show n-1=c.r*c.q^c.j*c.q^c.s from h.split];exact orderOf_dvd_iff_pow_eq_one.mpr ht)
      (fun hv => hx (orderOf_dvd_iff_pow_eq_one.mp hv))
  exact ⟨d,hp,hd,hf.trans (ZMod.orderOf_dvd_card_sub_one hz)⟩

end Valid
end BitRace.PlusTrace.Solo
