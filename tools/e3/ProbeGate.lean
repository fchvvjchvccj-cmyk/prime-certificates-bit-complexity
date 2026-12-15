import tools.e3.SignedGate

namespace BitRace.Probe
open Signed
variable {n M Q j P A p h a T W q r : ℕ}

/-- 一个已知模数只检查小端。 -/
def Clear (A n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → 1<d → d^2≤n → Side A d → False

theorem other (hn : Side A n) (hq : Side A q) (eq : n=q*r) : Side A r := by
  obtain ⟨s,k,hs,hk⟩ := hn
  obtain ⟨t,v,ht,hv⟩ := hq
  rw [eq,Nat.cast_mul] at hk
  refine ⟨s*t,k-s*t*r*v,?_,?_⟩
  · linear_combination t^2*hs+ht
  linear_combination hk-s*t*r*hv+s*q*r*ht

theorem small (big : 1<n) (hn : Side A n) (hq : Side A q) (dv : q ∣ n)
    (pr : q.Prime) (cl : Clear A n) : n.Prime := by
  obtain ⟨r,hr⟩ := dv
  have a := pr.one_lt
  by_cases b : r=1
  · rw [hr,b,mul_one]; exact pr
  have rb : 1<r := by
    by_cases h0 : r=0
    · rw [h0,mul_zero] at hr; omega
    omega
  rcases le_total q r with u|u
  · exact (cl q ⟨r,hr⟩ a (by rw [hr,sq]; exact Nat.mul_le_mul_left _ u) hq).elim
  exact (cl r ⟨q,by rw [hr,mul_comm]⟩ rb (by rw [hr,sq]; exact Nat.mul_le_mul_right _ u)
    (other hn hq hr)).elim

theorem auxiliary (big : 1<p) (odd : Odd p) (ht : 2^j ∣ 4*a)
    (hit : D (T:ZMod p) a=0) (cl : Clear (2^j) p) : p.Prime := by
  by_contra bad
  have pr := Nat.minFac_prime (show p≠1 by omega)
  have dv := Nat.minFac_dvd p
  exact cl _ dv pr.one_lt (Nat.minFac_sq_le_self (by omega) bad) (auxOrder odd pr dv ht hit)

/-- 第四十轮的同域阶提取在载体已经认证时给出完整的 Pp。 -/
theorem exactOrder (big : 1<n) (odd : Odd n) (op : Odd p) (pr : p.Prime)
    (co : p.Coprime n) (shape : 2^j ∣ p-1 ∨ 2^j ∣ p+1) (ht : 4*h=2^j*p)
    (hit : D (W:ZMod n) h=0) (miss : D (W:ZMod n) p ≠ W) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ Side (2^j*p) q := by
  obtain ⟨l,e,pl,dv,eb,em,dir⟩ := mainOrder big odd op co shape ht hit miss
  have eq := ((Nat.dvd_prime pr).mp em).resolve_left (by omega)
  subst e
  exact ⟨l,pl,dv,side pl.one_lt.le dir⟩

theorem projected (op : Odd p)
    (shape : 2^j ∣ p-1 ∨ 2^j ∣ p+1) (four : 4*a=2^j)
    (hit : D (W:ZMod n) (a*p)=0) :
    D (W:ZMod n) p ≠ W ↔ D (W:ZMod n) a ≠ 0 := by
  constructor
  · intro miss vanish
    obtain ⟨x,y,xy,s⟩ := roots n W
    have pos : 0<p := by have := Nat.odd_iff.mp op; omega
    have ne : D (x+y) p≠x+y := by
      rw [s]
      intro eq
      apply miss
      apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod n)) (b:=(W:ZMod n)))
      rw [traceMap,map_natCast,eq]
    have top := (halves xy (liftHit s vanish)).2
    rw [four] at top
    exact drop xy shape pos ne top
  intro nz eq
  apply nz
  rw [Nat.mul_comm a p] at hit
  rw [← compose] at hit
  rwa [eq] at hit

theorem sound (big : 1<n) (odd : Odd n) (pb : 1<p) (op : Odd p)
    (co : p.Coprime n) (hn : Side (2^j*p) n)
    (shape : 2^j ∣ p-1 ∨ 2^j ∣ p+1) (four : 4*a=2^j)
    (ht : 2^j ∣ 4*h) (aux : D (T:ZMod p) h=0) (cp : Clear (2^j) p)
    (hit : D (T:ZMod n) (Q*(a*p))=0) (nz : D (T:ZMod n) (Q*a)≠0)
    (cn : Clear (2^j*p) n) : n.Prime := by
  let : NeZero n := ⟨by omega⟩
  let w := (D (T:ZMod n) Q).val
  have hw : (w:ZMod n)=D (T:ZMod n) Q := ZMod.natCast_zmod_val _
  have a0 : D (w:ZMod n) (a*p)=0 := by rw [hw,compose,hit]
  have b0 : D (w:ZMod n) a≠0 := by rw [hw,compose]; exact nz
  have pr := auxiliary pb op ht aux cp
  obtain ⟨l,pl,dv,d⟩ := exactOrder big odd op pr co shape
    (show 4*(a*p)=2^j*p by rw [← mul_assoc,four]) a0 ((projected op shape four a0).mpr b0)
  exact small big hn d dv pl cn

/-- 直接从带号的整数形状推出互素性，不假定 p 在 M 中只出现一次。 -/
theorem input {s : ℤ} (sg : s*s=1) (main : (n:ℤ)=(P:ℤ)*(p*Q:ℕ)+s) :
    p.Coprime n ∧ Side (P*p) n := by
  push_cast at main
  constructor
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    have dp : ((p.gcd n:ℕ):ℤ) ∣ (p:ℤ) := by exact_mod_cast Nat.gcd_dvd_left p n
    have dn : ((p.gcd n:ℕ):ℤ) ∣ (n:ℤ) := by exact_mod_cast Nat.gcd_dvd_right p n
    have ds : ((p.gcd n:ℕ):ℤ) ∣ s := by
      rw [show s=(n:ℤ)-P*(p:ℤ)*Q by linear_combination -main]
      exact dvd_sub dn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dp _) _)
    have one : ((p.gcd n:ℕ):ℤ) ∣ 1 := sg ▸ dvd_mul_of_dvd_left ds s
    apply Nat.eq_one_of_dvd_one
    exact_mod_cast one
  refine ⟨s,s*Q,sg,?_⟩
  push_cast
  linear_combination s*main+sg

end BitRace.Probe
