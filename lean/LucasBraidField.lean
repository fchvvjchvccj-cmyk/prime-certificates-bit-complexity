import LucasBraidLocal

namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDeltaFast
variable {K : Type} [Field K] {p n k : ℕ}

theorem roots [IsAlgClosed K] (two : (2:K)≠0) (t : K) :
    ∃ x u, x*u=1 ∧ t=x+u := by
  obtain ⟨d,r⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0<2)
  exact ⟨(t+d)/2,(t-d)/2,by field_simp;linear_combination -r,by field_simp;ring⟩

def gate (k : ℕ) (x y : ZMod n) := six (front k x) (-(front k y))

theorem project (pr : p.Prime) (dv : p ∣ n) (nt : p≠2) (ns : p≠7)
    (X Y : ZMod n) (ok : gate k X Y=0) :
    rank 1 k ∣ p*p-1 ∧
    (ZMod.castHom dv (ZMod p) (guard (front k X)) ≠ 0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  have seven : (7:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=7),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => ns ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  obtain ⟨x,u,a,hx⟩ := roots two (g X)
  obtain ⟨y,v,b,hy⟩ := roots two (g Y)
  have s : (x+u)^p=x+u := by rw [←hx];simp [g,←map_pow,ZMod.pow_card]
  have t : (y+v)^p=y+v := by rw [←hy];simp [g,←map_pow,ZMod.pow_card]
  have h := congrArg g ok
  unfold gate six front at h
  simp only [map_add,map_sub,map_zero,map_mul,map_pow,map_ofNat,map_neg,mapTimes,hx,hy] at h
  obtain ⟨r,w⟩ := dual (k:=k) a b h
  have z : rank 1 k ∣ p*p-1 ∧ (guard (front k (x+u))≠0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
    rcases mul_eq_zero.mp r with f|f
    · exact one two seven a b s t f (w f)
    exact one two seven a (by rw [mul_comm];exact b : v*y=1) s
      (by rw [add_comm];exact t) f (fun h => w h f)
  refine ⟨z.1,fun neq => z.2 ?_⟩
  have q : g (guard (front k X))≠0 := fun a => neq ((algebraMap (ZMod p) E).injective
    (a.trans (map_zero _).symm))
  unfold guard front at q
  simp only [map_sub,map_pow,map_ofNat,LucasDelta.mapD,mapTimes,hx] at q
  exact q

end LucasBraid
