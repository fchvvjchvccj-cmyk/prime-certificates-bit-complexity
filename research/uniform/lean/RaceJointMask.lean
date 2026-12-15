import RaceJointSupport
import RaceJointVerify

/-! 两侧都允许任意已分解的阶。去重只用于降阶检查，阶本身保留全部重数。
    乘积在某个素因子上非零，即足以让两侧在该素因子上同时成立。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace

variable {n p F H x a : ℕ} {U L : List ℕ}

def minus (n F x u : ℕ) := (x:ZMod n)^(F/u)-1

def mask (n F x H a : ℕ) (U L : List ℕ) :=
  (U.dedup.map (minus n F x)).prod * (L.dedup.map (delta n H a)).prod

theorem split {K : Type} [Field K] (f : ZMod n →+* K) (g : ℕ → ZMod n)
    (ne : f (U.dedup.map g).prod ≠ 0) : ∀ u ∈ U, f (g u) ≠ 0 := by
  intro u hu h
  rw [map_list_prod] at ne
  apply ne
  have mem : (0:K) ∈ (U.dedup.map g).map f := by
    rw [←h]
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_dedup.mpr hu))
  exact List.prod_eq_zero mem

theorem both (two : 2≤n) (odd : n%2=1) (big : 1<F) (d : F ∣ n-1)
    (uf : U.prod=F) (up : ∀ u ∈ U, Nat.Prime u)
    (lh : L.prod=H) (lp : ∀ u ∈ L, Nat.Prime u)
    (top : (x:ZMod n)^F=1) (eq : (pair (a:ZMod n) H).1=2)
    (ok : squares (mask n F x H a U L) (depth n)≠0) : Aligned n F H := by
  obtain ⟨p,hp,dv,h⟩ := survives (by omega : 0<n) _ ok
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom dv (ZMod p)
  rw [mask,map_mul] at h
  have hm := split f (minus n F x) (U:=U) (left_ne_zero_of_mul h)
  have ht := split f (delta n H a) (U:=L) (right_ne_zero_of_mul h)
  have he : (f (x:ZMod n))^F=1 := by rw [←map_pow,top,map_one]
  have nz : f (x:ZMod n)≠0 := by
    intro hz
    rw [hz,zero_pow (by omega : F≠0)] at he
    exact zero_ne_one he
  have ord : orderOf (f (x:ZMod n))=F := by
    apply exactOrder he uf up
    intro u hu
    have b := hm u hu
    rw [minus,map_sub,map_one,map_pow,sub_ne_zero] at b
    exact b
  exact ⟨big,d,p,hp,dv,ord ▸ ZMod.orderOf_dvd_card_sub_one nz,localSign odd hp dv lh lp eq ht⟩

end BitRace.OrbitEnd.Joint
