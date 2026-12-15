import BitRace.Replay.DuoPacket
import BitRace.Replay.DuoTrace

/-! 迹差可能只是平方零。一个低阶 d 却会在原网格贡献两项：
    一项的下标差为 d，另一项的下标和为 d。两项相乘即为零。
    若 d 很小或恰在行首，则本来就有一项等于零。 -/

namespace BitRace.PlusTrace.Duo.Free
open Batch Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y a : R} {e i j d : ℕ}


theorem collision (h : x*y=1) (hs : x^d+y^d=2)
    {l m : ℕ} (sum : l+m=d) (i : ℕ) :
    ((x^(i+d)+y^(i+d))-(x^i+y^i))*((x^l+y^l)-(x^m+y^m))=0 := by
  have prod (j : ℕ) : x^j*y^j=1 := by rw [← mul_pow,h,one_pow]
  have eq : y^d=2-x^d := by linear_combination hs
  have sq : (x^d-1)^2=0 := by linear_combination x^d*hs-prod d
  have ax : x^l=x^d*y^m := by rw [← sum,pow_add,mul_assoc,prod,mul_one]
  have ay : y^l=y^d*x^m := by
    rw [← sum,pow_add,mul_assoc,mul_comm (y^m) (x^m),prod,mul_one]
  rw [pow_add,pow_add,ax,ay,eq]
  linear_combination (x^i-y^i)*(y^m-x^m)*sq

theorem trace_collision (h : right a d=2) {l m : ℕ} (sum : l+m=d) (i : ℕ) :
    (right a (i+d)-right a i)*(right a l-right a m)=0 := by
  obtain ⟨x,y,xy,he⟩ := split a
  let f := algebraMap R (QuadraticAlgebra R (-1) a)
  have map (j : ℕ) : f (right a j)=x^(2*j)+y^(2*j) := by
    rw [right,(pair_map f _ _).1,← show x+y=f a from he,pair_eq xy]
  have hs : x^(2*d)+y^(2*d)=2 := by rw [← map d,h,map_ofNat]
  apply (QuadraticAlgebra.algebraMap_injective (a := (-1:R)) (b := a))
  simp only [← show f=algebraMap R (QuadraticAlgebra R (-1) a) from rfl,
    map_mul,map_sub,map,mul_add]
  exact collision xy hs (show 2*l+2*m=2*d by omega) (2*i)

theorem column_zero (f : R →+* S) {a : R} (hj : j<side e)
    (h : right (f a) (giant e j)=2) : f (packet (right a) e)=0 := by
  have h0 : 0 < side e := by unfold side;positivity
  apply map_zero f (single (right a) h0 hj)
  rw [map_sub,right,(pair_map f _ _).1]
  rw [right] at h
  have z : right a 0 = 2 := by simp [right,pair]
  rw [h,z,map_ofNat,sub_self]

theorem kill (f : R →+* S) {a : R} (hd : 0<d) (le : d ≤ side e ^ 2)
    (h : right (f a) d=2) : f (packet (right a) e)=0 := by
  by_cases small : d ≤ side e
  · apply column_zero f (show d-1<side e by omega)
    rw [giant,Nat.sub_add_cancel hd,right,
      show 2*(side e*d)=2*d*side e by ring]
    exact lift_two h _
  obtain ⟨j,hj,i,hi,eq⟩ := index hd le
  by_cases zi : i=0
  · apply column_zero f hj
    rwa [eq,zi,zero_add]
  have hj0 : 0<j := by
    rw [giant,Nat.mul_succ] at eq
    by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,mul_zero] at eq
    omega
  have sum : giant e (j-1)+(side e-i)=d := by
    rw [giant,Nat.sub_add_cancel hj0]
    rw [giant,Nat.mul_succ] at eq
    omega
  apply map_zero f (double (right a) hi hj (show side e-i<side e by omega)
    (show j-1<side e by omega) (by omega))
  have map (k : ℕ) : f (right a k)=right (f a) k := (pair_map f a (2*k)).1
  rw [map_mul,map_sub,map_sub,map,map,map,map,eq]
  exact trace_collision h sum i

end BitRace.PlusTrace.Duo.Free
