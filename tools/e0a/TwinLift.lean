import TwinRoute

/-! 先证整数恒等式再约化，避免在合数环拆分零因子。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover

theorem integral (t : ℤ) (i j m : ℕ) (mp : 0 < m) :
    D t (i+j+j)+D t i = D t (i+j)*D t j ∧
    D (D t i) j=D t (i*j) ∧
    (D t m ^2-2)^2+t^2-4 = D t (2*m-1)*D t (2*m+1) := by
  let K := AlgebraicClosure ℚ
  let f := Int.castRingHom K
  have inj : Function.Injective f := Int.cast_injective
  have h : (2:K) ≠ 0 := by norm_num
  refine ⟨inj ?_,inj ?_,inj ?_⟩
  · simp only [map_add,map_mul,(mapTrace f _ _).1]
    exact pair _ h i j
  · simp only [(mapTrace f _ _).1]
    obtain ⟨x,v,u,e⟩ := root (f t) h
    rw [← e,compose u]
  · simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,(mapTrace f _ _).1]
    exact guard _ h m mp

theorem congruences {n : ℕ} [NeZero n] (t : ZMod n) (i j m : ℕ) (mp : 0 < m) :
    D t (i+j+j)+D t i = D t (i+j)*D t j ∧
    D (D t i) j=D t (i*j) ∧
    (D t m ^2-2)^2+t^2-4 = D t (2*m-1)*D t (2*m+1) := by
  let f := Int.castRingHom (ZMod n)
  have h : f (t.val:ℤ)=t := by simp [f]
  obtain ⟨a,b,c⟩ := integral t.val i j m mp
  have l := congrArg f a
  have r := congrArg f b
  have p := congrArg f c
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,(mapTrace f _ _).1,h] at l r p
  exact ⟨l,r,p⟩

theorem consecutive {n : ℕ} [NeZero n] (t : ZMod n) (k : ℕ) :
    D t (2*k+1)+t=D t k * D t (k+1) := by
  have h := (congruences t 1 k 1 (by decide)).1
  rwa [show 1+k+k=2*k+1 by omega,add_comm 1 k,mul_comm (D t (k+1)),D] at h

end BitRace.TwinTrace
