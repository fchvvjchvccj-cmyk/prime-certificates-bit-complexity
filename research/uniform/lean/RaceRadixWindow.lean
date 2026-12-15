import RaceRadixVolume

/-! 调用协作版实际阶、局部幂及短商窗口。始终以窗口选定的 x 为多项式自变量。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix.Band
open Twist.Six
variable {n x y F U V r : ℕ}
open BitRace.CubicGate BitRace.CubicGate.Actual BitRace.CubicGate.Actual.Parts

theorem fromParts {d p L C : ℕ} (blocks : List Part)
    (ns : ∀ a : ℕ, n≠a*a) (pr : p.Prime) (dp : p ∣ n) (o : orbit n d p)
    (hd : d ∣ phi n) (fd : F ∣ d) (split : phi n=F*C) (take : mass blocks ∣ C)
    (ok : ∀ u ∈ blocks, Valid (phi n) d u)
    (hi : U=n/(stride n*(F*gain blocks)+1)) (lo : ∀ x, F*gain blocks≤phi x → L≤x) (lp : 0<L) (vy : V=n/L)
    (test : ∀ r ∈ [n%F,n^2%F], ∃ f : Vec, valid f n F r ∧ weight f U V < (F:ℤ)^6 ∧
      ∀ x : ℕ, 1<x → L≤x → x≤U → x ≡ r [MOD F] → x ∣ n → poly f n x ≠ 0) :
    n.Prime := by
  have low := BitRace.CubicGate.Actual.Parts.product blocks split fd hd take ok
  obtain ⟨q,e⟩ := dp
  have q0 : q≠0 := by intro z; subst q; apply ns 0; simpa using e
  by_cases hq : q=1
  · rwa [e,hq,mul_one]
  obtain ⟨x,xp,⟨y,eq⟩,up,g,alt⟩ := window fd e pr.one_lt (by omega) ns hd o low
  have xl := lo x g
  have xu : x≤U := hi.symm ▸ up
  have yv : y≤V := by
    rw [vy,Nat.le_div_iff_mul_le lp,eq,mul_comm y]
    exact Nat.mul_le_mul_right y xl
  have take (r : ℕ) (mem : r ∈ [n%F,n^2%F]) (h : x ≡ r [MOD F]) : False := by
    obtain ⟨f,a,b,c⟩ := test r mem
    exact c x xp xl xu h ⟨y,eq⟩ (vanish a h (cop (dvd_trans fd hd)) eq xu yv b)
  exfalso
  rcases alt with a|a
  · exact take (n%F) (by simp) (a.trans (Nat.mod_modEq _ _).symm)
  exact take (n^2%F) (by simp) (a.trans (Nat.mod_modEq _ _).symm)

theorem fromLocal {K : Type} [Field K] {a b c : K} {A B M p j : ℕ}
    (unit : a*b*c=1) (h : a^A=b^B) (g : b^A=c^B) (f : c^A=a^B)
    (e : M=A^2+A*B+B^2) (cp : B.Coprime M) (rel : A ≡ B*n [MOD M]) (ne : a≠1)
    (fr : j=0 ∧ a^p=a ∨ j=1 ∧ a^p=b ∨ j=2 ∧ a^p=c)
    (dv : M ∣ phi n) :
    1<orderOf a ∧ orderOf a ∣ phi n ∧ orbit n (orderOf a) p := by
  obtain ⟨lo,hd,eq,_⟩ := localPower unit h g f e cp rel ne j fr
  refine ⟨lo,hd.trans dv,?_⟩
  rcases fr with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · left;simpa using eq
  · right;left;simpa using eq
  · exact .inr (.inr eq)

theorem signs {H : ℕ} (hn : 0<n)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p ≡ 1 [MOD H] ∨ p ≡ n [MOD H])
    (sq : n^2 ≡ 1 [MOD H]) (x : ℕ) (dx : x ∣ n) :
    x ≡ 1 [MOD H] ∨ x ≡ n [MOD H] := by
  induction x using Nat.recOnMul with
  | zero => simp at dx;omega
  | one => exact .inl (Nat.ModEq.refl _)
  | prime p hp => exact all p hp dx
  | mul a b ha hb =>
    rcases ha ((dvd_mul_right ..).trans dx) with h|h <;>
      rcases hb ((dvd_mul_left ..).trans dx) with g|g
    · left;simpa using h.mul g
    · right;simpa using h.mul g
    · right;simpa using h.mul g
    · left;exact (h.mul g).trans (by rw [←pow_two];exact sq)

theorem combineFixed {H : ℕ} (cp : H.Coprime F)
    (side : x ≡ 1 [MOD H] ∨ x ≡ n [MOD H])
    (orb : x ≡ n [MOD F] ∨ x ≡ n^2 [MOD F]) :
    ∃ a ∈ [1,n], ∃ b ∈ [n,n^2], x ≡ (Nat.chineseRemainder cp a b).val [MOD H*F] := by
  have fuse (a b : ℕ) (h : x ≡ a [MOD H]) (g : x ≡ b [MOD F]) :
      x ≡ (Nat.chineseRemainder cp a b).val [MOD H*F] := by
    have e := (Nat.chineseRemainder cp a b).property
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h.trans e.1.symm,g.trans e.2.symm⟩
  rcases side with h|h <;> rcases orb with g|g
  · exact ⟨1,by simp,n,by simp,fuse _ _ h g⟩
  · exact ⟨1,by simp,n^2,by simp,fuse _ _ h g⟩
  · exact ⟨n,by simp,n,by simp,fuse _ _ h g⟩
  · exact ⟨n,by simp,n^2,by simp,fuse _ _ h g⟩

end BitRace.OrbitEnd.Joint.SumGate.Radix.Band
