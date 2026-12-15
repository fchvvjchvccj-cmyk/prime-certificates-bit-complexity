import RaceStreamSupply
import RaceDuoWord

/-! 低位先读。只保存有界进位和三个小模剩余类，避免对每个候选商执行长除法。 -/
namespace BitRace.OrbitEnd
variable {m r n : ℕ} [NeZero m] {S : Finset ℕ}

def sieve (r : ℕ) (a b : ZMod m) : Bool :=
  decide (∀ k : Fin r, ∀ x y : ZMod m, x*y=a →
    x+y+(↑k.val+1)*b≠a+1)

def pass (m r n w : ℕ) [NeZero m] : Bool :=
  decide (n<(r+1)*w+3) && sieve r (n:ZMod m) w

theorem safe (two : 2≤n) (ok : ∀ h ∈ S, Local n h) (hit : pass m r n (width n S)=true) :
    n.Prime := by
  rw [pass,Bool.and_eq_true,decide_eq_true_eq,sieve,decide_eq_true_eq] at hit
  by_contra bad
  obtain ⟨p,q,k,hp,hq,hk,e,he⟩ := obstruction two ok bad
  have hkr : k≤r := by
    by_contra! h
    have := Nat.mul_le_mul_right (width n S) (show r+1≤k by omega)
    omega
  apply hit.2 ⟨k-1,by omega⟩ p q (by rw [←Nat.cast_mul,e])
  change (p:ZMod m)+q+((↑(k-1 : ℕ):ZMod m)+1)*_ = _
  have et : p+q+(k-1+1)*width n S=n+1 := by rw [Nat.sub_add_cancel hk];omega
  exact_mod_cast congrArg (fun t : ℕ => (t:ZMod m)) et

structure Reg (m r : ℕ) where
  carry : Fin (r+5)
  a : ZMod m
  b : ZMod m
  scale : ZMod m

noncomputable instance : Fintype (Reg m r) :=
  Fintype.ofInjective (fun u => (u.carry,u.a,u.b,u.scale)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rfl)

def initial (m r : ℕ) : Reg m r := ⟨⟨3,by omega⟩,0,0,1⟩

def tick (u : Reg m r) (d e : Bool) : Reg m r :=
  ⟨⟨(u.carry.val+(r+1)*e.toNat+1-d.toNat)/2,by
    have := u.carry.isLt
    cases e <;> cases d <;> simp only [Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one] <;> omega⟩,
   u.a+u.scale*d.toNat,u.b+u.scale*e.toNat,2*u.scale⟩

def decideAt (u : Reg m r) (x y : ℕ) :=
  decide (x<(r+1)*y+u.carry.val) &&
    sieve r (u.a+u.scale*(x:ZMod m)) (u.b+u.scale*(y:ZMod m))

theorem shift (u : Reg m r) (d e : Bool) (x y : ℕ) :
    decideAt (tick u d e) x y =
      decideAt u (d.toNat+2*x) (e.toNat+2*y) := by
  have he : x<(r+1)*y+(tick u d e).carry.val ↔
      d.toNat+2*x<(r+1)*(e.toNat+2*y)+u.carry.val := by
    simp only [tick,mul_add,mul_left_comm (r+1) 2 y]
    cases d <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  unfold decideAt
  simp only [he]
  simp only [tick,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 2 <;> ring

theorem beginAt (m r x y : ℕ) [NeZero m] :
    decideAt (initial m r) x y=pass m r x y := by
  simp [decideAt,initial,pass]
  rfl

end BitRace.OrbitEnd
