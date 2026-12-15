import RaceDuoRoot

/-! 只使用 65 的四阶根，终检不调用 911 的素性判定器。 -/
namespace BitRace.Duo
open BitRace.CubicGate.Actual.Parts
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem rough65 : Rough ⟨65,5⟩ := by
  intro r pr dv
  have h := BitRace.Thirteen.auxiliary (c:=65) (s:=1) (by decide) 8 (by decide) r dv
  have l := pr.one_lt
  change r%4=1%4 at h
  change 5≤r
  omega

def bin (x : ZMod 911 × ZMod 911) : List Bool → ℕ × (ZMod 911 × ZMod 911)
  | [] => (1,x)
  | b::l =>
    let (e,y) := bin x l
    if b then (2*e+1,step 5 (step 5 y y) x) else (2*e,step 5 y y)

theorem table : bin (3,2) [false,false,false,true,false,false,true,true]=(456,0,493) := by decide

theorem readBin {K : Type*} [Field K] (f : ZMod 911 →+* K) (u : K) (sq : u^2= -f 5) :
    (f 3+f 2*u)^456=f 493*u := by
  let val := fun z : ZMod 911 × ZMod 911 => f z.1+f z.2*u
  have mul (a b) : val (step 5 a b)=val a*val b := by
    simp only [val,step,map_add,map_sub,map_mul]
    linear_combination -f a.2 * f b.2 * sq
  have good (l : List Bool) : (f 3+f 2*u)^(bin (3,2) l).1=val (bin (3,2) l).2 := by
    induction l with
    | nil => simp [bin,val]
    | cons b l ih =>
      cases b <;> simp only [bin,Bool.false_eq_true,ite_false,ite_true,mul,pow_succ,
        mul_comm 2 (bin (3,2) l).1,pow_mul,ih,pow_zero,one_mul]
      rfl
  have h := good [false,false,false,true,false,false,true,true]
  rw [table] at h
  simpa only [val,map_zero,zero_add] using h

theorem demo : Nat.Prime 911 := by
  obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd (show 911≠1 by decide)
  let : Fact r.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod r)
  let f : ZMod 911 →+* K := (algebraMap (ZMod r) K).comp (ZMod.castHom dv (ZMod r))
  obtain ⟨u,sq⟩ := IsAlgClosed.exists_pow_nat_eq (-f 5) (by decide : 0<2)
  let x := f 3+f 2*u
  let y := f 3-f 2*u
  have eval (v : K) (h : v^2= -f 5) : (f 3+f 2*v)^456=f 493*v := by
    exact readBin f v h
  have a : x^456=f 493*u := eval u sq
  have b : y^456= -(f 493*u) := by
    simpa only [y,mul_neg,←sub_eq_add_neg] using eval (-u) (by rw [neg_sq,sq])
  have A : x*y=f 29 := by
    unfold x y
    rw [←sq_sub_sq,mul_pow,sq,←map_pow,←map_pow,←map_neg,←map_mul,←map_sub]
    exact congrArg f (by decide)
  have c : (f 493*u)^2=x*y := by
    rw [A,mul_pow,sq,←map_pow,←map_neg,←map_mul]
    exact congrArg f (by decide)
  have un : IsUnit (x*y) := by
    rw [A]
    exact ((ZMod.isUnit_iff_coprime 29 911).mpr (by decide)).map f
  have ne : (-1:K)≠1 := by
    intro h
    have ht : f (2:ℕ)=0 := by rw [map_natCast];push_cast;linear_combination -h
    exact (((ZMod.isUnit_iff_coprime 2 911).mpr (by decide)).map f).ne_zero ht
  obtain ⟨top,_,neg⟩ := half (n:=911) (by decide) un a b c
  have ty := (half (n:=911) (x:=y) (y:=x) (z:= -(f 493*u)) (by decide)
    (by rw [mul_comm];exact un) b (by rw [neg_neg];exact a) (by rw [neg_sq,c,mul_comm])).1
  have fixed (v : ZMod 911) : (f v)^r=f v := by
    unfold f
    rw [RingHom.comp_apply,←map_pow,ZMod.pow_card]
  have dir := lanes (p:=r) (u:=u) (by rw [sq,←map_neg,fixed]) (fixed 3) (fixed 2)
    (fixed 3) (fixed 2) top top
  have drop : x^(829920/65)≠1 := by
    have e : x^912=f 29 := by rw [show 912=911+1 by decide,pow_succ',top,A]
    rw [show 829920/65=912*14 by decide,pow_mul,e,←map_pow]
    intro h
    have z : f ((29:ZMod 911)^14-1)=0 := by rw [map_sub,h,map_one,sub_self]
    have unit : IsUnit ((29:ZMod 911)^14-1) := by
      rw [show (29:ZMod 911)^14-1=(863:ℕ) by decide]
      exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
    exact (unit.map f).ne_zero z
  have tall : x^829920=1 := by
    rw [show 829920=911*911-1 by decide]
    have h : x^(911*911)=x := by rw [pow_mul,top,ty]
    apply (isUnit_of_mul_isUnit_left un).mul_right_inj.mp
    rw [←pow_succ',show 911*911-1+1=911*911 by decide,h,mul_one]
  apply pair (x:=x) (y:=x) (s:=5) (t:=12967) (N:=829920) [⟨65,5⟩]
    (by decide) pr dv (by decide) (by decide) ne neg tall dir (by decide) _ (by decide) (by decide)
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact ⟨by decide,rough65,Or.inl drop⟩

end BitRace.Duo
