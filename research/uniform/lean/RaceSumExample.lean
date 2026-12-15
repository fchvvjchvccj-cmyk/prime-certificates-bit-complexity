import RaceSumNorm

/-! 直接把单一六次多项式证书接到同一素因子上。具体判定不调用输入数的素性判定。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

theorem signed {p : ℕ} (hp : p.Prime) (odd : p%2=1) (h3 : p≠3) (h7 : p≠7)
    (z : ZMod p) (e : norm z=0) : 3 ∣ p-1 ∧ (7 ∣ p-1 ∨ 7 ∣ p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,a,hx,ha,_⟩ := extract z e
  have non (k : ℕ) (hk : k.Prime) (ne : p≠k) : (k:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    exact ne (((Nat.dvd_prime hk).mp h).resolve_left hp.ne_one)
  constructor
  · have h : x^3=1 := by linear_combination (x-1)*hx
    have nz : x≠0 := by intro g;rw [g] at hx;norm_num at hx
    have ne : x≠1 := by
      intro g;rw [g] at hx
      apply non 3 (by decide) h3
      push_cast;linear_combination hx
    have ord : orderOf x=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_of_pow_eq_one h)).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
    rw [←ord]
    exact ZMod.orderOf_dvd_card_sub_one nz
  · have n2 : a≠2 := by
      intro g;rw [g] at ha
      apply non 7 (by decide) h7
      unfold cubic at ha
      push_cast;linear_combination ha
    apply localSign (h:=7) (a:=a.val) (mods:=[7]) odd hp (dvd_refl p) rfl (by simp;decide)
    · rw [ZMod.natCast_zmod_val,←sub_eq_zero,traceSeven,ha]
      ring
    · intro u hu
      have eq : u=7 := by simpa using hu
      rw [eq,delta,show 7/7=1 by decide,ZMod.natCast_zmod_val,
        show pair a 1=(a,a^2-2) by rw [show pair a 1=pair a (2*0+1) from rfl,Tree.odd];simp [pair];ring]
      simpa using sub_ne_zero.mpr n2

theorem joint (two : 2≤n) (odd : n%2=1) (f : 3 ∣ n-1) (h : 7 ∣ n+1)
    (z : ZMod n) (eq : norm z=0) : Aligned n 3 7 := by
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have h3 : p≠3 := by intro e;rw [e] at dv;omega
  have h7 : p≠7 := by intro e;rw [e] at dv;omega
  have o : p%2=1 := by
    by_contra! he
    have := dvd_trans (show 2 ∣ p by omega) dv
    omega
  let g := ZMod.castHom dv (ZMod p)
  have r : norm (g z)=0 := by
    have e := congrArg g eq
    simp only [norm,map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero] at e
    exact e
  exact ⟨by decide,f,p,hp,dv,signed hp o h3 h7 _ r⟩

theorem smallExample : Nat.Prime 39367 := by
  have h := joint (n:=39367) (by decide) (by decide) (by decide) (by decide)
    19796 (by decide +kernel)
  have d : Data 39367 6 7 13 :=
    ⟨by decide,evenStep (by decide) h (by decide),by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  by_contra bad
  obtain ⟨u,v,hu,hv,e⟩ := coords d bad
  obtain ⟨_,a,b⟩ := equations d e
  obtain ⟨lt,le⟩ := area hu hv (by decide) e
  change 1764*(u*v)<39367 at lt
  change 1=(u+v)%6 at a
  change (937+u)%7=v%7 at b
  have ts : u+v=7 ∨ u+v=13 ∨ u+v=19 := by omega
  have list : (u=4 ∧ v=3) ∨ (u=7 ∧ v=6) ∨ (u=3 ∧ v=16) ∨
      (u=10 ∧ v=9) ∨ (u=17 ∧ v=2) := by
    clear * - ts hu hv b
    rcases ts with t|t|t <;> have uu : u≤18 := by omega
    all_goals interval_cases u <;> omega
  rcases list with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact absurd e (by unfold splitForm;decide)

end BitRace.OrbitEnd.Joint.SumGate
