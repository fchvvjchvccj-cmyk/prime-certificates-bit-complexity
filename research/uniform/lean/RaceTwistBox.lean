import RaceTwistSix

/-! 抽屉原理的碰撞空间大小为 n 的六次方。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist.Six
abbrev Box (a b c d e f g : ℕ) := Fin (a+1) × Fin (b+1) × Fin (c+1) × Fin (d+1) ×
  Fin (e+1) × Fin (f+1) × Fin (g+1)
variable {a b c d e f g n : ℕ}
def vec (x : Box a b c d e f g) : Vec :=
  (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.1.val,x.2.2.2.2.1.val,x.2.2.2.2.2.1.val,x.2.2.2.2.2.2.val)

theorem distinct : Function.Injective (@vec a b c d e f g) := by
  rintro ⟨i,j,k,l,m,u,v⟩ ⟨p,q,r,s,t,x,y⟩ h
  simpa [vec,Fin.ext_iff] using h

theorem short (hn : 0<n) (M R A B : ℕ)
    (size : n^6<(a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(g+1))
    (budget : a+A*b+A^2*c+A^3*(d+B*e+B^2*f+B^3*g)≤A^3*M^3) :
    ∃ z : Vec, z≠0 ∧ fits z M R n ∧ height z A B≤(A:ℤ)^3*M^3 := by
  let : NeZero n := ⟨by omega⟩
  let key : Box a b c d e f g → ZMod (n^3) × ZMod (n^2) × ZMod n :=
    fun x => (base (vec x) M R,slope (vec x) M R,bend (vec x) M R)
  have card : Fintype.card (ZMod (n^3) × ZMod (n^2) × ZMod n)<Fintype.card (Box a b c d e f g) := by
    simp only [Box,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using size
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key card
  refine ⟨vec y-vec x,sub_ne_zero.mpr (fun h => ne (distinct h.symm)),⟨?_,?_,?_⟩,?_⟩
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst eq)).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [base,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst (congrArg Prod.snd eq))).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [slope,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd (congrArg Prod.snd eq))).dvd
    convert h using 1
    simp only [bend,Prod.fst_sub,Prod.snd_sub];ring
  · have bound : (a:ℤ)+A*b+(A:ℤ)^2*c+(A:ℤ)^3*(d+(B:ℤ)*e+(B:ℤ)^2*f+(B:ℤ)^3*g)≤(A:ℤ)^3*M^3 := by
      exact_mod_cast budget
    apply le_trans _ bound
    unfold height
    simp only [vec,Prod.fst_sub,Prod.snd_sub]
    gcongr <;> apply Quartic.diff

end BitRace.OrbitEnd.Joint.SumGate.Twist.Six
