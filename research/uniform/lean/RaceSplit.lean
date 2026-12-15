import RaceMinusLink

/-! 每个轨道的两个带符号关系、反向延拓及精确计数。 -/
namespace BitRace.Split
variable {F : Type*} [Field F]

theorem bezout {G : Type*} [Group G] (x : G) (A B : ℤ) :
    x ^ A = 1 ∧ x ^ B = 1 ↔ x ^ A.gcd B = 1 := by
  constructor
  · rintro ⟨h,k⟩
    rw [←zpow_natCast,Int.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,h,k,one_zpow,one_zpow,one_mul]
  · intro h
    obtain ⟨i,hi⟩ := Int.gcd_dvd_left A B
    obtain ⟨j,hj⟩ := Int.gcd_dvd_right A B
    constructor
    · rw [hi,zpow_mul,zpow_natCast,h,one_zpow]
    · rw [hj,zpow_mul,zpow_natCast,h,one_zpow]

def Grid (F : Type*) [Field F] (n q d a c : ℕ) (s t : ℤ) :=
  {f : ℕ → ℕ → Fˣ //
    (∀ i j, f i j = (f 0 0) ^ ((n:ℤ)^i * (q:ℤ)^j)) ∧
    (∀ i j, f (i+d) j = f i j ^ s) ∧
    (∀ i j, f i (j+a) = f (i+c) j ^ t)}

def size (n q d a c : ℕ) (s t : ℤ) :=
  Int.gcd ((n:ℤ)^d-s) ((q:ℤ)^a-t*(n:ℤ)^c)

theorem seed {n q d a c : ℕ} {s t : ℤ} (f : Grid F n q d a c s t) :
    f.val 0 0 ∈ rootsOfUnity (size n q d a c s t) F := by
  rw [mem_rootsOfUnity,size,←bezout,zpow_sub,zpow_sub,←div_eq_mul_inv,←div_eq_mul_inv,
      div_eq_one,div_eq_one]
  have u := f.property.2.1 0 0
  have v := f.property.2.2 0 0
  rw [zero_add, f.property.1 d 0, pow_zero, mul_one] at u
  rw [zero_add,zero_add,f.property.1 0 a, f.property.1 c 0,pow_zero,one_mul,pow_zero,mul_one] at v
  exact ⟨u,by rw [mul_comm t,zpow_mul]; exact v⟩

def extend (n q d a c : ℕ) (s t : ℤ) :
    Grid F n q d a c s t ≃ rootsOfUnity (size n q d a c s t) F where
  toFun f := ⟨f.val 0 0,seed f⟩
  invFun z := by
    have h : z.val ∈ rootsOfUnity (size n q d a c s t) F := z.property
    have e := (mem_rootsOfUnity _ _).mp h
    change z.val ^ (Int.gcd ((n:ℤ)^d-s) ((q:ℤ)^a-t*(n:ℤ)^c)) = 1 at e
    rw [←bezout,zpow_sub,zpow_sub,←div_eq_mul_inv,←div_eq_mul_inv,
        div_eq_one,div_eq_one] at e
    refine ⟨fun i j => z.val ^ ((n:ℤ)^i*(q:ℤ)^j), ?_,?_,?_⟩
    · intro i j
      simp
    · intro i j
      dsimp only
      rw [show (n:ℤ)^(i+d)*(q:ℤ)^j = (n:ℤ)^d*((n:ℤ)^i*(q:ℤ)^j) by ring,
          zpow_mul,e.1,←zpow_mul,←zpow_mul,mul_comm s]
    · intro i j
      dsimp only
      rw [show (n:ℤ)^i*(q:ℤ)^(j+a) = (q:ℤ)^a*((n:ℤ)^i*(q:ℤ)^j) by ring,
          zpow_mul,e.2,←zpow_mul,←zpow_mul]
      congr 1
      ring
  left_inv f := Subtype.ext (funext fun i => funext fun j => (f.property.1 i j).symm)
  right_inv z := by
    apply Subtype.ext
    change z.val ^ ((n:ℤ)^0*(q:ℤ)^0) = z.val
    simp

theorem capacity (n q d a c I : ℕ) (s t : ℤ) [NeZero (size n q d a c s t)]
    {ζ : F} (h : IsPrimitiveRoot ζ (size n q d a c s t)) :
    Nat.card (Fin I → Grid F n q d a c s t) = size n q d a c s t ^ I := by
  rw [Nat.card_fun,Nat.card_congr (extend (F:=F) n q d a c s t),
      h.card_rootsOfUnity,Nat.card_fin]

theorem splitGcd (u v : ℕ) :
    Nat.gcd ((u+1)*(v+1)-1) u = Nat.gcd u v ∧
    Nat.gcd ((u+1)*(v+1)-1) v = Nat.gcd u v := by
  constructor
  · rw [show (u+1)*(v+1)-1=v+(v+1)*u by rw [mul_comm, mul_add, mul_one]; omega,
        Nat.gcd_add_mul_right_left,Nat.gcd_comm]
  · rw [show (u+1)*(v+1)-1=u+(u+1)*v by rw [mul_add, mul_one]; omega,
        Nat.gcd_add_mul_right_left]

#print axioms bezout
#print axioms seed
#print axioms extend
#print axioms capacity
#print axioms splitGcd
end BitRace.Split
