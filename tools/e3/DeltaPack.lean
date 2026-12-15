import tools.e3.SyncAll
namespace BitRace.Delta

/-- 同一个像指数限制任意坐标子集。 -/
theorem restrict {A B : Type} [Monoid A] [Monoid B] (f : A →* B)
    (x w : A) (u i : ℕ) (h : x^u=w^i) : (f x)^u=(f w)^i := by
  rw [← map_pow, h, map_pow]

/-- 各坐标位于相应的奇部核中，共享的二部只算一次。 -/
theorem subset {r P M : ℕ} {T : Type} [Fintype T]
    {G : Fin (r+1) → Type} [∀ i, CommGroup (G i)]
    (x : T → ∀ i, G i) (inj : Function.Injective x)
    (w : ∀ i, G i) (l : T → Fin P)
    (hit : ∀ t i, x t i ^ M=w i ^ (l t).val)
    (c : P.Coprime M)
    (E : Fin (r+1) → ℕ)
    [∀ i, Fintype (G i)]
    (top : ∀ t i, (x t i ^ P)^M=1)
    [∀ i, Fintype {z : G i // z^M=1}]
    (size : ∀ i, Fintype.card {z : G i // z^M=1} ≤ E i) :
    P^r * Fintype.card T ≤ ∏ i, P*E i := by
  classical
  let f : T → ∀ i, {z : G i // z^M=1} := fun t i => ⟨x t i ^ P,top t i⟩
  have h := Sync.pack l f (by
    intro t u he hf
    apply inj
    funext i
    have ep : x t i ^ P=x u i ^ P := congrArg Subtype.val (congrFun hf i)
    have em : x t i ^ M=x u i ^ M := by rw [hit,hit,he]
    have e : (x t i / x u i)^P.gcd M=1 :=
      pow_gcd_eq_one.mpr ⟨by rw [div_pow,ep,div_self'], by rw [div_pow,em,div_self']⟩
    rw [c.gcd_eq_one,pow_one] at e
    exact div_eq_one.mp e)
  rw [Fintype.card_fin,Fintype.card_pi] at h
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i _ => size i))))

theorem repeated {G : Type} [Group G] {x : G} {m q e : ℕ}
    (c : m.Coprime q) (h : x^m=1) (k : x^(q^e)=1) : x=1 := by
  have z := pow_gcd_eq_one.mpr ⟨h,k⟩
  rwa [(c.pow_right e).gcd_eq_one,pow_one] at z

theorem repair {G : Type} [CommGroup G] {x v : G} {d r a : ℕ}
    (c : r.Coprime a) (h : x^(d*a)=1) (k : v^(d*r)=1) :
    (x*v)^(d*a)=1 ↔ v^d=1 := by
  rw [mul_pow,h,one_mul,pow_mul]
  rw [pow_mul] at k
  constructor
  · intro ha
    have z := pow_gcd_eq_one.mpr ⟨k,ha⟩
    rwa [c.gcd_eq_one,pow_one] at z
  · intro hv
    rw [hv,one_pow]

theorem tree {G : Type} [Monoid G] (v : G) (h a b : ℕ) :
    (v^h)^b=v^(h*b) ∧ (v^h)^a=v^(h*a) := by simp [pow_mul]

theorem pair {x y k u v : ℕ} (h : k^2*(x*y)<u*v) :
    k*x<u ∨ k*y<v := by
  by_contra! e
  exact (not_le.mpr h) ((Nat.mul_le_mul e.1 e.2).trans_eq (by ring))

end BitRace.Delta
