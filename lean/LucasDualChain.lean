import LucasDualShift

/-! 在整系数代数上把一次乘积的系数分解提升为任意乘加图的评价等式。 -/
namespace LucasDual
variable {A K : Type} [CommRing A] [CommRing K]

def glue (s u w c : A) := (1+s)*u+(1-s)*w+(s^2-1)*c

theorem transfer (ev : A →+* K) (s : A) (B : ℤ) (shift : ev s=B)
    (x y t u w c : A) (eq : x*y-t=glue (B:A) u w c) :
    ev (glue s u w c)=ev x*ev y-ev t := by
  rw [←map_mul,←map_sub,eq]
  simp only [glue,map_add,map_mul,map_one,map_sub,map_pow,shift,map_intCast]

theorem collect {ι : Type} (a : Finset ι) (B : ℤ) (e : ι → A)
    (v u w c : ι → ℤ) (link : ∀ i ∈ a, v i=mix B (u i) (w i) (c i)) :
    ∑ i ∈ a, (v i:A)*e i =
      glue (B:A) (∑ i ∈ a, (u i:A)*e i) (∑ i ∈ a, (w i:A)*e i)
        (∑ i ∈ a, (c i:A)*e i) := by
  simp only [glue,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [link i hi,mix]
  push_cast
  ring

inductive Circuit (A : Type)
  | leaf (x : A)
  | node (x y t : Circuit A)

def execute (op : A → A → A → A) : Circuit A → A
  | .leaf x => x
  | .node x y t => op (execute op x) (execute op y) (execute op t)

def standard (ev : A →+* K) : Circuit A → K
  | .leaf x => ev x
  | .node x y t => standard ev x*standard ev y-standard ev t

theorem chain (ev : A →+* K) (s : A) (B : ℤ) (shift : ev s=B)
    (op : A → A → A → A)
    (step : ∀ x y t, ∃ u w c : A, x*y-t=glue (B:A) u w c ∧ op x y t=glue s u w c)
    (z : Circuit A) : ev (execute op z)=standard ev z := by
  induction z with
  | leaf x => rfl
  | node x y t hx hy ht =>
    obtain ⟨u,w,c,h,e⟩ := step (execute op x) (execute op y) (execute op t)
    rw [execute,e,transfer ev s B shift _ _ _ _ _ _ h,hx,hy,ht,standard]

theorem freq (s u w c : A) :
    glue s u w c=u+w+s*(u-w)+s^2*c-c := by unfold glue;ring

theorem edges (s u w c : A) :
    glue s u w c=glue s u w 0+(s^2-1)*c := by unfold glue;ring

end LucasDual
