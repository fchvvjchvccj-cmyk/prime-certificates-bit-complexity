import RaceHexOrbit

/-! 整数群环使用六坐标。短关系的消元只要求核验两条整数线性表示。 -/
namespace BitRace.Hex
open Finset
abbrev V := Fin 6 → ℤ
def con (m : ℕ) : V := ![(m:ℤ),0,0,0,0,0]
def rel (n : ℕ) : V := ![(n:ℤ),-1,0,0,0,0]
def ev (n : ℕ) (a : V) := ∑ i : Fin 6, a i*(n:ℤ)^i.val
def rot (a : V) (j : Fin 6) : V := fun i => a (i-j)
def mix (a w : V) : V := ∑ j : Fin 6, (w j) • rot a j

variable {G : Type} [CommGroup G] (σ : G →* G) (x : G)
def act (a : V) := ∏ i : Fin 6, ((σ : G → G)^[i.val] x)^(a i)

theorem add (a b : V) : act σ x (a+b)=act σ x a*act σ x b := by
  simp [act,zpow_add,prod_mul_distrib]
theorem scale (z : ℤ) (a : V) : act σ x (z • a)=act σ x a ^ z := by
  simp only [act,Pi.smul_apply,smul_eq_mul]
  rw [←prod_zpow]
  apply prod_congr rfl
  intro i _
  rw [mul_comm,zpow_mul]

theorem rotate (cycle : (σ : G → G)^[6] x=x) (j : Fin 6) (a : V) :
    act σ x (rot a j)=(σ : G → G)^[j.val] (act σ x a) := by
  have mp (r : ℕ) : (σ : G → G)^[r] (act σ x a)=
      ∏ i : Fin 6, ((σ : G → G)^[r] ((σ : G → G)^[i.val] x))^(a i) := by
    induction r with
    | zero => simp [act]
    | succ r h => simp only [Function.iterate_succ_apply',h,map_prod,map_zpow]
  rw [mp]
  symm
  apply Fintype.prod_equiv (Equiv.addRight j)
  intro i
  change _ = ((σ : G → G)^[(i+j).val] x)^(a (i+j-j))
  rw [add_sub_cancel_right,←Function.iterate_add_apply,Fin.add_def,add_comm j.val]
  have l := i.isLt
  have r := j.isLt
  by_cases h : i.val+j.val<6
  · dsimp;rw [Nat.mod_eq_of_lt h]
  · have e : i.val+j.val=(i.val+j.val)%6+6 := by omega
    dsimp
    conv_lhs => rw [e,Function.iterate_add_apply,cycle]

theorem span {a : V} (cycle : (σ : G → G)^[6] x=x) (ok : act σ x a=1) (w : V) :
    act σ x (mix a w)=1 := by
  have h (j : Fin 6) : act σ x (w j • rot a j)=1 := by
    rw [scale,rotate σ x cycle,ok]
    have u (k : ℕ) : (σ : G → G)^[k] 1=1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,map_one]
    rw [u,one_zpow]
  unfold mix
  generalize (univ : Finset (Fin 6))=s
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert i s hi ih => rw [sum_insert hi,add,h,ih,one_mul]

theorem con_act (m : ℕ) : act σ x (con m)=x^m := by
  simp [act,con,Fin.prod_univ_succ]
theorem rel_act (n : ℕ) : act σ x (rel n)=x^n*(σ x)⁻¹ := by
  simp [act,rel,Fin.prod_univ_succ]

theorem short {a : V} (cycle : (σ : G → G)^[6] x=x) (ok : act σ x a=1)
    {u v : V} (w : V) (eq : u=v+mix a w) : act σ x u=act σ x v := by
  rw [eq,add,span σ x cycle ok,mul_one]

theorem three {n M : ℕ} {a b c : V} (cycle : (σ : G → G)^[6] x=x)
    (ok : act σ x a=1) (hb : act σ x b=1) (hc : act σ x c=1)
    (u v : V) (eb : con M=b+mix a u) (ec : rel n=c+mix a v) :
    x^M=1 ∧ x^n=σ x := by
  have l := short σ x cycle ok u eb
  have r := short σ x cycle ok v ec
  rw [con_act,hb] at l
  rw [rel_act,hc] at r
  exact ⟨l,mul_inv_eq_one.mp r⟩

theorem evaluate {n : ℕ} (h : x^n=σ x) (a : V) :
    act σ x a=x^(ev n a) := by
  unfold ev act
  rw [Finset.prod_congr rfl (g:=fun i : Fin 6 => x^(a i*(n:ℤ)^i.val)) (by
    intro i _
    rw [advance σ x h,mul_comm,zpow_mul,←Nat.cast_pow,zpow_natCast])]
  generalize (Finset.univ : Finset (Fin 6))=s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,ih,zpow_add]

end BitRace.Hex
