import RaceDuoSound

/-! 若两侧都没有短周期，网格不会发生碰撞。
    迹相等同时允许正向和逆向的幂，因此还须排除指数之和。 -/
namespace BitRace.PlusTrace.Duo
variable {K : Type} [Field K] {v w : K} {i m e p : ℕ}

def Long (x : K) (e : ℕ) :=
  ∀ d : ℕ, 0<d → d≤2*side e^2 → x^(2*d)≠1

theorem apart (h : Long v e) (hv : v≠0) (hi : i < m) (hb : m+i ≤ 2*side e^2) :
    v^(2*m)≠v^(2*i) := by
  intro he
  apply h (m-i) (by omega) (by omega)
  apply mul_right_cancel₀ (pow_ne_zero (2*i) hv)
  rw [← pow_add,show 2*(m-i)+2*i=2*m by omega,he,one_mul]

theorem traceApart (h : Long v e) (hw : v*w=1) (hi : i < m)
    (hb : m+i ≤ 2*side e^2) : right (v+w) m ≠ right (v+w) i := by
  intro he
  simp only [right,pair_eq hw] at he
  have hv (j : ℕ) : v^(2*j)*w^(2*j)=1 := by rw [← mul_pow,hw,one_pow]
  have hx : (v^(2*m)-v^(2*i))*(v^(2*m)-w^(2*i))=0 := by
    linear_combination v^(2*m)*he - hv m + hv i
  have hy := (mul_eq_zero.mp hx).resolve_left
    (sub_ne_zero.mpr (apart h (left_ne_zero_of_mul_eq_one hw) hi hb))
  apply h (m+i) (by omega) hb
  rw [mul_add,pow_add,sub_eq_zero.mp hy,mul_comm,hv]

noncomputable def embed (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p) (Ext p)

theorem passes [Fact p.Prime] (hp : 2<p) (a : ZMod p) (ha : a≠0)
    {x y : Ext p} (hw : x*y=1) (hs : x+y=embed p a)
    (ht : (pair a (p+1)).1=2) (hl : Long (embed p a) (height p.size))
    (hr : Long x (height p.size)) : check p a.val=true := by
  have pr := (Fact.out : p.Prime)
  rw [check_iff pr.pos,ZMod.natCast_zmod_val]
  refine ⟨hp,Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)),ZMod.val_lt _,
    ZMod.pow_card_sub_one_eq_one ha,ht,?_,?_⟩
  · rw [packet_iff]
    intro j hj i hi
    obtain ⟨h₁,h₂⟩ := bounds hi hj
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro he
    have he' := congrArg (embed p) he
    simp only [left,EuclidStrip.binary_eq,map_pow] at he'
    exact apart hl ((map_ne_zero_iff _ (embed p).injective).mpr ha) h₁ h₂ he'
  · rw [packet_iff]
    intro j hj i hi
    obtain ⟨h₁,h₂⟩ := bounds hi hj
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro he
    have he' := congrArg (embed p) he
    simp only [right,(pair_map (embed p) _ _).1,← hs] at he'
    exact traceApart hr hw h₁ h₂ he'

end BitRace.PlusTrace.Duo
