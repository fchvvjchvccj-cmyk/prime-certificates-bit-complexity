import RaceDuoClean

/-! 一个参数若不通过后继总迹，就对应两个不同的前驱单位根。
    由此直接估计每个素数上的失败个数。 -/
namespace BitRace.PlusTrace.Duo
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime]

def blocked (p : ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p)).filter (fun a => (pair a (p+1)).1 ≠ 2)

theorem root_count (K : Type) [Field K] (m : ℕ) :
    (nthRootsFinset m (1:K)).card ≤ m := by
  classical
  unfold nthRootsFinset
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

theorem recover {K : Type} [Field K] {v w : K} (h : v*w=1) : v+v⁻¹=v+w := by
  rw [inv_eq_of_mul_eq_one_right h]

theorem alternatives {a : ZMod p} (hb : a ∈ blocked p)
    {x y : Ext p} (h : x*y=1) (he : x+y=embed p a) :
    x^(p-1)=1 ∧ x≠y := by
  have hp := (Fact.out : p.Prime)
  have ht : x^(p+1)≠1 := by
    intro hx
    apply (mem_filter.mp hb).2
    apply (embed p).injective
    rw [(pair_map _ _ _).1,← he,map_ofNat]
    exact (trace_iff h _).mpr hx
  have hu := (sides h (show (x+y)^p=x+y by rw [he];exact fixed _)).resolve_right ht
  refine ⟨hu,fun hh => ht ?_⟩
  have hw : x^p=x := by
    calc
      x^p = x^(p-1+1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
      _ = x := by rw [pow_succ,hu,one_mul]
  rw [pow_succ,hw,show x*x=1 by rwa [← hh] at h]

theorem split_count (hp : 2<p) : 2*(blocked p).card ≤ p-1 := by
  classical
  choose x y hw hs using (fun a : ZMod p => roots (two hp) (embed p a))
  let f : ZMod p × Bool → Ext p := fun z => if z.2 then x z.1 else y z.1
  have key (z : ZMod p × Bool) : f z+(f z)⁻¹=embed p z.1 := by
    unfold f
    split
    · exact (recover (hw _)).trans (hs _)
    · rw [recover (show y z.1*x z.1=1 by rw [mul_comm,hw]),add_comm,hs]
  have hm : Set.MapsTo f (↑(blocked p ×ˢ (univ : Finset Bool)))
      (↑(nthRootsFinset (p-1) (1:Ext p))) := by
    intro z hz
    have ha := (mem_product.mp hz).1
    apply (mem_nthRootsFinset (by omega : 0<p-1) _).mpr
    unfold f
    split
    · exact (alternatives ha (hw _) (hs _)).1
    · exact (alternatives ha (x := y z.1) (y := x z.1)
        (by rw [mul_comm,hw]) (by rw [add_comm,hs])).1
  have hi : Set.InjOn f (↑(blocked p ×ˢ (univ : Finset Bool))) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ _ he
    have hac : a=c := (embed p).injective (by
      have hh := key (a,b)
      rw [he,key] at hh
      exact hh.symm)
    subst c
    have hne := (alternatives (mem_product.mp ha).1 (hw _) (hs _)).2
    change x a ≠ y a at hne
    cases b <;> cases d
    · rfl
    · exact (hne he.symm).elim
    · exact (hne he).elim
    · rfl
  have ht := (card_le_card_of_injOn f hm hi).trans (root_count _ _)
  simpa [card_product,mul_comm] using ht

end BitRace.PlusTrace.Duo
