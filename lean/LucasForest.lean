import Mathlib

/-! 每种素数标签只取一条边。乘以一个标签后，该边收缩，
其余标签的加法阶原样保留。对任意非空子图重复即可排除环。 -/
namespace LucasForest
open Finset
variable {M l x y : ℕ}

def Edge (M l x y : ℕ) := ∀ k : ℕ, (k*x ≡ k*y [MOD M]) ↔ l ∣ k

theorem of_gcd (hm : 0 < M) (hl : l ∣ M) (xy : x ≤ y)
    (e : Nat.gcd (y-x) M = M/l) : Edge M l x y := by
  intro k
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k xy),← Nat.mul_sub,mul_comm k]
  constructor
  · intro h
    have z : (y-x)*k ≡ (y-x)*0 [MOD M] := by
      rw [mul_zero];exact Nat.modEq_zero_iff_dvd.mpr h
    have u := Nat.ModEq.cancel_left_div_gcd hm z
    rw [Nat.gcd_comm,e,Nat.div_div_self hl hm.ne'] at u
    exact Nat.modEq_zero_iff_dvd.mp u
  · intro h
    have d := Nat.gcd_dvd_left (y-x) M
    rw [e] at d
    simpa only [Nat.div_mul_cancel hl] using Nat.mul_dvd_mul d h

theorem forest (P V : Finset ℕ) (hne : V.Nonempty)
    (ok : ∀ p ∈ P, Nat.Prime p ∧ ∃ a ∈ V, ∃ b ∈ V, Edge M p a b) :
    #P+1 ≤ #V := by
  induction P using Finset.induction_on generalizing V with
  | empty => simpa using card_pos.mpr hne
  | @insert p P hp ih =>
    obtain ⟨pr,a,ha,b,hb,h⟩ := ok p (mem_insert_self _ _)
    let f := fun v => p*v % M
    have drop : #(V.image f) < #V := by
      apply lt_of_le_of_ne card_image_le
      intro he
      have eq : a=b := (card_image_iff.mp he) ha hb ((h p).mpr (dvd_refl _))
      exact pr.not_dvd_one ((h 1).mp (by rw [eq]))
    have keep (r : ℕ) (hr : r ∈ P) :
        r.Prime ∧ ∃ u ∈ V.image f, ∃ v ∈ V.image f, Edge M r u v := by
      obtain ⟨rp,i,hi,j,hj,w⟩ := ok r (mem_insert_of_mem hr)
      have ne : r ≠ p := by rintro rfl;exact hp hr
      have co := (Nat.coprime_primes rp pr).mpr ne
      refine ⟨rp,f i,mem_image_of_mem f hi,f j,mem_image_of_mem f hj,?_⟩
      intro k
      have reduce (i : ℕ) : k * f i ≡ k*p*i [MOD M] := by
        unfold f
        rw [mul_assoc]
        exact (Nat.mod_modEq _ _).mul_left _
      rw [show (k*f i ≡ k*f j [MOD M]) ↔ (k*p*i ≡ k*p*j [MOD M]) from
        ⟨fun e => (reduce i).symm.trans (e.trans (reduce j)),
         fun e => (reduce i).trans (e.trans (reduce j).symm)⟩,w]
      exact ⟨co.dvd_of_dvd_mul_right,fun e => dvd_mul_of_dvd_left e _⟩
    have := ih _ (hne.image f) keep
    rw [card_insert_of_notMem hp]
    omega

/-- 星形见证达到顶点数下界，未给计算这些幂的程序步数。 -/
theorem star (P : Finset ℕ) (hm : 0 < M) (ok : ∀ p ∈ P, Nat.Prime p ∧ p ∣ M) :
    #(insert 0 (P.image (M / ·))) = #P+1 := by
  have h (p : ℕ) (hp : p ∈ P) := (ok p hp).2
  have cover (p : ℕ) (hp : p ∈ P) : Edge M p 0 (M/p) := by
    apply of_gcd hm (h p hp) (Nat.zero_le _)
    rw [Nat.sub_zero,Nat.gcd_eq_left (Nat.div_dvd_of_dvd (h p hp))]
  apply le_antisymm
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  · exact forest P _ (insert_nonempty _ _) fun p hp =>
      ⟨(ok p hp).1,0,mem_insert_self _ _,M/p,
       mem_insert_of_mem (mem_image_of_mem _ hp),cover p hp⟩

end LucasForest
