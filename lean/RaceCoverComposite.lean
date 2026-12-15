import RaceCoverPrime

/-! 显式最小因子试除在无界合数上的障碍。允许预先排除任何固定的小因子表。 -/
namespace BitRace.PlusTrace.Cover
open Replay
variable {p n m : ℕ}

theorem family (L m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, L<p ∧ p.Prime ∧ ¬(2*p+1).Prime ∧ (2*p+1).Coprime m := by
  have hc : m.Coprime (2*m+1) := by rw [add_comm,Nat.coprime_add_mul_right_right];simp
  have ht : (m-1).Coprime m := by rw [Nat.coprime_self_sub_left hm];simp
  obtain ⟨a,h₁,h₂⟩ := Nat.chineseRemainder hc (m-1) m
  have co := (Lift.transfer h₁ ht).mul_right (Lift.transfer h₂ hc)
  obtain ⟨p,hp,pr,hh⟩ := Nat.forall_exists_prime_gt_and_modEq (L+m) (by positivity) co
  have h₃ : p ≡ m-1 [MOD m] := (hh.of_dvd (dvd_mul_right _ _)).trans h₁
  have h₄ : p ≡ m [MOD 2*m+1] := (hh.of_dvd (dvd_mul_left _ _)).trans h₂
  have hd : 2*m+1 ∣ 2*p+1 :=
    (((h₄.mul_left 2).add_right 1).dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have he := (h₃.mul_left 2).add_right 1
  rw [show 2*(m-1)+1=m-1+m by omega] at he
  refine ⟨p,by omega,pr,?_,Lift.transfer he (by simpa using ht)⟩
  intro hn
  have := hn.eq_one_or_self_of_dvd _ hd
  omega

theorem need (hb : 64 ≤ n.size) (hp : p.Prime) (hn : n=2*p+1) :
    ¬Enough n (n-1) [] ∧ ¬Enough n p [2] ∧ parts n=(1,[p,2]) := by
  have hx := hp.one_lt
  have hv : 2 ≤ radius n := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 1≤(n.size+2)/3)
  have large (r : ℕ) (l : List ℕ) (hr : p≤r) : ¬Enough n r l := by
    have hs : 0 < min (radius n) (2^l.length) := lt_min (by omega) (by positivity)
    have hh : r ≤ volume n r l :=
      (Nat.le_mul_of_pos_right r (by omega : 0<radius n)).trans (Nat.le_mul_of_pos_right _ hs)
    have := Nat.mul_le_mul (by omega : 3 ≤ 16*n.size) (hr.trans hh)
    unfold Enough;omega
  have h₁ := large (n-1) [] (by omega)
  have h₂ := large p [2] le_rfl
  refine ⟨h₁,h₂,?_⟩
  unfold Enough at h₁ h₂
  have hf : (n-1).minFac=2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
  rw [parts,pick,dite_eq_right (not_or.mpr ⟨by omega,h₁⟩),hf,show (n-1)/2=p by omega,
    pick,dite_eq_right (not_or.mpr ⟨by omega,h₂⟩),hp.minFac_eq,Nat.div_self hp.pos,pick,
    dite_eq_left (Or.inl le_rfl)]

theorem trial (hb : 64 ≤ n.size) (hn : n=2*p+1) :
    CM.V n.size < p.sqrt/2-1 := by
  have hh : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have ht : 2^n.size=2^(n.size-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have hi := Cross.bigCross _ hb
  have hs : 4*n.size^2 ≤ p.sqrt := by
    rw [Nat.le_sqrt]
    rw [show 4*n.size^2*(4*n.size^2)=16*n.size^4 by ring]
    omega
  have := CM.V_le_U n.size
  have := CM.U_upper n.size
  have : 64*n.size ≤ n.size^2 := by nlinarith
  omega

theorem composites {S : Type} (P : Plan S) (spec : ∀ n, Uniform n (P.tree n))
    (L m : ℕ) (hm : 0 < m) : ∃ n p : ℕ, L<n.size ∧ ¬n.Prime ∧ n.Coprime m ∧
      p.Prime ∧ n=2*p+1 ∧ parts n=(1,[p,2]) ∧ ∃ z ∈ (P.tree n).leaves,
      Duo.read z=2 ∧ (P.tree n).accept z=false ∧
      ((Fin (p.sqrt/2-1) ↪ Fin ((P.tree n).time z)) → CM.V n.size < (P.tree n).time z+1) := by
  obtain ⟨p,hl,hp,hc,hco⟩ := family (2^(L+64)) m hm
  let n := 2*p+1
  have hn : n=2*p+1 := rfl
  have hs : L+64<n.size := Nat.lt_size.mpr (by omega)
  have hb : 64 ≤ n.size := by omega
  have hw : 2 < 2^Duo.width n :=
    Nat.pow_lt_pow_right (by decide : 1<2) (by unfold Duo.width;omega : 1<Duo.width n)
  obtain ⟨z,hz,he⟩ := Duo.encode hw
  have hle := ((spec n).len _).mpr hz
  refine ⟨n,p,by omega,hc,hco,hp,hn,(need hb hp hn).2.2,z,hle,he,?_,?_⟩
  · rw [(spec n).yes _ hle]
    exact Bool.eq_false_iff.mpr fun ha => hc (safe ha)
  · intro paid
    have ht := Fintype.card_le_of_embedding paid
    simp only [Fintype.card_fin] at ht
    exact Nat.lt_succ_of_le ((trial hb hn).le.trans ht)

end BitRace.PlusTrace.Cover
