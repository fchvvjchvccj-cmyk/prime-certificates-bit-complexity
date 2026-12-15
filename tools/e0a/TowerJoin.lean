import BitRace.Replay.TowerOnes
import BitRace.Replay.GridScale
import RaceStreamSupply

/-! 与统一制证第十五轮的实定义联合编译。只靠这两种命中，合并任意多个权重也不够。 -/
namespace BitRace.Tower
open OrbitEnd

variable {x n s h : ℕ}

theorem plusOne (pos : 1 ≤ n) (dv : h ∣ n-1) : n ≡ 1 [MOD h] :=
  ((Nat.modEq_iff_dvd' pos).mpr dv).symm

theorem firstLocal (hx : Even x) (eq : n=term 0 x s+1) :
    Local n (2^(s+1)) ∧ OrbitEnd.weight n (2^(s+1)) = (2^(s+1))^2 := by
  obtain ⟨dv,all⟩ := one_side hx eq
  have ph : 1<2^(s+1) := one_lt_pow₀ (by decide) (by omega)
  have e := plusOne (by omega) dv
  have cp : n.Coprime (2^(s+1)) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    unfold Nat.ModEq at e
    rw [e,Nat.mod_eq_of_lt ph,Nat.gcd_one_left]
  refine ⟨⟨⟨ph,cp,?_⟩,by simpa using e.pow 2⟩,by rw [OrbitEnd.weight,Nat.gcd_eq_left dv,sq]⟩
  intro p hp d
  exact ⟨0,live ph cp,by rw [pow_zero];exact plusOne hp.one_lt.le (all p hp d)⟩

theorem secondLocal (hx : Odd x) (pos : 0<s) (eq : n=term 4 x s+2) :
    Local n (2^(s+2)) ∧ OrbitEnd.weight n (2^(s+2)) = 2^(s+2)*2 := by
  obtain ⟨dv,all⟩ := two_side hx pos eq
  set h := 2^(s+2)
  have ph : 1<h := one_lt_pow₀ (by decide) (by omega)
  have cp := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right dv
  have e : (n:ZMod h) = -1 := by
    have g := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    rw [Nat.cast_add,Nat.cast_one] at g
    exact eq_neg_of_add_eq_zero_left g
  refine ⟨⟨⟨ph,cp,?_⟩,?_⟩,?_⟩
  · intro p hp d
    rcases all p hp d with u|u
    · exact ⟨0,live ph cp,by rw [pow_zero];exact plusOne hp.one_lt.le u⟩
    have pe : p ≡ n [MOD h] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      ((Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm)
    rcases eq_or_lt_of_le (show 1≤orderOf (n:ZMod h) from live ph cp) with ho|ho
    · refine ⟨0,live ph cp,pe.trans ?_⟩
      have g := pow_orderOf_eq_one (n:ZMod h)
      rw [←ho,pow_one] at g
      rw [pow_zero,←ZMod.natCast_eq_natCast_iff,Nat.cast_one]
      exact g
    exact ⟨1,ho,by rw [pow_one];exact pe⟩
  · rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,e]
    simp
  · have even : 2 ∣ h := dvd_pow_self _ (by omega : s+2≠0)
    have g : Nat.gcd h (n-1) ∣ 2 := by
      have r := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left h (n-1)) dv) (Nat.gcd_dvd_right h (n-1))
      rwa [show n+1-(n-1)=2 by omega] at r
    have o := dvd_trans even dv
    rw [OrbitEnd.weight,Nat.dvd_antisymm g (Nat.dvd_gcd even (by omega))]

theorem offered (a : Offered n h) :
    Local n h ∧ (∃ i : ℕ, OrbitEnd.weight n h=2^i) ∧ OrbitEnd.weight n h ≤ 4*n.size^2 := by
  obtain ⟨x,s,hx,pos,⟨ev,eq,rfl⟩|⟨od,eq,rfl⟩⟩ := a
  · obtain ⟨loc,w⟩ := firstLocal ev eq
    have b : 2^s<n.size := Nat.lt_size.mpr ((power hx 0 s).trans (by omega))
    refine ⟨loc,⟨(s+1)*2,by rw [pow_mul,w]⟩,?_⟩
    rw [w,pow_succ 2 s,mul_pow,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left b.le 2)
  · obtain ⟨loc,w⟩ := secondLocal od pos eq
    have b : 2^s<n.size := Nat.lt_size.mpr ((power hx 4 s).trans (by omega))
    refine ⟨loc,⟨s+2+1,by rw [pow_succ _ (s+2),w]⟩,?_⟩
    rw [w,pow_add]
    nlinarith

theorem pooled {S : Finset ℕ} (hn : 0<n.size) (a : ∀ h ∈ S, Offered n h) :
    width n S ≤ 4*n.size^2 := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [width];nlinarith
  obtain ⟨v,hv,mx⟩ := Finset.exists_max_image S (OrbitEnd.weight n) ne
  obtain ⟨_,⟨i,hi⟩,bound⟩ := offered (a v hv)
  refine le_trans (Nat.le_of_dvd (show 0<OrbitEnd.weight n v by rw [hi];positivity) (Finset.lcm_dvd ?_)) bound
  intro u hu
  obtain ⟨j,hj⟩ := (offered (a u hu)).2.1
  have le := mx u hu
  rw [hj,hi] at le ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

theorem tooSmall {S : Finset ℕ} {r : ℕ} (m : ℕ) (hn : 18≤n.size)
    (hr : r≤n.size) (a : ∀ h ∈ S, Offered n h) :
    check m r n (width n S)=false := by
  have b := ShortOrder.Triples.fourth (show 17 ≤ n.size-1 by omega)
  rw [Nat.sub_add_cancel (by omega)] at b
  have lo := b.trans (Nat.lt_size.mp (by omega : n.size-1 < n.size))
  have hi := Nat.mul_le_mul (Nat.add_le_add_right hr 1) (pooled (by omega) a)
  have bad : ¬n+1<(r+1)*width n S+4 := by
    nlinarith [Nat.mul_le_mul_right (n.size^3) hn,Nat.mul_le_mul_right (n.size^2) hn]
  simp [check,bad]

theorem delivered (hn : 5<n) (pos : 0<s) (yes : hit n s=true) :
    Local n (modulus n s) := (offered (source hn pos yes)).1

theorem extra {U V : Finset ℕ} {r m : ℕ} (hn : 0<n.size) (a : ∀ h ∈ U, Offered n h)
    (pass : check m r n (width n (U ∪ V))=true) :
    n+1 < (r+1)*(4*n.size^2*width n V)+4 := by
  have hi := (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1).2.2
  rw [combine] at hi
  have bound : Nat.lcm (width n U) (width n V) ≤ width n U * width n V := by
    rcases Nat.eq_zero_or_pos (width n U) with z|l
    · simp [z]
    rcases Nat.eq_zero_or_pos (width n V) with z|k
    · simp [z]
    exact Nat.lcm_le_mul l k
  exact hi.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (bound.trans (Nat.mul_le_mul_right _ (pooled hn a)))) _)

open EF.Criterion.MulDigit EF.Criterion.Sweep Replay in
theorem interface {S : Type} (e : Lane 16384 ≃ Column (EF.Criterion.MulDigit.width 16384))
    (go : Bool → Bool → S) (P : S → Cmd S)
    (hb : 131072≤n.size) (odd : n%2=1) :
    ∃ s, 0<s ∧ Cross n s ∧ 49*total 16384 n s ≤ n.size^2 ∧
      (hit n s=true → Local n (modulus n s)) ∧
      ∀ tree, Runs P (go (mode n) (hit n s)) [] (output e n s) (List.replicate s true) tree →
        Runs (panel e go P) (.inl false) n.bits [] [] (timed (total 16384 n s) tree) := by
  have hn : 5<n := by
    by_contra! bad
    have hs := Nat.size_le_size bad
    have : Nat.size 5=3 := by decide
    omega
  obtain ⟨s,pos,cross⟩ := start hn
  exact ⟨s,pos,cross,(complete go P (e:=e) (tree:=.halt false) hb odd pos cross).1,
    delivered hn pos,fun tree => (complete go P (e:=e) (tree:=tree) hb odd pos cross).2⟩

theorem composite_hit : Cross 527 2 ∧ hit 527 2=true ∧ Local 527 16 ∧ ¬Nat.Prime 527 := by
  refine ⟨⟨?_,by decide⟩,by decide,delivered (s:=2) (by decide) (by decide) (by decide),?_⟩
  · intro i hi
    interval_cases i <;> decide
  · intro hp
    have h := hp.eq_one_or_self_of_dvd 17 (by decide)
    omega

end BitRace.Tower
