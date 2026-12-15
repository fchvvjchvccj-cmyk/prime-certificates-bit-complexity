import RaceStepRescue

/-! 新选择器仍有无界的全宽回退族。对这族输入，新旧重放规范完全相同。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

theorem witness {p : ℕ} (hp : p.Prime) :
    ∃ a ∈ Icc 1 (2^width p), judge p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : p.size<36
  · have he : rescue p=none := by simp [rescue,not_le.mpr hb]
    simpa only [width,judge,he] using Fold.found hp
  by_contra! hh
  have hg : ((Icc 1 (2^width p)).filter fun a => judge p a=false) = Icc 1 (2^width p) :=
    filter_eq_self.mpr (by intro a ha;simpa using hh a ha)
  have ht := rate (by omega : 36≤p.size)
  rw [hg,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hs : 1<Solo.scale p := by unfold Solo.scale;omega
  exact (Nat.lt_irrefl _) ((Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<2^width p)).trans_le
    (ht.trans (by simp)))

set_option maxHeartbeats 800000 in
theorem remains (L : ℕ) : ∃ p : ℕ, L<p.size ∧ p.Prime ∧ 1024≤p.size ∧
    rescue p=none ∧ Solo.select p=none ∧ Fold.pick p=p.size-1 := by
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (2^(L+1024))
    (by decide : 24*1031^2≠0) (by decide : Nat.Coprime (1+4*1031^2) (24*1031^2))
  have hb := Nat.lt_size.mpr hp.le
  have h8 : p%8=5 := hm.of_dvd (by decide : 8 ∣ 24*1031^2)
  have h3 : p%3=2 := hm.of_dvd (by decide : 3 ∣ 24*1031^2)
  have hd : p ≡ 1 [MOD 1031^2] :=
    (hm.of_dvd (by decide : 1031^2 ∣ 24*1031^2)).trans (by decide)
  have hn := blocked ((Nat.modEq_iff_dvd' pr.one_lt.le).mp hd.symm)
  have hr : rescue p=none := by simp [rescue,show ¬p%4=3 by omega]
  have hs : Solo.select p=none := by
    have h₁ : Solo.admit p (Solo.dyadic p)=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have h := (Solo.admit_iff.mp hh).1.divides
      change 2^((p.size+2)/3-1+1) ∣ p-1 at h
      have he : 8 ∣ p-1 := (pow_dvd_pow 2 (show 3≤(p.size+2)/3-1+1 by omega)).trans h
      omega
    have h₂ : Solo.admit p (Solo.triadic p)=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have h := (Solo.admit_iff.mp hh).1.divides
      change 3^((2*p.size+8)/9-1+1) ∣ p-1 at h
      have he : 3 ∣ p-1 := (dvd_pow_self 3 (Nat.succ_ne_zero ((2*p.size+8)/9-1))).trans h
      omega
    have h₃ : Solo.admit p (Solo.head p)=false :=
      Bool.eq_false_iff.mpr (fun h => hn (Solo.admit_iff.mp h).1.prime)
    simp [Solo.select,h₁,h₂,h₃]
  exact ⟨p,by omega,pr,by omega,hr,hs,full (by omega) hs⟩

structure Uniform (p : ℕ) (t : Tree) : Prop where
  len : ∀ z, z ∈ t.leaves ↔ z.length=width p
  yes : ∀ z ∈ t.leaves, t.accept z=judge p (Duo.read z+1)

theorem original {p : ℕ} {t : Tree} (hr : rescue p=none) (spec : Uniform p t) :
    Fold.Uniform p t := by
  constructor
  · simpa only [width,hr] using spec.len
  · simpa only [judge,hr] using spec.yes

theorem still {S : Type} (P : Plan S) (spec : ∀ n, Uniform n (P.tree n))
    (store : ∀ n : ℕ, n.Prime → 1024≤n.size → rescue n=none → Solo.select n=none →
      ∃ l s, Nonempty (Stored P n l s)) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ rescue p=none ∧ width p=p.size-1 ∧
      (∃ z ∈ (P.tree p).good, CM.V p.size < (P.tree p).time z+1) ∧
      ¬(P.tree p).Pays p.size := by
  obtain ⟨p,hl,hp,hb,hr,he,hw⟩ := remains L
  obtain ⟨l,s,⟨H⟩⟩ := store p hp hb hr he
  exact ⟨p,hl,hp,hr,by simp [width,hr,hw],fail hp hb hw (original hr (spec p)) H⟩

end BitRace.PlusTrace.Step
