import BitRace.Replay.AtomPlan

/-! Retain just a quota of prime positions in the shared chart.
The existence proof is not used as a source of free coordinates. -/
namespace BitRace.ShortSeeds.Atoms
open BitRace.Relations Finset EF.Criterion.Smooth
variable {n F H k : ℕ}

def need (n F : ℕ) (l : ℕ → ℕ) (S : Finset ℕ) :=
  insert (n-1) (F.primeFactors.image (fun r => (n-1)/r) ∪ S.image l)

theorem plan (hp : n.Prime) (hb : 131072 ≤ n.size)
    (fac : F ∣ n-1) (size : n ≤ F^4)
    (hh : H = cutoff n.size) (hk : k = slots n H) :
    ∃ P : Plan, P.accepts n F H k ∧ P.atoms.card = quota n.size k ∧
      P.nodes.card ≤ 6+(F.primeFactors.card+quota n.size k+1)*((n.size+1)*5) := by
  classical
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨S,sub,num,suit,room⟩ := chosen hp.two_le hb hh hk
  obtain ⟨g,ord,nz,get⟩ := Shared.uniform hp hb
  have eq : g^(n-1) = 1 := by rw [← ord,pow_orderOf_eq_one]
  choose! l data using get
  have inside : S ⊆ Shared.seeds n := by rw [hh] at sub;exact sub
  let D := need n F l S
  have goals : D ⊆ Shared.goals n F l := by
    apply insert_subset_insert
    exact union_subset_union (Subset.refl _) (image_mono l inside)
  have short : Shared.Short n l := fun _ h => ⟨(data _ h).1,(data _ h).2.1⟩
  have sz (t) (h : t ∈ D) := Shared.bound short t (goals h)
  let R := insert 0 (Relations.pool n.size D)
  let P : Plan := ⟨R,fun t => if t = 2 then 1 else Relations.left t,
    fun t => (g^t).val,S,l,fun _ => 0⟩
  have mem (t) (h : t ∈ D) : t ∈ R := mem_insert_of_mem (target_mem _ h)
  have count : R.card ≤ 6+(F.primeFactors.card+quota n.size k+1)*((n.size+1)*5) := by
    have dn : D.card ≤ F.primeFactors.card+quota n.size k+1 := by
      rw [← num]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
    have lim := Nat.mul_le_mul_right ((n.size+1)*5) dn
    exact (card_insert_le _ _).trans (by have := pool_bound n.size D;omega)
  refine ⟨P,⟨hp.two_le,size,fac,mem _ (mem_insert_self _ _),?_,?_,?_,?_,suit,room⟩,num,count⟩
  · exact show (g^(n-1)).val = 1 by rw [eq,ZMod.val_one]
  · refine ⟨show (g^0).val = 1 by rw [pow_zero,ZMod.val_one],?_⟩
    intro t ht high
    have parent : P.parent t ∈ R ∧ t-P.parent t ∈ R ∧ 0 < P.parent t ∧ P.parent t < t := by
      by_cases two : t = 2
      · subst t
        have m : 1 ∈ R := mem_insert_of_mem (small_mem _ _ (by decide) (by decide))
        exact ⟨m,m,show 0 < (1:ℕ) by decide,show (1:ℕ) < 2 by decide⟩
      have orig := (mem_insert.mp (show t ∈ R from ht)).resolve_left (by omega)
      obtain ⟨a,b⟩ := closed sz orig (by omega)
      obtain ⟨p,q,r,_⟩ := parts (show 3 ≤ t by omega)
      have index : P.parent t = Relations.left t := by simp [P,two]
      rw [index]
      exact ⟨mem_insert_of_mem a,mem_insert_of_mem b,p,q.trans r⟩
    obtain ⟨a,b,u,v⟩ := parent
    refine ⟨a,b,u,v,?_⟩
    change (g^(P.parent t)).val*(g^(t-P.parent t)).val ≡ (g^t).val [MOD n]
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← pow_add,Nat.add_sub_of_le v.le]
  · intro t ht
    have h : t ∈ S := ht
    have slot : l t ∈ D := mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))
    refine ⟨mem _ slot,mem_insert_self _ _,?_⟩
    have lt := (mem_pool.mp (inside h)).2.trans_lt (Fourth.small hb)
    change (g^l t).val ≡ t*(g^0).val [MOD n]
    rw [(data t (inside h)).2.2,ZMod.val_natCast_of_lt lt,pow_zero,ZMod.val_one,mul_one]
  · intro r hr
    have slot : (n-1)/r ∈ D := mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,hr,rfl⟩))
    refine ⟨mem _ slot,?_⟩
    have pos : 0 < n-1 := by have := hp.one_lt;omega
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    have gp : 0 < (g^((n-1)/r)).val :=
      Nat.pos_of_ne_zero fun z => pow_ne_zero _ nz ((ZMod.val_eq_zero _).mp z)
    change n.Coprime ((g^((n-1)/r)).val-1)
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,Nat.cast_sub gp,Nat.cast_one,
      ZMod.natCast_zmod_val,sub_eq_zero,← orderOf_dvd_iff_pow_eq_one,ord]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd pos (dv.trans fac)) pr.pos)
      (Nat.div_lt_self pos pr.one_lt)

end BitRace.ShortSeeds.Atoms



namespace BitRace.ShortSeeds.Atoms
open BitRace.Dispatch BitRace.Octant

def Found (n : ℕ) :=
  (∃ (F H k : ℕ) (P : Plan), P.accepts n F H k) ∨
  (∃ (m F H k : ℕ) (x : Option (Fin m) → ℕ) (E : Fin m → Offset.Ratio.Row (Fin m))
    (i j : Fin m) (S : Finset ℕ) (l : Links (Fin m)), check n F H k x E i j S l = true)

theorem exactness {n : ℕ} (hb : 131072 ≤ n.size) : n.Prime ↔ Found n := by
  constructor
  · intro hp
    have size : n ≤ (n-1)^4 := by
      have two : 2 ≤ n-1 := by
        by_contra! no
        have : n.size ≤ 2 := Nat.size_le.mpr (by omega)
        omega
      have h := Nat.mul_le_mul_left (n-1) two
      rw [← pow_two] at h
      exact (show n ≤ (n-1)^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
    obtain ⟨P,ok,_⟩ := plan hp hb (dvd_refl _) size rfl rfl
    exact Or.inl ⟨_,_,_,P,ok⟩
  · rintro (⟨_,_,_,P,ok⟩|⟨_,_,_,_,_,_,_,_,_,_,ok⟩)
    · exact P.sound ok
    · exact checked ok

variable {S : Type} {K M : ℕ}
    {e : EF.Criterion.MulDigit.Lane K ≃ EF.Criterion.Sweep.Column (EF.Criterion.MulDigit.width K)}
    {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (Dispatch.high K n z → Found n → B.yes n z = true)

theorem bridge (large : 131072 ≤ M) (ok : Implements B) : Shared.Implements B := by
  intro n z hit picked
  have hb := large.trans hit.1
  rw [← Shared.found_iff hb,exactness hb]
  exact ok n z hit picked

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  Shared.frozen B large big (bridge B (by omega) ok) time e3

end BitRace.ShortSeeds.Atoms
