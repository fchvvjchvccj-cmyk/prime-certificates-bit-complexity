import FactorCredit

/-! 用一个已知素因子给所有可能的模数建立有限候选表。允许表中多列无效项。 -/
namespace BitRace.OrbitEnd.Credit.High

variable {n p d h : ℕ} {L : List Packet} {a : Packet} {U : List ℕ}

def pool (n p d : ℕ) := Nat.gcd (n^(2*d)-1) (p^(2*d)-1)

def orbit (n p d h : ℕ) : Bool :=
  (List.range (2*d)).any fun i => decide (p % h = (n%h)^i % h)

def best (n d h : ℕ) : Packet := ⟨h, decide ((n%h)^d % h = 1%h)⟩

def maxAt (n p d h : ℕ) := if orbit n p d h then (best n d h).points else 0

def ceiling (n p d : ℕ) (U : List ℕ) := (U.map (maxAt n p d)).sum

theorem support (hn : 1 ≤ n) (hd : 0 < d) (hp : p.Prime) (dv : p ∣ n)
    (ha : Packet.Valid n d a) :
    a.h ∣ pool n p d ∧ orbit n p d a.h = true := by
  obtain ⟨i,lt,x⟩ := ha.2.1.1.2.2 p hp dv
  have e := ha.2.1.2
  have step : orderOf (n:ZMod a.h) ∣ 2*d := by
    rw [orderOf_dvd_iff_pow_eq_one]
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at e
  refine ⟨Nat.dvd_gcd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hn)).mp e.symm)
    (fromPower hp x e),List.any_eq_true.mpr ⟨i,List.mem_range.mpr
      (lt.trans_le (Nat.le_of_dvd (by omega) step)),decide_eq_true ?_⟩⟩
  exact x.trans ((Nat.mod_modEq _ _).pow i).symm

theorem maximal (ha : Packet.Valid n d a) : a.points ≤ (best n d a.h).points := by
  have t : a.twice=true → (best n d a.h).twice=true := by
    intro b
    exact decide_eq_true (((Nat.mod_modEq _ _).pow d).trans (ha.2.2 b))
  by_cases b : a.twice=true
  · have e : a=best n d a.h := by
      cases a
      simp only [best] at *
      simp [b,t b]
    exact le_of_eq (congrArg Packet.points e)
  · have f := Bool.eq_false_iff.mpr b
    refine le_trans ?_ (Packet.old (best n d a.h))
    simp only [Packet.points,Packet.bonus,Packet.bits,f,Bool.false_and,Bool.toNat_false,
      Bool.false_eq_true,↓reduceIte,add_zero,best]
    exact (show ∀ (q : Bool) (m : ℕ), m ≤ if q then 2*m else m by
      intro q m;cases q <;> simp; omega) _ _

theorem listed (pr : h.Prime) (dv : h ∣ U.prod) (all : ∀ u ∈ U, Nat.Prime u) : h ∈ U := by
  induction U with
  | nil => exact False.elim (pr.not_dvd_one dv)
  | cons u U ih =>
    rw [List.prod_cons] at dv
    rcases pr.dvd_mul.mp dv with g|g
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr (all u List.mem_cons_self)).mp g))
    exact List.mem_cons_of_mem _ (ih g fun x hx => all x (List.mem_cons_of_mem _ hx))

theorem withList (hn : 1 ≤ n) (hd : 0 < d) (hp : p.Prime) (dv : p ∣ n)
    (ok : Good n d L) (sub : L.map Packet.h ⊆ U) : total L ≤ ceiling n p d U := by
  have nodup : (L.map Packet.h).Nodup :=
    List.pairwise_map.mpr (ok.1.imp fun lt => ne_of_lt lt)
  have low : total L ≤ ceiling n p d (L.map Packet.h) := by
    rw [ceiling,List.map_map]
    apply List.sum_le_sum
    intro v m
    simp only [Function.comp_apply,maxAt,(support hn hd hp dv (ok.2 v m)).2,↓reduceIte]
    exact maximal (ok.2 v m)
  obtain ⟨V,perm,part⟩ := nodup.subperm sub
  unfold ceiling at *
  rw [←(perm.map (maxAt n p d)).sum_eq] at low
  exact low.trans ((part.map _).sum_le_sum fun _ _ => Nat.zero_le _)

theorem subset {k : ℕ} (hn : 1 ≤ n) (hd : 0 < d) (hp : p.Prime) (dv : p ∣ n)
    (all : ∀ u ∈ U, Nat.Prime u) (cover : pool n p d ∣ U.prod^k)
    (ok : Good n d L) : L.map Packet.h ⊆ U := by
  intro h mem
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  have pr := (ok.2 v m).1
  exact listed pr (pr.dvd_of_dvd_pow ((support hn hd hp dv (ok.2 v m)).1.trans cover)) all

theorem bound {k : ℕ} (hn : 1 ≤ n) (hd : 0 < d) (hp : p.Prime) (dv : p ∣ n)
    (all : ∀ u ∈ U, Nat.Prime u) (cover : pool n p d ∣ U.prod^k)
    (ok : Good n d L) : total L ≤ ceiling n p d U := by
  exact withList hn hd hp dv ok (subset hn hd hp dv all cover ok)

end BitRace.OrbitEnd.Credit.High
