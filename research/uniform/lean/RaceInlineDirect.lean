import RaceInlineDetect

/-! 在顶层等式和互素条件下，双侧乘积要么为零，要么在某个素因子上非零。
    归约时不必先平方，也不必提供模逆。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace

variable {n F H x a : ℕ} {U L : List ℕ}

theorem listNe {A B : Type} [CommRing A] [Field B] (f : A →+* B) (g : ℕ → A)
    (h : ∀ u ∈ U, f (g u)≠0) : f (U.map g).prod≠0 := by
  induction U with
  | nil => simp
  | cons u U ih =>
    rw [List.map_cons,List.prod_cons,map_mul]
    exact mul_ne_zero (h _ List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem visible (pos : 0<n) (cf : F.Coprime n) (ch : H.Coprime n)
    (uf : U.prod=F) (lh : L.prod=H) (top : (x:ZMod n)^F=1) (eq : (pair (a:ZMod n) H).1=2)
    (ne : mask n F x H a U L≠0) :
    ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n, ZMod.castHom dv (ZMod p) (mask n F x H a U L)≠0 := by
  obtain ⟨p,hp,dv,supp⟩ := detect pos ne
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,dv,?_⟩
  rw [mask,map_mul]
  apply mul_ne_zero
  · apply listNe
    intro u mem
    have du : u ∣ F := by rw [←uf];exact List.dvd_prod (List.mem_dedup.mp mem)
    exact leftPass hp supp cf top du (dvd_mul_of_dvd_left (List.dvd_prod (List.mem_map_of_mem mem)) _)
  · apply listNe
    intro u mem
    have du : u ∣ H := by rw [←lh];exact List.dvd_prod (List.mem_dedup.mp mem)
    exact rightPass hp supp ch eq du (dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem mem)) _)

theorem noSquares (two : 2≤n) (d : F ∣ n-1) (h : H ∣ n+1)
    (uf : U.prod=F) (lh : L.prod=H) (top : (x:ZMod n)^F=1) (eq : (pair (a:ZMod n) H).1=2)
    (k : ℕ) : squares (mask n F x H a U L) k≠0 ↔ mask n F x H a U L≠0 := by
  rw [squaresEq]
  constructor
  · intro ne z
    exact ne (by rw [z,zero_pow (by positivity : 2^k≠0)])
  intro ne
  have cf : F.Coprime n := ((Nat.coprime_self_sub_left (by omega : 1≤n)).mpr
    (Nat.coprime_one_left n)).of_dvd_left d
  have ch : H.Coprime n := ((Nat.coprime_self_add_right.mpr
    (Nat.coprime_one_right n)).of_dvd_right h).symm
  obtain ⟨p,hp,dv,hit⟩ := visible (by omega) cf ch uf lh top eq ne
  let : Fact p.Prime := ⟨hp⟩
  intro bad
  exact pow_ne_zero (2^k) hit (by rw [←map_pow,bad,map_zero])

end BitRace.OrbitEnd.Inline
