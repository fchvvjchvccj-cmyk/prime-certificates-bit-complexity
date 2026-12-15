import RaceRatio

/-! 合数块计分不依赖分圆次数。对同一实际阶使用整个余量，而非逐块重复取整。 -/
namespace BitRace.Duo
open BitRace.CubicGate.Actual.Parts
variable {N E F n r C : ℕ}

theorem score (L : List Part) (pos : 0<N) (split : N=F*C) (fd : F ∣ E)
    (hd : E ∣ N) (take : mass L ∣ C) (ok : ∀ u ∈ L, Valid N E u) :
    F*gain L ≤ E := by
  have fp : 0<F := Nat.pos_of_mul_pos_right (split ▸ pos : 0<F*C)
  obtain ⟨k,hk⟩ := hd
  have kp := Nat.pos_of_mul_pos_left (hk ▸ pos : 0<E*k)
  obtain ⟨a,rfl⟩ := fd
  have ap : 0<a := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (hk ▸ pos : 0<F*a*k))
  have eq : C=a*k := by
    apply Nat.eq_of_mul_eq_mul_left fp
    rw [← split,hk,mul_assoc]
  rw [eq] at take
  apply Nat.mul_le_mul_left
  refine le_trans (lower L ?_) (Nat.le_of_dvd ap (divide L kp take))
  intro u h
  obtain ⟨up,miss,b⟩ := ok u h
  refine ⟨up,?_,b⟩
  intro dv
  apply miss
  exact Nat.dvd_div_of_mul_dvd (by rw [hk,mul_comm u.size];exact Nat.mul_dvd_mul_left _ dv)

theorem copies (u : Part) (t : ℕ) (pos : 0<N) (split : N=F*C) (fd : F ∣ E)
    (hd : E ∣ N) (take : u.size^t ∣ C) (ok : Valid N E u) :
    F*u.bound^t ≤ E := by
  simpa [gain] using score (List.replicate t u) pos split fd hd
    (by simpa [mass] using take) (by
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact ok)

theorem orient (big : 1<n) (pr : r.Prime) (dv : r ∣ n)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E]) (per : n^2 ≡ 1 [MOD E])
    (bad : ¬n.Prime) :
    ∃ x y : ℕ, 1<x ∧ 1<y ∧ n=x*y ∧ x ≡ 1 [MOD E] ∧ y ≡ n [MOD E] := by
  have u := pr.one_lt
  have lt : r<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv) (fun h => bad (h ▸ pr))
  obtain ⟨y,eq⟩ := dv
  have v : 1<y := by by_contra! h; nlinarith
  rcases dir with a|a
  · refine ⟨r,y,u,v,eq,a,?_⟩
    simpa only [one_mul,←eq] using (a.mul_right y).symm
  · have b : n*y ≡ n [MOD E] := (a.mul_right y).symm.trans (eq ▸ Nat.ModEq.refl _)
    have c := b.mul_left n
    rw [←mul_assoc,←sq] at c
    have m := (per.mul_right y).symm.trans (c.trans per)
    rw [one_mul] at m
    exact ⟨y,r,v,u,eq.trans (mul_comm ..),m,a⟩

theorem cube {D : ℕ} (big : 1<n) (pr : r.Prime) (dv : r ∣ n)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E]) (per : n^2 ≡ 1 [MOD E])
    (lo : D≤E) (cap : n^2<(D+1)^3) : n.Prime := by
  by_contra bad
  obtain ⟨x,y,hx,hy,eq,dx,dy⟩ := orient big pr dv dir per bad
  have a := Nat.le_of_dvd (show 0<x-1 by omega) ((Nat.modEq_iff_dvd' hx.le).mp dx.symm)
  have b : y^2 ≡ 1 [MOD E] := (dy.pow 2).trans per
  have h : 1<y^2 := by nlinarith
  have c := Nat.le_of_dvd (show 0<y^2-1 by omega) ((Nat.modEq_iff_dvd' h.le).mp b.symm)
  apply (not_le.mpr cap)
  rw [eq,mul_pow,pow_succ _ 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

theorem shared {ι : Type} (L : List ι) (f : ι → ZMod n)
    (stable : ∀ i ∈ L, f i ^2 ∣ f i) (ne : (L.map f).prod ≠ 0) (big : 1<n) :
    ∃ r, Nat.Prime r ∧ ∃ dv : r ∣ n, ∀ i ∈ L, ZMod.castHom dv (ZMod r) (f i) ≠ 0 := by
  let z := (L.map f).prod
  have h : z^2 ∣ z := by
    unfold z
    clear ne
    induction L with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons,List.prod_cons,mul_pow]
      exact mul_dvd_mul (stable i List.mem_cons_self) (ih fun a u => stable a (List.mem_cons_of_mem _ u))
  obtain ⟨a,ha⟩ := h
  let : NeZero n := ⟨by omega⟩
  let y := 1-z*a
  have ann : z*y=0 := by unfold y;linear_combination ha
  have g : y.val.gcd n ≠ 1 := by
    intro f'
    have u : IsUnit y := by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime y.val n).mpr f'
    exact ne (u.mul_right_cancel (by rw [zero_mul];exact ann))
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd g
  have dv := d.trans (Nat.gcd_dvd_right _ _)
  let : Fact q.Prime := ⟨pr⟩
  let b := ZMod.castHom dv (ZMod q)
  refine ⟨q,pr,dv,?_⟩
  intro i hi h0
  have zero : b y=0 := by
    have l := (ZMod.natCast_eq_zero_iff y.val q).mpr (d.trans (Nat.gcd_dvd_left _ _))
    rw [← ZMod.natCast_zmod_val y,map_natCast,l]
  have h1 : b z=0 := by
    obtain ⟨c,hc⟩ := List.dvd_prod (List.mem_map_of_mem (f:=f) hi)
    change b (f i) = 0 at h0
    unfold z
    rw [hc,map_mul,h0,zero_mul]
  simp [y,h1] at zero

end BitRace.Duo
