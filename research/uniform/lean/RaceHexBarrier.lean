import RaceHexProof

/-! 两侧都完整生成消去格时，单从第一分圆方向就得到联合高度障碍。 -/
namespace BitRace.Hex

theorem size {m h : ℕ} (a : V) (ne : ev 1 a≠0) (dv : (m:ℤ) ∣ ev 1 a)
    (bound : ∀ i, |a i|≤(h:ℤ)) : m≤6*h := by
  have p : (m:ℤ)≤|ev 1 a| := Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (ev 1 a) with g|g <;> rw [g] <;> simp [dv])
  simp only [ev,Nat.cast_one,one_pow,mul_one] at p
  have u := p.trans (Finset.abs_sum_le_sum_abs a Finset.univ)
  have v := u.trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => bound i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact_mod_cast v

theorem joint {n m l g v : ℕ} (a b : V) (eq : n-1=m*l)
    (x : ev 1 a≠0) (y : ev 1 b≠0) (d : (m:ℤ) ∣ ev 1 a) (e : (l:ℤ) ∣ ev 1 b)
    (r : ∀ i, |a i|≤((2^g:ℕ):ℤ)) (s : ∀ i, |b i|≤((2^v:ℕ):ℤ)) :
    n-1≤36*2^(g+v) := by
  rw [eq,pow_add]
  exact (Nat.mul_le_mul (size a x d r) (size b y e s)).trans_eq (by ring)

theorem excess {n g v G W c : ℕ} (big : 200≤n.size) (hc : 10*c≤n.size)
    (need : n-1≤36*2^(g+v))
    (gen : Fin g × Fin (2*n.size-c) ↪ Fin G) (ver : Fin v × Fin (2*n.size-c) ↪ Fin W)
    (hg : G≤CM.U n.size) (hv : W<CM.V n.size) : False := by
  have h := Coupled.layers (by omega : 2*c≤n.size) (by omega) (Coupled.paid gen ver hg hv)
  have a : 36*2^(g+v)≤2^(n.size-2) := by
    apply (Nat.mul_le_mul_right _ (by decide : 36≤2^6)).trans
    rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.lt_size.mp (by omega : n.size-1<n.size)
  have r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n.size-2)
  rw [show n.size-1=n.size-2+1 by omega,pow_succ] at p
  omega

theorem precision {d v w : ℕ} (bd : 524289≤d) (few : 16*v≤16*32768+6*d)
    (base : w≤v) : 2*w+30≤d := by omega

theorem fraction {p E : ℕ} (gt : 100000<p) (small : 1000*E≤p)
    (good : ℕ)
    (hit : 3*484*good+484*E≥(p-1)*294) :
    2*p<10*good := by omega

end BitRace.Hex
