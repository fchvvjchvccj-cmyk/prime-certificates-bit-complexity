import tools.e3.QuartCut

/-! 双侧阶和公共三次方向。输入集合只收录同一路径确已约束的因子。 -/
namespace BitRace.Quart
open Finset
variable {F G H M n d L Q : ℕ}

def strip (F G : ℕ) := F / F.gcd G

theorem strip_dvd (hf : 0 < F) (h : F ∣ G*d) : strip F G ∣ d := by
  let z := F.gcd G
  have pos : 0 < z := Nat.gcd_pos_of_pos_left _ hf
  apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right F G),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left F G)]
  exact h

theorem phi_cop (hn : 1 ≤ n) (top : M ∣ n^2+n+1) (exc : ¬3 ∣ M) :
    M.Coprime (n-1) := by
  let z := M.gcd (n-1)
  have e : n ≡ 1 [MOD z] := ((Nat.modEq_iff_dvd' hn).mpr (Nat.gcd_dvd_right M _)).symm
  have dz : z ∣ 3 := (((e.pow 2).add e).add_right 1).dvd_iff dvd_rfl |>.mp
    ((Nat.gcd_dvd_left M _).trans top)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dz).resolve_right
    (fun eq => exc (eq ▸ (show z ∣ M from Nat.gcd_dvd_left _ _)))

theorem side_cop (hn : 1 ≤ n) (hh : H ∣ n+1) (odd : Odd H) : H.Coprime (n-1) := by
  let z := H.gcd (n-1)
  have e : n ≡ 1 [MOD z] := ((Nat.modEq_iff_dvd' hn).mpr (Nat.gcd_dvd_right H _)).symm
  have dz : z ∣ 2 := ((e.add_right 1).dvd_iff dvd_rfl).mp ((Nat.gcd_dvd_left H _).trans hh)
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr odd) dz (Nat.gcd_dvd_left _ _)

theorem cross (hh : H ∣ n+1) (top : M ∣ n^2+n+1) : H.Coprime M := by
  let z := H.gcd M
  have a : z ∣ n*(n+1) := dvd_mul_of_dvd_right ((Nat.gcd_dvd_left _ _).trans hh) _
  have b : z ∣ n*(n+1)+1 := by rw [mul_add,mul_one,← sq];exact (Nat.gcd_dvd_right _ _).trans top
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right a).mp b)

def Orbit (M n p : ℕ) := p ≡ 1 [MOD M] ∨ p ≡ n [MOD M] ∨ p ≡ n^2 [MOD M]

theorem directions {p : ℕ} (hp : 1 ≤ p) (kors : p-1 ∣ n-1)
    (co : M.Coprime (n-1)) (o : Orbit M n p) : p ≡ n [MOD M] ∨ p ≡ n^2 [MOD M] := by
  rcases o with h|h
  · have u := Nat.eq_one_of_dvd_coprimes co dvd_rfl (((Nat.modEq_iff_dvd' hp).mp h.symm).trans kors)
    left
    simp [u,Nat.ModEq,Nat.mod_one]
  exact h

theorem compress {S : Finset ℕ} {c t : ℕ} (hl : 0 < L) (dv : ∀ i ∈ S, i ∣ L)
    (cop : Q.Coprime L) (colour : ℕ → Bool)
    (same : ∀ i ∈ S, ∀ j ∈ S, colour i = colour j → i ≡ j [MOD Q])
    (hc : 0 < c) (ht : 1 ≤ t) (large : 2*(L.size*c)*t < S.card) :
    ∃ m, t < m ∧ (c*(c+1)*Q^2)^(m*(m-1)/2) < L^(m^2/4) := by
  let key := fun i : ℕ => (colour i, i.log2, c*i / 2^i.log2 - c)
  let T := (univ : Finset Bool) ×ˢ (range L.size ×ˢ range c)
  have bounds (i : ℕ) (hi : i ∈ S) :
      c ≤ c*i / 2^i.log2 ∧ c*i / 2^i.log2 < 2*c := by
    have a := Nat.pos_of_dvd_of_pos (dv i hi) hl
    constructor
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr
        (Nat.mul_le_mul_left _ (Nat.log2_self_le a.ne'))
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have z := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=i)) hc
    rw [pow_succ] at z
    nlinarith
  have maps (i : ℕ) (hi : i ∈ S) : key i ∈ T := by
    have a := Nat.pos_of_dvd_of_pos (dv i hi) hl
    have b := (Nat.log2_lt a.ne').mpr ((Nat.le_of_dvd hl (dv i hi)).trans_lt (Nat.lt_size_self L))
    have := bounds i hi
    simp only [key,T,mem_product,mem_univ,mem_range,true_and]
    exact ⟨b,by omega⟩
  have big : T.card*t < S.card := by simpa [T] using large
  obtain ⟨y,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  refine ⟨_,h,quarter hl (fun i hi => dv i (mem_filter.mp hi).1) cop (by omega) ?_ ?_⟩
  · intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨u,v⟩ := mem_filter.mp hj
    have eq := b.trans v.symm
    simp only [key,Prod.mk.injEq] at eq
    have l := bounds i a
    have r := bounds j u
    rw [← eq.2.1] at r
    have se := eq.2.2
    rw [← eq.2.1] at se
    have sm : c*j / 2^i.log2 < c*i / 2^i.log2 + 1 := by omega
    have x := (Nat.div_lt_iff_lt_mul (by positivity)).mp sm
    have z := Nat.log2_self_le (Nat.pos_of_dvd_of_pos (dv i a) hl).ne'
    nlinarith [Nat.div_mul_le_self (c*i) (2^i.log2)]
  · intro i hi j hj
    exact same i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (congrArg Prod.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

theorem joint {S : Finset ℕ} {c t : ℕ} (hn : 1 ≤ n) (hl : 0 < L) (hf : 0 < F)
    (hh : H ∣ n+1) (odd : Odd H) (top : M ∣ n^2+n+1) (exc : ¬3 ∣ M)
    (gl : G*L ∣ n-1) (dv : ∀ i ∈ S, i ∣ L)
    (first : ∀ i ∈ S, F ∣ G*i) (second : ∀ i ∈ S, H ∣ (1+G*i)+1)
    (third : ∀ i ∈ S, Orbit M n (1+G*i))
    (hc : 0 < c) (ht : 1 ≤ t) (large : 2*((L/strip F G).size*c)*t < S.card) :
    ∃ m, t < m ∧ (c*(c+1)*(H*M)^2)^(m*(m-1)/2) < (L/strip F G)^(m^2/4) := by
  let D := strip F G
  have digs : ∀ i ∈ S, D ∣ i := fun i hi => strip_dvd hf (first i hi)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have dl := (digs a ha).trans (dv a ha)
  have dp := Nat.pos_of_dvd_of_pos dl hl
  have cp := phi_cop hn top exc
  have co := ((side_cop hn hh odd).mul_left cp).of_dvd_right gl
  let T := S.image (fun i => i/D)
  have back (i : ℕ) (hi : i ∈ T) : D*i ∈ S := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rwa [Nat.mul_div_cancel' (digs j hj)]
  have dl' : D*(L/D)=L := Nat.mul_div_cancel' dl
  have p (i : ℕ) (hi : i ∈ T) : i ∣ L/D := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [dl']
    exact dv _ (back i hi)
  have sz : T.card=S.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    exact (Nat.mul_div_cancel' (digs i hi)).symm.trans
      ((congrArg (D*·) e).trans (Nat.mul_div_cancel' (digs j hj)))
  let z := fun i => 1+G*(D*i)
  let colour := fun i => decide (z i ≡ n [MOD M])
  have dir (i : ℕ) (hi : i ∈ T) : z i ≡ (if colour i then n else n^2) [MOD M] := by
    have k : z i-1 ∣ n-1 := by
      simp only [z,Nat.add_sub_cancel_left]
      exact (Nat.mul_dvd_mul_left G (dv _ (back i hi))).trans gl
    have h := directions (p:=z i) (by unfold z;omega) k cp (third _ (back i hi))
    simp only [colour,decide_eq_true_eq]
    split <;> tauto
  refine compress (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dl) hl) p
    (co.of_dvd_right ((Nat.div_dvd_of_dvd dl).trans (dvd_mul_left L G))) colour ?_ hc ht
    (by rw [sz];exact large)
  intro i hi j hj e
  have h : z i ≡ z j [MOD H*M] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (cross hh top)).mp
    constructor
    · apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      exact (Nat.modEq_zero_iff_dvd.mpr (second _ (back i hi))).trans
        (Nat.modEq_zero_iff_dvd.mpr (second _ (back j hj))).symm
    · have a := dir i hi
      rw [e] at a
      exact a.trans (dir j hj).symm
  have l := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) h
  exact Nat.ModEq.cancel_left_of_coprime (co.of_dvd_right (dl.trans (dvd_mul_left L G)))
    (Nat.ModEq.cancel_left_of_coprime (co.of_dvd_right (dvd_mul_right G L)) l)

end BitRace.Quart
