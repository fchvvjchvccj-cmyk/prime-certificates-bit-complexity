import RaceCreditSum

/-! 限制辅助模数的子群指数时，所有不同模数的总分有统一上界。 -/
namespace BitRace.OrbitEnd.Credit.Index

variable {n d h k A B J : ℕ} {L : List Packet} {a : Packet}

def Limited (n J h : ℕ) := h-1 ≤ J*orderOf (n:ZMod h)

theorem sizeOfPeriod (hd : 0<k) (limit : Limited n J h) (period : n^k ≡ 1 [MOD h]) :
    h ≤ J*k+1 := by
  have dv : orderOf (n:ZMod h) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one]
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at period
    exact period
  have := limit.trans (Nat.mul_le_mul_left J (Nat.le_of_dvd hd dv))
  omega

theorem contains (hp : h.Prime) (le : h≤A) : h ∣ primorial A :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),hp⟩)

def Fits (A B : ℕ) (a : Packet) := a.h≤A ∧ (a.twice=true → a.h≤B)

theorem divides (hp : a.h.Prime) (size : Fits A B a) :
    a.unit ∣ primorial A * primorial B := by
  have h := contains hp size.1
  unfold Packet.unit
  split
  next t => rw [sq];exact Nat.mul_dvd_mul h (contains hp (size.2 t))
  exact dvd_mul_of_dvd_left h _

theorem pool (valid : Good n d L) (size : ∀ a ∈ L, Fits A B a) :
    2^total L ≤ (L.map Packet.unit).prod ∧
      (L.map Packet.unit).prod ∣ primorial A * primorial B := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp valid.1
    have ha := valid.2 a List.mem_cons_self
    have ht : Good n d L := ⟨tail,fun x hx => valid.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨lo,div⟩ := ih ht (fun x hx => size x (List.mem_cons_of_mem _ hx))
    have cp : a.unit.Coprime (L.map Packet.unit).prod := by
      apply independent
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact Packet.separate ha (ht.2 b hb) (before b hb).ne
    change 2^(a.points+total L) ≤ a.unit*(L.map Packet.unit).prod ∧
      a.unit*(L.map Packet.unit).prod ∣ _
    rw [pow_add]
    exact ⟨Nat.mul_le_mul (Packet.lower ha.1.pos) lo,
      cp.mul_dvd_of_dvd_of_dvd (divides ha.1 (size a List.mem_cons_self)) div⟩

theorem cutoff (valid : Good n d L) (size : ∀ a ∈ L, Fits A B a)
    (ha : 0<A) (hb : 0<B) : total L < 2*(A+B) := by
  obtain ⟨lo,dv⟩ := pool valid size
  have hi := Nat.le_of_dvd (Nat.mul_pos (primorial_pos A) (primorial_pos B)) dv
  have t := (lo.trans hi).trans_lt (Nat.mul_lt_mul_of_lt_of_lt
    (primorial_lt_four_pow A ha.ne') (primorial_lt_four_pow B hb.ne'))
  rw [←pow_add,show (4:ℕ)=2^2 by decide,←pow_mul] at t
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp t

theorem capacity (hd : 0<d) (valid : Good n d L) (small : ∀ a ∈ L, Limited n J a.h) :
    total L ≤ 6*J*d+3 := by
  have fit : ∀ a ∈ L, Fits (J*(2*d)+1) (J*d+1) a := by
    intro a ha
    have w := valid.2 a ha
    exact ⟨sizeOfPeriod (by omega) (small a ha) w.2.1.2,
      fun t => sizeOfPeriod hd (small a ha) (w.2.2 t)⟩
  have b := cutoff valid fit (by omega) (by omega)
  rw [show 2*(J*(2*d)+1+(J*d+1))=6*J*d+4 by ring] at b
  omega

theorem forcesLarge (hd : 0<d) (valid : Good n d L) (big : 6*J+3<n.size)
    (need : n.size*d≤total L) :
    ∃ a ∈ L, J*orderOf (n:ZMod a.h) < a.h-1 := by
  by_contra! bad
  have bound := capacity (J:=J) hd valid bad
  have h := Nat.mul_lt_mul_of_pos_right big hd
  rw [add_mul] at h
  omega

theorem half (p : IsPrimitiveRoot (n:ZMod h) (h/2)) : Limited n 2 h := by
  rw [Limited,← p.eq_orderOf];omega

theorem full (p : IsPrimitiveRoot (n:ZMod h) (h-1)) : Limited n 2 h := by
  rw [Limited,← p.eq_orderOf];omega

end BitRace.OrbitEnd.Credit.Index
