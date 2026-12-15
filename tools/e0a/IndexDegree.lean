import IndexBill

/-! 直接取多次分解的次数公因子条件。无需假定每个分解都已单独通过。 -/
namespace BitRace.OrbitEnd.Credit.Index

variable {n d h m r : ℕ} {L : List Packet}

def Degrees (n h : ℕ) {m : ℕ} (k : Fin m → ℕ) :=
  Nat.gcd (Finset.univ.gcd k) h.totient ∣ orderOf (n:ZMod h)

def Common (h r : ℕ) {m : ℕ} (k : Fin m → ℕ) := ∀ i, h-1 ∣ r*k i

theorem scaled (ph : h.Prime) {k : Fin m → ℕ}
    (ok : Degrees n h k) (com : Common h r k) : h-1 ∣ r*orderOf (n:ZMod h) := by
  have a : h-1 ∣ Finset.univ.gcd (fun i => r*k i) := Finset.dvd_gcd (fun i _ => com i)
  rw [Finset.gcd_mul_left,normalize_eq] at a
  refine dvd_trans ?_ (Nat.mul_dvd_mul_left r ok)
  rw [Nat.totient_prime ph,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd a (Nat.dvd_mul_left _ _)

theorem bounded {k : Fin m → ℕ} (ph : h.Prime) (cp : n.Coprime h)
    (ok : Degrees n h k) (com : Common h r k) (hr : 0<r) : Limited n r h :=
  Nat.le_of_dvd (Nat.mul_pos hr (OrbitEnd.live ph.one_lt cp)) (scaled ph ok com)

theorem required (hb : 16≤n.size) (hd : 0<d) (valid : Good n d L)
    (need : n.size*d≤total L) :
    ∃ a ∈ L, ¬Affordable n.size a.h ∧ (n.size-4)/6+2≤a.h ∧
      ∀ m (k : Fin m → ℕ), Degrees n a.h k → ∀ r, 0<r → Common a.h r k →
        (n.size-4)/6 < r := by
  obtain ⟨a,ha,hi,wide,slow⟩ := missing hb hd valid need
  have v := valid.2 a ha
  refine ⟨a,ha,slow,wide,?_⟩
  intro m k ok r hr com
  have low := bounded v.1 v.2.1.1.2.1 ok com hr
  exact lt_of_not_ge fun small => hi.not_ge (low.trans (Nat.mul_le_mul_right _ small))

theorem concrete (hb : n.size=131072) (hd : 0<d) (valid : Good n d L)
    (need : n.size*d≤total L) :
    ∃ a ∈ L, ¬Affordable n.size a.h ∧ 21846≤a.h ∧
      ∀ m (k : Fin m → ℕ), Degrees n a.h k → ∀ r, 0<r → Common a.h r k → 21845≤r := by
  obtain ⟨a,ha,f,g,w⟩ := required (by omega) hd valid need
  rw [hb] at g w
  exact ⟨a,ha,f,g,w⟩

end BitRace.OrbitEnd.Credit.Index
