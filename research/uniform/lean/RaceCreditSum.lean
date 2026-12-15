import RaceCreditPacket

/-! 升序是防止重复计数的一种充分条件。证明中的积不进入判定程序。 -/
namespace BitRace.OrbitEnd.Credit

def Ordered (L : List Packet) := L.Pairwise fun a b => a.h < b.h
def Good (n d : ℕ) (L : List Packet) := Ordered L ∧ ∀ a ∈ L, Packet.Valid n d a
def total (L : List Packet) := (L.map Packet.points).sum

variable {n d t : ℕ} {L : List Packet}

theorem independent {a : ℕ} (l : List ℕ) (h : ∀ b ∈ l, a.Coprime b) :
    a.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem product (hl : Good n d L) (hn : 2≤n)
    (hit : ∀ h, Eligible n d h → weight (n^d) h ∣ t) :
    2^total L ≤ (L.map Packet.unit).prod ∧ (L.map Packet.unit).prod ∣ t := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp hl.1
    have ha := hl.2 a List.mem_cons_self
    have ht : Good n d L := ⟨tail,fun b hb => hl.2 _ (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨hs,hp⟩ := ih ht
    have hd := (Packet.divides ha hn).trans (hit a.h ha.2.1)
    have cp : a.unit.Coprime (L.map Packet.unit).prod := by
      apply independent
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact Packet.separate ha (ht.2 b hb) (before b hb).ne
    change 2^(a.points+total L) ≤ a.unit*(L.map Packet.unit).prod ∧
      a.unit*(L.map Packet.unit).prod ∣ t
    rw [pow_add]
    exact ⟨Nat.mul_le_mul (Packet.lower ha.1.pos) hs,cp.mul_dvd_of_dvd_of_dvd hd hp⟩

theorem enough (two : 2≤n) (hd : 0<d) (hl : Good n d L)
    (size : n.size*d≤total L) : n.Prime := by
  by_contra bad
  obtain ⟨t,ht,lt,all⟩ := witness two hd bad
  obtain ⟨hs,hp⟩ := product hl two all
  apply lt.not_ge
  calc
    n^d ≤ (2^n.size)^d := Nat.pow_le_pow_left (Nat.lt_size_self n).le _
    _ = 2^(n.size*d) := (pow_mul _ _ _).symm
    _ ≤ 2^total L := Nat.pow_le_pow_right (by decide) size
    _ ≤ _ := hs.trans (Nat.le_of_dvd ht hp)

theorem batch (A B : List Packet) :
    total (A++B)=total A+total B ∧
    (Good n d (A++B) ↔ Good n d A ∧ Good n d B ∧ ∀ a ∈ A, ∀ b ∈ B, a.h<b.h) := by
  simp only [total,List.map_append,List.sum_append,Good,Ordered,List.pairwise_append,
    List.mem_append,or_imp,forall_and]
  tauto

theorem prefixSafe {A B : List Packet} (two : 2≤n) (hd : 0<d)
    (hl : Good n d (A++B)) (size : n.size*d≤total A) : n.Prime :=
  enough two hd (((batch A B).2.mp hl).1) size

end BitRace.OrbitEnd.Credit
