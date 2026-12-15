import IndexCredit
import RaceCreditLimit
import RaceStreamSupply

/-! 无需为不同调用划分不重叠时段。终检若仅靠有效包达标，至少有一项超出完整卷积的单次预算。 -/
namespace BitRace.OrbitEnd.Credit.Index

variable {n d b t J : ℕ} {L : List Packet} {a : Packet} {c : Call}

theorem slotFloor (f : c.Full b) : 48*b*c.packet.h ≤ c.bill := by
  obtain ⟨_,hn,hw⟩ := f
  calc
    _ = 4*(12*c.packet.h*b) := by ring
    _ ≤ (c.cols+2)*(12*c.packet.h*b) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := oneBill hw

theorem slotCap (hb : 0<b) (f : c.Full b) (fast : c.bill≤budget b) :
    75*c.packet.h ≤ b := by
  have low := (slotFloor f).trans fast
  unfold budget at low
  have hi := Nat.div_mul_le_self (16*b^2) 25
  apply Nat.le_of_mul_le_mul_left _ hb
  nlinarith only [low,hi]

def Affordable (b h : ℕ) :=
  ∃ c : Call, c.packet.h=h ∧ c.Full b ∧ c.bill≤budget b

theorem available (hb : 0<n.size) (ha : Packet.Valid n d a)
    (fast : Affordable n.size a.h) (wide : n.size/75≤J) :
    Limited n J a.h := by
  obtain ⟨c,eq,f,t⟩ := fast
  have low := slotCap hb f t
  rw [eq] at low
  have pos := OrbitEnd.live ha.2.1.1.1 ha.2.1.1.2.1
  exact (show a.h-1≤J by omega).trans (Nat.le_mul_of_pos_right _ pos)

theorem both (hb : 0<n.size) (hd : 0<d) (valid : Good n d L)
    (uses : ∀ a ∈ L, Limited n J a.h ∨ Affordable n.size a.h) :
    total L ≤ 6*max J (n.size/75)*d+3 := by
  apply capacity hd valid
  intro a ha
  rcases uses a ha with low|f
  · exact low.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  exact available hb (valid.2 a ha) f (le_max_right _ _)

theorem missing (hb : 16≤n.size) (hd : 0<d) (valid : Good n d L)
    (need : n.size*d ≤ total L) :
    ∃ a ∈ L, (n.size-4)/6*orderOf (n:ZMod a.h) < a.h-1 ∧
      (n.size-4)/6+2 ≤ a.h ∧ ¬Affordable n.size a.h := by
  obtain ⟨a,ha,gt⟩ := forcesLarge (J:=(n.size-4)/6) hd valid (by omega) need
  have u := valid.2 a ha
  have pos := OrbitEnd.live u.2.1.1.1 u.2.1.1.2.1
  have lo := Nat.le_mul_of_pos_right ((n.size-4)/6) pos
  exact ⟨a,ha,gt,by omega,fun fast => gt.not_ge (available (by omega) u fast (by omega))⟩

theorem remainder {extra : ℕ} (hb : 0<n.size) (hd : 0<d) (valid : Good n d L)
    (uses : ∀ a ∈ L, Limited n J a.h ∨ Affordable n.size a.h)
    (score : n.size*d ≤ total L+extra) :
    n.size*d ≤ 6*max J (n.size/75)*d+3+extra :=
  score.trans (Nat.add_le_add_right (both hb hd valid uses) _)

theorem mix (hb : 0<n.size) (hd : 0<d) (valid : Good n d L)
    (uses : ∀ a ∈ L, Limited n J a.h ∨ Affordable n.size a.h) :
    total L < 2*(max (J*(2*d)+1) (n.size/75) + max (J*d+1) (n.size/75)) := by
  refine cutoff valid ?_ (by omega) (by omega)
  intro a ha
  have w := valid.2 a ha
  rcases uses a ha with low|⟨c,eq,f,t⟩
  · exact ⟨(sizeOfPeriod (by omega) low w.2.1.2).trans (le_max_left _ _),
      fun u => (sizeOfPeriod hd low (w.2.2 u)).trans (le_max_left _ _)⟩
  have h := slotCap hb f t
  rw [eq] at h
  exact ⟨by omega,fun _ => by omega⟩

theorem sample (hb : n.size=131072) (valid : Good n 9 L)
    (uses : ∀ a ∈ L, Limited n 2 a.h ∨ Affordable n.size a.h) :
    total L < 6988 := by
  have u := mix (by omega) (by decide) valid uses
  rw [hb] at u
  exact u

end BitRace.OrbitEnd.Credit.Index
