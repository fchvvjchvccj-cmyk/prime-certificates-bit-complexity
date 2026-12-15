import BitRace.Replay.HalfBridge
import BitRace.Replay.HalfThird

/-! A strict reduction in the maximum coefficient bit width,
with the same number of distinct shifts as before. -/
namespace BitRace.PowerClass.Shift.Short
open Finset
variable {n h b L r : ℕ} [Fact h.Prime]

theorem binary (G : Type) [CommGroup G] [Finite G] [IsCyclic G] (pos : 0 < r)
    (m : Nat.card G=2^r) : ∃ a : G, orderOf a = 2 ∧ Hits {a} := by
  classical
  have d : 2 ∣ Nat.card G := by rw [m];exact dvd_pow_self _ pos.ne'
  obtain ⟨a,ord⟩ := exists_prime_orderOf_dvd_card' (G:=G) 2 d
  have hits : Hits {a} := by
    intro x hx
    obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
    have q2 : q ∣ 2 := pr.dvd_of_dvd_pow (show q ∣ 2^r by
      rw [← m]
      exact dv.trans (orderOf_dvd_natCard x))
    have eq := ((Nat.dvd_prime Nat.prime_two).mp q2).resolve_left pr.ne_one
    obtain ⟨i,hi,yes⟩ := same_cycle (x:=x) (y:=a) (by rw [ord,← eq];exact dv)
    exact ⟨i,hi,mem_singleton.mpr yes⟩
  exact ⟨a,ord,hits⟩

theorem half (hp : n.Prime) (cp : n.Coprime h) (pos : 0 < r)
    (idx : Lower.index n h = 2^r) :
    Slim cp ((n.size+1)/2) 1 := by
  classical
  let G := Classes cp
  let : IsCyclic G :=
    isCyclic_of_surjective (proj cp) (QuotientGroup.mk'_surjective (subgroup cp))
  have m : Nat.card G=2^r := (size cp).trans idx
  obtain ⟨a,ord,hits⟩ := binary G pos m
  obtain ⟨T,sz,good⟩ := paired ord
  have apart : Apart {a} T := by
    intro y hy x
    rw [mem_singleton.mp hy]
    exact good x
  have short : n.sqrt+1 ≤ 2^((n.size+1)/2) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt.mpr
    rw [← pow_add]
    exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Slim.make cp hp {a} T hits apart (card_singleton _).le
    (volume (n:=n) sz) (Nat.sqrt_lt_self hp.one_lt) short

theorem general (hp : n.Prime) (cp : n.Coprime h) (big : 3 ≤ n.size) :
    Slim cp ((2*n.size+2)/3) (Lower.index n h).primeFactors.card := by
  let : IsCyclic (Classes cp) :=
    isCyclic_of_surjective (proj cp) (QuotientGroup.mk'_surjective (subgroup cp))
  obtain ⟨D,T,hit,pairs,card,sz⟩ := third (Classes cp)
  rw [size cp] at card
  exact Slim.make cp hp D T hit pairs card (two_thirds big Nat.card_pos sz)
    (Nat.lt_size.mp (by omega : (2*n.size+2)/3 < n.size)) le_rfl

theorem Slim.open_packet (cp : n.Coprime h) (v : Slim cp b L) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧ A.card ≤ L := by
  obtain ⟨D,w,cap,_,ban,ok⟩ := v
  exact ⟨_,_,ban,ok,card_image_le.trans cap⟩

end BitRace.PowerClass.Shift.Short
