import RaceTurnScan

/-! 成功时只输出 y。若命中点在已有 X_j 之后，可直接从 X_j 推进。 -/
namespace BitRace.PlusTrace.Turn.Order
open Solo

def recover {R : Type} [CommRing R] (q j k : ℕ) (v x : R) :=
  if k=0 then v else if k=j then x else if j<k then Strip.binary x (q^(k-j))
  else Strip.binary v (q^k)

theorem recover_eq {R : Type} [CommRing R] (q j k : ℕ) (v : R) :
    recover q j k v (v^(q^j))=v^(q^k) := by
  unfold recover
  split_ifs <;> first | subst k;simp | rw [Strip.binary_eq,←pow_mul,←pow_add,
    Nat.add_sub_of_le (by omega : j≤k)] | rw [Strip.binary_eq]

def make (n : ℕ) (c : Job) (D a : ℕ) : Option ℕ :=
  if hn : 0<n then
    letI : NeZero n := ⟨hn.ne'⟩
    if 0<a ∧ a<n ∧ Cover.rows c.H n=false then
      let v := Strip.binary (a:ZMod n) c.r
      let x := Strip.binary v (c.q^c.j)
      if x=1 then none else
        (scan c.q D c.s x).map fun k => (recover c.q c.j k v x).val
    else none
  else none

variable {n D a y : ℕ} {c : Job}

theorem same (hn : 0<n) : (make n c D a).isSome=Solo.test n c a := by
  let : NeZero n := ⟨hn.ne'⟩
  simp only [make,Solo.test,dite_eq_left hn,Strip.binary_eq,Job.E,pow_mul,Job.Q]
  split
  · split
    · rfl
    · rw [Option.isSome_map]
      exact Bool.eq_iff_iff.mpr (by rw [scan_hit,decide_eq_true_eq])
  · rfl

theorem parameters (h : Valid n c) : c.q<n ∧ c.j<n.size ∧ c.s≤n.size := by
  have hn := h.large
  have he := Nat.le_of_dvd (by omega : 0<n-1) h.divides
  have hq := h.prime.two_le
  have hl : c.q ≤ c.H := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hw := Nat.pow_le_pow_left hq (c.j+1)
  have hj := Nat.lt_size.mpr (show 2^(c.j+1)≤n from hw.trans (he.trans (by omega)))
  have ht := Nat.le_of_dvd (by omega : 0<n-1)
    (show c.q^c.s ∣ n-1 from by rw [h.split];exact dvd_mul_left _ _)
  have := Nat.lt_size.mpr (show 2^c.s≤n from (Nat.pow_le_pow_left hq _).trans (ht.trans (by omega)))
  omega

theorem verified (h : Valid n c) (hd : 0<D) (hs : D≤n.size)
    (hm : make n c D a=some y) : check n c.q c.j D y=true := by
  have hn := h.large
  have pos : 0<n := by omega
  have ht : Solo.test n c a=true := by rw [←same (D:=D) pos,hm];rfl
  have hp := Solo.sound h ht
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨_,_,hr,_,_⟩ := (Solo.spec pos).mp ht
  simp only [make,dite_eq_left pos,Strip.binary_eq] at hm
  split at hm
  next =>
    split at hm
    · contradiction
    next hnz =>
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨_,_,hn₁,hn₂⟩ := located hd h.pos hnz hk
      rw [recover_eq]
      let v := (a:ZMod n)^c.r
      let w := v^(c.q^k)
      have he : w^(c.q^c.j)=(v^(c.q^c.j))^(c.q^k) := by
        unfold w;rw [←pow_mul v,←pow_mul v _ (c.q^k),mul_comm (c.q^k)]
      have hz : 0<w.val := by
        apply Nat.pos_of_ne_zero
        rw [ZMod.val_ne_zero]
        intro heq
        change ((v^(c.q^c.j))^(c.q^k))^(c.q^D)=1 at hn₂
        rw [←he,heq,zero_pow (pow_ne_zero _ h.prime.ne_zero),
          zero_pow (pow_ne_zero _ h.prime.ne_zero)] at hn₂
        exact zero_ne_one hn₂
      obtain ⟨hq,hj,_⟩ := parameters h
      refine check_iff.mpr ⟨⟨hn,h.prime.one_lt,hq,hj,hd,hs,hz,ZMod.val_lt w⟩,
        ⟨h.divides,h.room⟩,h.prime,(Solo.spec pos).mpr ⟨hz,ZMod.val_lt w,hr,?_⟩⟩
      change ((w.val:ZMod n)^(1*c.q^c.j)≠1 ∧ ((w.val:ZMod n)^(1*c.q^c.j))^(c.q^D)=1)
      rw [ZMod.natCast_zmod_val,one_mul,he]
      exact ⟨hn₁,hn₂⟩
  · contradiction

end BitRace.PlusTrace.Turn.Order
