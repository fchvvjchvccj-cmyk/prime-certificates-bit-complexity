import BitRace.Replay.SignedBoot

/-! 二幂升阶、平移差值和重复因子在同一份可核对的乘积上工作。 -/

namespace BitRace.ShortOrder.Prefix.Shift

variable {n a q u s : ℕ} {v : Cursor} {c z : ZMod n}

def Own (n a : ℕ) (v : Cursor) (c : ZMod n) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ v.f → (a : ZMod n)^(v.e/q)-1 ∣ c

structure Good (n a : ℕ) (v : Cursor) (c : ZMod n) : Prop where
  exponent : v.e ∣ n-1
  divides : v.f ∣ v.e
  root : (a : ZMod n)^v.h = sign n v.neg
  own : Own n a v c

theorem Good.pay (g : Good n a v c) (hn : 1 < n) (ha : 0 < a)
    (big : Long n v.f) (ne : c ≠ 0) : n.Prime := by
  let : NeZero n := ⟨by omega⟩
  apply Zero.nonzero hn ha g.exponent g.divides big
    (EF.Criterion.power_one_iff.mp (total g.root)) _ (ZMod.val_lt c)
    (fun h => ne ((ZMod.val_eq_zero _).mp h))
  intro r hr dv D hd hit
  let φ := ZMod.castHom hd (ZMod D)
  have h := map_dvd φ (g.own r hr dv)
  rw [map_sub,map_pow,map_natCast,map_one] at h
  have eq : (a : ZMod D)^(v.e/r) = 1 := EF.Criterion.power_one_iff.mpr
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mpr hit).symm
  rw [eq,sub_self,zero_dvd_iff] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [← map_natCast φ,ZMod.natCast_zmod_val,h])

theorem boot_good (odd : Odd n) (eq : u*2^s = n-1) (ok : boot n a u s = some v) :
    Good n a v 1 := by
  obtain ⟨rep,dv,plain,root⟩ := opened ok
  refine ⟨by rw [rep,← eq,mul_comm u]; exact Nat.mul_dvd_mul_right dv _,
    by rw [rep]; exact dvd_mul_right _ _,root,?_⟩
  intro r hr hd
  have r2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    (hr.dvd_of_dvd_pow (hd.trans dv))
  have neg : v.neg = true := by
    by_contra! no
    rw [plain (by simpa using no)] at hd
    exact hr.not_dvd_one hd
  have unit : IsUnit ((2 : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr odd)
  have e : v.e = 2*v.h := by simp [Cursor.e,stride,neg]
  rw [r2,e,Nat.mul_div_cancel_left _ (by decide),root,sign,neg]
  have : (-1 : ZMod n)-1 = -(2 : ℕ) := by ring
  simpa only [ite_true,this] using (show -((2 : ℕ) : ZMod n) ∣ (1 : ZMod n) from unit.neg.dvd)

structure Move where
  q : ℕ
  j : ℕ
  b : ℕ

def Valid (v : Cursor) (m : Move) :=
  1 < m.q ∧ Odd m.q ∧ m.q ∣ v.h ∧ v.f*m.q ∣ v.e ∧ m.j.Coprime m.q

instance (v : Cursor) (m : Move) : Decidable (Valid v m) := by unfold Valid; infer_instance

def diff (n a : ℕ) (v : Cursor) (m : Move) : ZMod n :=
  (a : ZMod n)^(m.b+m.j*(v.h/m.q)) - sign n v.neg ^ m.j * (a : ZMod n)^m.b

def down (v : Cursor) (q : ℕ) : Cursor := { v with h := v.h/q }
def up (v : Cursor) (q : ℕ) : Cursor := { v with f := v.f*q }

variable {m : Move}

theorem vote (g : Good n a v c) (hn : 1 < n) (allow : Valid v m) :
    Same ((a : ZMod n)^(v.e/m.q)-1) (diff n a v m) := by
  have pos : 0 < v.e := Nat.pos_of_dvd_of_pos g.exponent (by omega)
  have unit := isUnit_of_dvd_unit (dvd_pow_self _ pos.ne')
    (show IsUnit ((a : ZMod n)^v.e) by rw [total g.root]; exact isUnit_one)
  obtain ⟨hi,odd,div,_,cop⟩ := allow
  refine shifted hi div cop ?_ ?_ ?_ unit ?_ _
  · cases v.neg
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr odd
  · cases v.neg <;> simp [sign,stride]
  · cases v.neg <;> simp [sign]
  · rw [g.root]
    cases v.neg <;> simp [sign,odd.neg_one_pow]

theorem Good.duplicate (g : Good n a v c) (hd : q ∣ v.f) (ok : v.f*q ∣ v.e) :
    Good n a (up v q) c := by
  refine ⟨g.exponent,ok,g.root,fun r hr h =>
    g.own r hr ((hr.dvd_mul.mp h).elim id (fun hv => hv.trans hd))⟩

theorem Good.keep (g : Good n a v c) (hp : q.Prime) (ok : v.f*q ∣ v.e)
    (d : (a : ZMod n)^(v.e/q)-1 ∣ z) : Good n a (up v q) (c*z) := by
  refine ⟨g.exponent,ok,g.root,?_⟩
  intro r hr h
  rcases hr.dvd_mul.mp h with h|h
  · exact (g.own r hr h).mul_right _
  · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
    exact d.mul_left _


theorem vote_root (g : Good n a v c) (hn : 1 < n) (allow : Valid v m) :
    (a : ZMod n)^(v.h/m.q) = sign n v.neg ↔ diff n a v m = 0 := by
  have pos : 0 < v.e := Nat.pos_of_dvd_of_pos g.exponent (by omega)
  have unit := isUnit_of_dvd_unit (dvd_pow_self _ pos.ne')
    (show IsUnit ((a : ZMod n)^v.e) by rw [total g.root]; exact isUnit_one)
  obtain ⟨hi,odd,div,_,cop⟩ := allow
  have eq : ((a : ZMod n)^(v.h/m.q))^m.q = sign n v.neg ^ m.q := by
    rw [← pow_mul,Nat.div_mul_cancel div,g.root]
    cases v.neg <;> simp [sign,odd.neg_one_pow]
  have same := difference hi cop eq (by cases v.neg <;> simp [sign])
  have pairs : Same ((a : ZMod n)^(v.h/m.q)-sign n v.neg) (diff n a v m) := by
    rw [diff,pow_add,mul_comm m.j,pow_mul,mul_comm (sign n v.neg ^ m.j),← mul_sub]
    exact same.trans ⟨dvd_mul_left _ _,(unit.pow m.b).mul_left_dvd.mpr (dvd_refl _)⟩
  rw [← sub_eq_zero,pairs.zero]

theorem down_eq (hd : q ∣ v.h) : (down v q).e * q = v.e := by
  change (stride v.neg * (v.h/q))*q = stride v.neg * v.h
  rw [mul_assoc,Nat.div_mul_cancel hd]

theorem Good.drop (g : Good n a v c) (hn : 1 < n)
    (ok : Valid v m) (yes : diff n a v m = 0) : Good n a (down v m.q) c := by
  have root := (vote_root g hn ok).mpr yes
  obtain ⟨hi,_,hd,hf,_⟩ := ok
  have e := down_eq hd
  have keep : v.f ∣ (down v m.q).e := by
    rw [← e] at hf
    exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < m.q)).mp hf
  refine ⟨(dvd_of_mul_right_eq _ e).trans g.exponent,keep,root,?_⟩
  intro r hr dv
  have sub : (down v m.q).e/r ∣ v.e/r := by
    rw [← e,mul_comm,Nat.mul_div_assoc m.q (dv.trans keep)]
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := sub
  apply dvd_trans _ (g.own r hr dv)
  rw [hk,pow_mul]
  simpa using sub_dvd_pow_sub_pow ((a : ZMod n)^((down v m.q).e/r)) 1 k

end BitRace.ShortOrder.Prefix.Shift
