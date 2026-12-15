import BitRace.Replay.DuoLocal

/-! 共用参数的双投影。将原来的末次最大公因数直接替换成乘积非零，
    两侧允许不同的网格大小。无需平方自由性，也无需额外的模平方。 -/

namespace BitRace.PlusTrace.Duo.Free

variable {n a i j : ℕ}

theorem sound (hn : 2<n) (odd : n%2=1)
    (room : n < 4*(side i ^ 2)^2*(side j ^ 2))
    (pow : (a:ZMod n)^(n-1)=1) (trace : (pair (a:ZMod n) (n+1)).1=2)
    (nz : packet (left (a:ZMod n)) i * packet (right (a:ZMod n)) j ≠ 0) : n.Prime := by
  by_contra composite
  obtain ⟨p,k,hp,hk,hd,live⟩ := component (by omega : 0<n) nz
  have pv : p ∣ p^k := dvd_pow_self _ hk.ne'
  have pn := pv.trans hd
  have hp₂ : 2<p := by
    have := hp.two_le
    by_contra! small
    rw [show p=2 by omega] at pn
    omega
  obtain ⟨q,fac⟩ := pn
  have hq : 1<q := by
    by_contra! lt
    have : n=p := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lt with h|h <;> rw [h] at fac <;> simp_all
    exact composite (this.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hd (ZMod (p^k))
  let g := (algebraMap (ZMod p) (Ext p)).comp (ZMod.castHom pv (ZMod p))
  let A := g (f (a:ZMod n))
  have u := local_cast hp g (CharP.cast_eq_zero _ p)
  have nzero : (n:Ext p)=0 := (CharP.cast_eq_zero_iff _ p n).mpr (dvd_of_mul_right_eq q fac.symm)
  have nm : ((n-1:ℕ):Ext p) ≠ 0 := by
    rw [Nat.cast_sub (by omega),nzero,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have np : ((n+1:ℕ):Ext p) ≠ 0 := by rw [Nat.cast_add,nzero,Nat.cast_one,zero_add];exact one_ne_zero
  have hf : A^p=A := by
    simp only [A,g,f,map_natCast]
    simpa only [map_natCast] using fixed (a:ZMod p)
  have hm : A^(n-1)=1 := by
    unfold A
    rw [← map_pow,← map_pow,pow,map_one,map_one]
  have hA : A≠0 := by
    intro he
    rw [he,zero_pow (by omega : n-1≠0)] at hm
    exact zero_ne_one hm
  have he : A^(p-1)=1 := by
    apply mul_right_cancel₀ hA
    rw [← pow_succ,Nat.sub_add_cancel hp.one_lt.le,hf,one_mul]
  obtain ⟨v,w,hw,hz⟩ := roots (two hp₂) A
  have ht : v^(n+1)=1 := by
    apply (trace_iff hw _).mp
    rw [hz]
    unfold A
    rw [← (pair_map g _ _).1,← (pair_map f _ _).1,trace,map_ofNat,map_ofNat]
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have dx := orderDiv (Nat.even_iff.mpr (by omega)) hm
  have dy := orderDiv (Nat.even_iff.mpr (by omega)) ht
  rw [map_mul] at live
  have hx := first_large u nm pow (left_ne_zero_of_mul live) (by
    have := Nat.pos_of_dvd_of_pos dx (by omega)
    change 0<orderOf (A^2)
    omega)
  have hy := second_large u np trace (right_ne_zero_of_mul live) hw hz (by
    have := Nat.pos_of_dvd_of_pos dy (by omega)
    omega)
  have side := sides hw (show (v+w)^p=v+w by rw [hz,hf])
  exact incompatible fac hp.one_lt hq room hx hy dx
    (orderDiv (Nat.even_iff.mpr (by omega)) he) dy
    (side.imp (fun h => orderDiv (Nat.even_iff.mpr (by omega)) h)
      (fun h => orderDiv (Nat.even_iff.mpr (by omega)) h))

def check (n a : ℕ) :=
  let x := (a:ZMod n)
  decide (2<n ∧ n%2=1 ∧ a<n ∧ EuclidStrip.binary x (n-1)=1 ∧ (pair x (n+1)).1=2 ∧
    bag x (height n.size) ≠ 0)

theorem check_eq (n a : ℕ) : check n a = Duo.check n a := by
  apply Bool.eq_iff_iff.mpr
  by_cases hn : 0<n
  · rw [check,decide_eq_true_eq,EuclidStrip.binary_eq,Duo.check_iff hn]
    have room : n < 4*(side (height n.size) ^ 2)^2*(side (height n.size) ^ 2) := by
      rw [mul_assoc,← pow_succ];exact fits n
    constructor
    · rintro ⟨lo,odd,lt,pow,trace,nz⟩
      have : Fact n.Prime := ⟨sound lo odd room pow trace nz⟩
      exact ⟨lo,odd,lt,pow,trace,IsUnit.mul_iff.mp (isUnit_iff_ne_zero.mpr nz)⟩
    · rintro ⟨lo,odd,lt,pow,trace,l,r⟩
      let : NeZero n := ⟨hn.ne'⟩
      have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
      exact ⟨lo,odd,lt,pow,trace,(l.mul r).ne_zero⟩
  · simp [check,Duo.check,show n=0 by omega]

end BitRace.PlusTrace.Duo.Free
