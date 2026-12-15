import BitRace.Replay.StretchPartialHit

/-! A family escaping the previous nested keys. The same scalar result
has a proper gcd. No claim is made that the remaining cases are prime. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Finset Seek Fork Exchange Nineteen
variable {K J n y s : ℕ}

def blind (y : ℕ) := total y 19 * (y+1)

theorem partial_hit [NeZero n] (on : Odd n) (big : 4≤y) (eq : n=blind y) (K J : ℕ) :
    partialHit K J n y 19=true := by
  have pos : 1<total y 19 :=
    (one_lt_pow₀ (by omega : 1<y) (by decide : (18:ℕ)≠0)).trans_le (sizes big 18).1
  have dvd : total y 19 ∣ n := eq ▸ dvd_mul_right _ _
  rw [splits on,Nat.gcd_eq_right dvd]
  exact ⟨pos,eq ▸ lt_mul_of_one_lt_right (by omega : 0<total y 19) (by omega : 1<y+1)⟩

theorem wide_miss (big : 4≤y) (eq : n=blind y) : ¬ n∣total y 209 := by
  intro d
  have u : y+1 ∣ total y 209 := by rw [eq,blind] at d;exact (dvd_mul_left _ _).trans d
  have hz : (∑ i ∈ range 209,(y : ZMod (y+1))^i)=0 := by
    simpa only [total,Nat.cast_sum,Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ _).mpr u
  have e : (y : ZMod (y+1))=-1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R:=ZMod (y+1)),← Nat.cast_add]
    exact ZMod.natCast_self _
  have hy : (y : ZMod (y+1))^209=1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,hz,zero_mul]
  rw [e,(show Odd 209 by decide).neg_one_pow] at hy
  have t : ((2 : ℕ) : ZMod (y+1))=0 := by
    rw [show (2:ℕ)=1+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact neg_eq_iff_add_eq_zero.mp hy
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<y+1))
    ((ZMod.natCast_eq_zero_iff _ _).mp t)


theorem clear_six (res : (n : ZMod 11)=6) (low : n%2^K=1) : Belt.live K J n := by
  refine ⟨?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,t,eq⟩ := (Screen.iff_square n).mp hit
    have h := congrArg (fun u : ℕ => (u : ZMod 11)) eq
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,res] at h
    have no : ∀ a : ZMod 11, (16:ZMod 11)*6+9≠a^2 := by decide +kernel
    exact no t h
  · rw [Mux.flag,Mux.inspect,Mux.which,low,show Mux.pick 1=false by decide +kernel,
      ite_eq_right (by decide)]
    split <;> decide

theorem residue_six (y : ℕ) (hy : (y : ZMod 11)=3) :
    (blind y : ZMod 11)=6 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have t : (∑ j ∈ range 19,(3 : ZMod 11)^j)=7 := by
    apply mul_right_cancel₀ (show (3:ZMod 11)-1≠0 by decide)
    rw [geom_sum_mul]
    decide
  simp only [blind,total,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow,hy,t]
  decide

theorem digit_blind (big : 2≤K) (s : ℕ) :
    let y := (2^K)^(s+1)
    ∃ m, blind y=1+y*m ∧ m%2^K=2 := by
  let y := (2^K)^(s+1)
  have a : y=2^K*(2^K)^s := pow_succ' _ _
  have x : total y 18 % 2^K=1 := constant (by omega) s 17
  have lim : 2<2^K := lt_of_lt_of_le (by decide : 2<2^2)
    (Nat.pow_le_pow_right (by decide) big)
  refine ⟨total y 18+1+y*total y 18,?_,?_⟩
  · change blind y=_
    rw [blind,show (19:ℕ)=18+1 from rfl,recurrence y 18];ring
  · have eq : 2^K ∣ y*total y 18 := dvd_mul_of_dvd_left (show 2^K ∣ y from ⟨(2^K)^s,a⟩) _
    rw [Nat.add_mod _ (y*_ ),Nat.mod_eq_zero_of_dvd eq,add_zero,Nat.mod_mod,
      Nat.add_mod,x,Nat.mod_eq_of_lt (by omega : 1<2^K),Nat.mod_eq_of_lt lim]

theorem new_family [NeZero n] (k : 3≤K) (s i : ℕ) (link : K*(s+1)=10*i+8)
    (hn : n=blind ((2^K)^(s+1))) (digits : J=(n.size+K+1)/K) :
    8*K≤n.size ∧ Odd n ∧ Tunnel.live K J n ∧
    partialHit K J n (seed K J n true) (nat small)=true ∧ ¬n.Prime := by
  let y := (2^K)^(s+1)
  have rad : 8≤2^K := Nat.pow_le_pow_right (by decide : 0<2) k
  have big : 4≤y := (show 4≤2^K by omega).trans (by
    unfold y
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<2^K) (by omega : 1≤s+1))
  have eq : n=blind y := hn
  obtain ⟨m,dig,lim⟩ := digit_blind (K:=K) (by omega) s
  have shape : n=1+(2^K)^(s+1)*m := hn.trans dig
  have low : n%2^K=1 := by
    rw [shape,pow_succ',mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have oddn : Odd n := by
    rw [Nat.odd_iff,← Nat.mod_mod_of_dvd n (show 2 ∣ 2^K from dvd_pow_self _ (by omega)),low]
  have lower : y^18≤n := by
    rw [eq,blind]
    exact (sizes big 18).1.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [show y^18=2^(K*(s+1)*18) by unfold y;rw [← pow_mul,← pow_mul,mul_assoc K]] at lower
  have sz : K*(s+1)*18<n.size := Nat.lt_size.mpr lower
  have ge := Nat.mul_le_mul_left K (show 1≤s+1 by omega)
  rw [mul_one] at ge
  have cols : s+1<J := by
    rw [digits]
    apply (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr
    rw [Nat.mul_comm,Nat.mul_succ]
    omega
  have choice : seed K J n true=y :=
    selects (s:=s) cols (by omega) (show m%2^K≠0 by omega) shape
  have z : (y : ZMod 11)=3 := by
    unfold y
    rw [← pow_mul,link,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul,
      show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
    decide
  have old : Belt.live K J n := clear_six (by rw [eq];exact residue_six y z) low
  have miss : Atlas.hit K J (y : ZMod n) large=false := by
    apply Bool.eq_false_iff.mpr
    intro eqh
    have dh := (hit_dvd oddn K J y large).mp eqh
    rw [payload.2.1] at dh
    exact wide_miss big eq dh
  have sig : Tunnel.signal K J n=false := by
    simp [Tunnel.signal,Fork.test,Fork.reject,choice,miss]
  have hit := partial_hit oddn big eq K J
  exact ⟨by omega,oddn,⟨old,sig⟩,by rw [choice,payload.1];exact hit,negative oddn hit⟩

theorem progression (r : ℕ) :
    16384*(5*r+1+1)=10*(8192*r+3276)+8 := by omega

end BitRace.PowerClass.Stretch.Sparse.Descend
