import SpPell
namespace BitRace.Sp
open Ray

theorem localOrder {q H t n : ℕ} (p : q.Prime) (d : q ∣ n) (shape : n+H^2=H^4+1)
    (b : H=3*t^2) : orderOf (root (t:ZMod q) H)=24 := by
  have z := congrArg (fun i : ℕ => (i:ZMod q)) shape
  push_cast at z
  rw [(ZMod.natCast_eq_zero_iff n q).mpr d,zero_add] at z
  have nn : ¬q ∣ H := by
    intro a
    rw [(ZMod.natCast_eq_zero_iff H q).mpr a] at z
    have : Fact q.Prime := ⟨p⟩
    norm_num at z
  apply Ray.order z.symm (by rw [b];push_cast;rfl)
  · intro a
    have j : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -a)
    have eq := (Nat.dvd_prime Nat.prime_two).mp j
    have u : q=2 := eq.resolve_left p.ne_one
    rw [u] at d
    have l : H^4%2=H^2%2 := by
      rw [show H^4=(H^2)^2 by ring,Nat.pow_mod (H^2)]
      rcases (show H^2%2=0 ∨ H^2%2=1 by omega) with t|t <;> rw [t]
    omega
  · intro a
    have j : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa)
    apply nn
    rw [b];exact j.trans (dvd_mul_right _ _)

theorem ends {q H t n : ℕ} (p : q.Prime) (d : q ∣ n) (s : n+H^2=H^4+1)
    (b : H=3*t^2) : orderOf ((H:ZMod q)^2)=6 ∧ orderOf ((H:ZMod q)^4)=3 := by
  have z := congrArg (fun i : ℕ => (i:ZMod q)) s
  push_cast at z
  rw [(ZMod.natCast_eq_zero_iff n q).mpr d,zero_add] at z
  have e : root (t:ZMod q) H ^ 2=H := Ray.square z.symm (by rw [b];push_cast;rfl)
  have a := localOrder p d s b
  have l : orderOf (H:ZMod q)=12 := by rw [←e,orderOf_pow' _ (by decide : 2≠0),a];rfl
  rw [orderOf_pow' _ (by decide : 2≠0),orderOf_pow' _ (by decide : 4≠0),l]
  exact ⟨rfl,rfl⟩

theorem seven {R : Type*} [CommRing R] (h : R) (s : h^4+1=h^2) :
    (-h^2-2)*(h^2-3)=7 ∧ (-h^2)^2+(-h^2)+1=0 ∧ (-h^2)^2-2=h^2-3 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination -s
  · linear_combination s
  · linear_combination s

theorem raise {R : Type*} [Monoid R] (x : R) {c a : ℕ}
    (h : orderOf (x^a)=c) (ha : 0<a) (u : ∀ l : ℕ, l.Prime → l ∣ a → l ∣ c) :
    orderOf x=c*a := by
  induction a using Nat.strong_induction_on generalizing x with
  | ind a ih =>
    by_cases o : a=1
    · simpa [o] using h
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨v,hv⟩ := dp
    have pv : 0<v := Nat.pos_of_mul_pos_left (hv ▸ ha : 0<p*v)
    have lt : v<a := by rw [hv];nlinarith [hp.two_le]
    rw [hv,pow_mul] at h
    have f := ih v lt (x^p) h pv (fun l pl dl => u l pl (by rw [hv];exact dvd_mul_of_dvd_right dl _))
    rw [Shift.lift hp (dvd_mul_of_dvd_left (u p hp ⟨v,hv⟩) _) f,hv]
    ring

theorem pure {n H t v : ℕ} (s : n+H^2=H^4+1) (b : H=3*t^2) (a : H=3*3^v)
    (clean : Plus.Clean H) (x : ZMod n) (hit : x^(3^v)=(H:ZMod n)^4) : n.Prime := by
  have h : 2≤H := by have : 0<3^v := by positivity
                     omega
  apply Plus.gate h s clean
  let q := n.minFac
  have qp : q.Prime := Nat.minFac_prime (by intro e;nlinarith [show H^2≥4 by nlinarith])
  have d : q ∣ n := Nat.minFac_dvd n
  have : Fact q.Prime := ⟨qp⟩
  let y := ZMod.castHom d (ZMod q) x
  have e : y^(3^v)=(H:ZMod q)^4 := by simpa only [y,map_pow,map_natCast] using congrArg (ZMod.castHom d (ZMod q)) hit
  have o : orderOf y=H := (raise y (c:=3) (a:=3^v) (by rw [e];exact (ends qp d s b).2)
    (by positivity) (fun _ hp dd => hp.dvd_of_dvd_pow dd)).trans a.symm
  have nz : y≠0 := by
    intro r
    have z := pow_orderOf_eq_one y
    rw [o,r,zero_pow (by omega)] at z
    exact zero_ne_one z
  refine ⟨q,qp,d,?_⟩
  rw [←o]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
end BitRace.Sp
