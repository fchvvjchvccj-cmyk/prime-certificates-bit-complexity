import BitRace.Replay.StretchDebit

/-! Shift the sum by one power of the base. Unlike the unshifted
ladder, initialization now takes a three-way copy of a single scaled
register. This permits chaining regardless of the base length. -/
namespace BitRace.PowerClass.Stretch.Sparse.Graft
open Mont Finset
variable {R : Type} [CommRing R] {ρ μ : R}

def advance (μ a : R) (s : R × R) (b : Bool) : R × R :=
  let p := times μ s.1 s.1
  let t := times μ s.1 s.2+s.2
  let u := times μ p a
  if b then (u,t+u) else (p,t)

def pair (ρ a : R) (m : ℕ) : R × R := (ρ*a^m,ρ*(a*(∑ i ∈ range m, a^i)))

theorem update (inv : ρ*μ=1) (a : R) (m : ℕ) (b : Bool) :
    advance μ (ρ*a) (pair ρ a m) b = pair ρ a (2*m + if b then 1 else 0) := by
  have even : (∑ i ∈ range (2*m), a^i) =
      a^m*(∑ i ∈ range m, a^i)+(∑ i ∈ range m, a^i) := by
    rw [two_mul,sum_range_add,mul_sum,add_comm]
    simp only [pow_add]
  have pw : a^(2*m)=a^m*a^m := by rw [two_mul,pow_add]
  cases b with
  | false =>
    change (times μ (ρ*a^m) (ρ*a^m),
      times μ (ρ*a^m) (ρ*(a*∑ i ∈ range m, a^i))+ρ*(a*∑ i ∈ range m, a^i)) =
      pair ρ a (2*m)
    rw [pair,even,pw,times_eq inv,times_eq inv]
    exact Prod.ext rfl (by dsimp;ring)
  | true =>
    change (times μ (times μ (ρ*a^m) (ρ*a^m)) (ρ*a),
      times μ (ρ*a^m) (ρ*(a*∑ i ∈ range m, a^i))+ρ*(a*∑ i ∈ range m, a^i)+
      times μ (times μ (ρ*a^m) (ρ*a^m)) (ρ*a)) = pair ρ a (2*m+1)
    rw [pair,pow_succ,sum_range_succ,even,pw,times_eq inv,times_eq inv,times_eq inv]
    exact Prod.ext rfl (by dsimp;ring)

theorem walk (inv : ρ*μ=1) (a : R) (key : Bits) :
    key.reverse.foldl (advance μ (ρ*a)) (ρ*a,ρ*a) = pair ρ a (nat key) := by
  induction key with
  | nil => simp [nat,pair]
  | cons x xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,update inv,nat]

theorem vanish (inv : ρ*μ=1) (a : R) (unit : IsUnit a) (m : ℕ) :
    (pair ρ a m).2=0 ↔ (∑ i ∈ range m,a^i)=0 := by
  have one : IsUnit ρ := ⟨⟨ρ,μ,inv,(mul_comm μ ρ).trans inv⟩,rfl⟩
  exact one.mul_right_eq_zero.trans unit.mul_right_eq_zero

end BitRace.PowerClass.Stretch.Sparse.Graft

/-! The odd round adds the newly *multiplied* power, not the previous
square. It needs precisely the same cost as an ordinary round. -/
namespace BitRace.PowerClass.Stretch.Sparse.Graft
open Replay Wheel Pulse
variable {K J n : ℕ}
  {S : Type} {C : S → Cmd S} {f : Pulse.Addr K → S}
  {exit : S} {e : Wire K}

def follow (f : Pulse.Addr K → S) (d : Bool) :=
  if d then f (.last (beginMul K)) else f (.driver .call)

def table (e : Wire K) (f : Pulse.Addr K → S) (go : S) : Pulse.Addr K → Cmd S
  | .driver d => Drive.instr (f ∘ Addr.driver) (fun j => f (.first j (beginMul K))) go d
  | .first j s => mul e false true (f ∘ Addr.first j) (f (.square j (beginMul K))) s
  | .square j s => mul e true false (f ∘ Addr.square j) (follow f j) s
  | .last s => mul (alt e) false false (f ∘ Addr.last) (f (.add (beginClean K))) s
  | .add s => clean e .mix (f ∘ Addr.add) (f (.driver .call)) s

def Linked (C : S → Cmd S) (e : Wire K) (f : Pulse.Addr K → S) (go : S) :=
  ∀ v, C (f v)=table e f go v

variable [NeZero n]

theorem callback (h : Linked C e f exit) (odd : Odd n) (room : 3*n ≤ (2^K)^J)
    (size : 0<J) (z : ZMod n) :
    Drive.Call C (f ∘ Addr.driver) (fun j => f (.first j (beginMul K)))
      (frame e J z) (advance (inverse K J n) z) (fun _ j => fee K J j) := by
  rintro ⟨x,y⟩ j w a b t r
  let u := Mont.times (inverse K J n) x x
  let v := Mont.times (inverse K J n) x y+y
  let d := Mont.times (inverse K J n) u z
  have front : Connected C e false true (f ∘ Addr.first j) (f (.square j (beginMul K))) :=
    fun a => h (.first j a)
  have sq : Connected C e true false (f ∘ Addr.square j) (follow f j) :=
    fun a => h (.square j a)
  have last : Connected C (alt e) false false (f ∘ Addr.last) (f (.add (beginClean K))) :=
    fun a => h (.last a)
  have add : ∀ u, C ((f ∘ Addr.add) u)=clean e .mix (f ∘ Addr.add) (f (.driver .call)) u :=
    fun a => h (.add a)
  rw [frame,post] at r ⊢
  have suffix : Runs C (follow f j) w (stack (row e J u v z) a) b
      (timed (if j then ticks K J+2*Mont.cycle K J else 0) t) := by
    cases j with
    | false => exact r
    | true =>
      have sum := mix add room d v z r
      rw [← rotate] at sum
      have finish := scaled last odd room size u z v sum
      rw [rotate,← timed_add] at finish
      exact finish
  have p := scaled sq odd room size x v z suffix
  have a0 := fused_product front odd room size x y z p
  rw [← timed_add,← timed_add] at a0
  dsimp only
  rw [show fee K J j = ticks K J+ticks K J+
       (if j then ticks K J+2*Mont.cycle K J else 0) by cases j <;> simp [fee] <;> omega]
  exact a0

end BitRace.PowerClass.Stretch.Sparse.Graft

/-! A power-key witness. A prefix computes y=x^(q^r). The second key
performs the shifted test for exponent q. The witness does not require
division of y-1 or a field modulus. -/
namespace BitRace.PowerClass.Stretch.Sparse.Graft
open Finset

variable {p q n r K J : ℕ}

theorem order_gain (hp : p.Prime) (prime : q.Prime) (no : ¬ p∣q)
    (x : ZMod p) (zero : (∑ i ∈ range q,(x^(q^r))^i)=0) :
    q^(r+1)∣p-1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ne : x^(q^r)≠1 := by
    intro one
    rw [one] at zero
    have bad : (q : ZMod p)=0 := by simpa using zero
    exact no ((ZMod.natCast_eq_zero_iff _ _).mp bad)
  have root : x^(q^(r+1))=1 := by
    rw [pow_succ,pow_mul]
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,zero,zero_mul]
  have inv : x*x^(q^(r+1)-1)=1 := by
    rw [← pow_succ',Nat.sub_add_cancel (pow_pos prime.pos _),root]
  let u : (ZMod p)ˣ := ⟨x,x^(q^(r+1)-1),inv,(mul_comm _ _).trans inv⟩
  have eq : u^(q^(r+1))=1 := by
    apply Units.ext
    exact root
  have d := orderOf_dvd_of_pow_eq_one eq
  have exactOrder : orderOf u=q^(r+1) := by
    obtain ⟨k,kmax,hk⟩ := (Nat.dvd_prime_pow prime).mp d
    rcases kmax.eq_or_lt with last|earlier
    · rwa [last] at hk
    have lo : orderOf u ∣ q^r := hk.symm ▸ pow_dvd_pow q (by omega : k≤r)
    have power := orderOf_dvd_iff_pow_eq_one.mp lo
    have value := congrArg Units.val power
    exact (ne value).elim
  have fit := orderOf_dvd_card (x:=u)
  rwa [exactOrder,ZMod.card_units_eq_totient,Nat.totient_prime hp] at fit

def test [NeZero n] (K J : ℕ) (x : ZMod n) (keys bs : Bits) :=
  decide ((pair (Atlas.scale K J n) (x^(nat keys)) (nat bs)).2.val=0)

theorem step_gain [NeZero n] (hp : p.Prime) (dp : p∣n) (odd : Odd n)
    (keys bs : Bits) (x : ZMod n) (unit : IsUnit x) (prime : (nat bs).Prime)
    (cop : n.Coprime (nat bs)) (expo : nat keys = (nat bs)^r)
    (pass : test K J x keys bs=true) :
    (nat bs)^(r+1)∣p-1 := by
  have inv : Atlas.scale K J n * Pulse.inverse K J n=1 := ZMod.coe_mul_inv_eq_one _
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_left _)
  rw [test,decide_eq_true_eq,ZMod.val_eq_zero,vanish inv _ (unit.pow _),expo] at pass
  have no : ¬p∣nat bs := by
    intro d
    have bad := Nat.dvd_gcd dp d
    rw [cop.gcd_eq_one] at bad
    exact hp.ne_one (Nat.eq_one_of_dvd_one bad)
  have projected := Atlas.lift_to_factor _ dp pass
  rw [map_pow] at projected
  exact order_gain hp prime no _ projected

end BitRace.PowerClass.Stretch.Sparse.Graft
