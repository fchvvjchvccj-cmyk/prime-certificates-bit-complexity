import BitRace.Replay.StretchEngine

/-! A successful linear-factor test is more than a shape check. For
every prime factor p of the modulus a coprime prime order h divides
p-1. This still needs sufficiently many different, affordable orders
to prove a global result. -/
namespace BitRace.PowerClass.Stretch.Sparse.Atlas
open Finset

variable {K J n p h : ℕ}

theorem sum_zero [NeZero n] (odd : Odd n) (K J : ℕ) (x : ZMod n) (key : Bits) :
    hit K J x key=true ↔ (∑ i ∈ range (nat key), x^i)=0 := by
  let μ := Pulse.inverse K J n
  have unit : scale K J n * μ=1 := ZMod.coe_mul_inv_eq_one _
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_left _)
  rw [hit,decide_eq_true_eq,ZMod.val_eq_zero]
  change scale K J n*(∑ i ∈ range (nat key),x^i)=0 ↔ _
  constructor
  · intro ha
    have h0 := congrArg (fun t => t*μ) ha
    rwa [mul_right_comm,unit,one_mul,zero_mul] at h0
  · intro he
    rw [he,mul_zero]

theorem lift_to_factor (x : ZMod n) (dp : p∣n)
    (zero : (∑ i ∈ range h,x^i)=0) :
    (∑ i ∈ range h,(ZMod.castHom dp (ZMod p) x)^i)=0 := by
  have hf := congrArg (ZMod.castHom dp (ZMod p)) zero
  simpa only [map_sum,map_pow,map_zero] using hf

theorem exact_order (hp : p.Prime) (prime : h.Prime) (no : ¬p∣h)
    (x : ZMod p) (zero : (∑ i ∈ range h, x^i)=0) :
    h∣p-1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ne : x≠1 := by
    intro one
    rw [one] at zero
    have bad : (h : ZMod p)=0 := by simpa using zero
    exact no ((ZMod.natCast_eq_zero_iff _ _).mp bad)
  have root : x^h=1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,zero,zero_mul]
  have inv : x*x^(h-1)=1 := by
    rw [← pow_succ',Nat.sub_add_cancel prime.pos,root]
  let u : (ZMod p)ˣ := ⟨x,x^(h-1),inv,(mul_comm _ _).trans inv⟩
  have eq : u^h=1 := by
    apply Units.ext
    exact root
  have d := orderOf_dvd_of_pow_eq_one eq
  have id : orderOf u=h := by
    rcases (Nat.dvd_prime prime).mp d with one|yes
    · exact (ne (congrArg Units.val (orderOf_eq_one_iff.mp one))).elim
    · exact yes
  have r := orderOf_dvd_card (x:=u)
  rwa [id,ZMod.card_units_eq_totient,Nat.totient_prime hp] at r

theorem restricted [NeZero n] (odd : Odd n) {x : ZMod n} {key : Bits}
    (cop : n.Coprime (nat key)) (prime : (nat key).Prime)
    (accept : hit K J x key=true) (hp : p.Prime) (dp : p∣n) :
    nat key∣p-1 := by
  have no : ¬p∣nat key := by
    intro dh
    have d := Nat.dvd_gcd dp dh
    rw [cop.gcd_eq_one] at d
    exact hp.ne_one (Nat.eq_one_of_dvd_one d)
  exact exact_order hp prime no _ (lift_to_factor x dp ((sum_zero odd _ _ _ _).mp accept))

def commonOrder : List Bits → ℕ
  | [] => 1
  | key::ks => Nat.lcm (nat key) (commonOrder ks)

theorem joint [NeZero n] (odd : Odd n) (keys : List Bits)
    (checks : ∀ key ∈ keys, (nat key).Prime ∧ n.Coprime (nat key) ∧
      ∃ x : ZMod n, hit K J x key=true)
    (hp : p.Prime) (dp : p∣n) : commonOrder keys ∣ p-1 := by
  induction keys with
  | nil => exact one_dvd _
  | cons key ks ih =>
    rcases checks key List.mem_cons_self with ⟨pr,cp,x,hit'⟩
    exact Nat.lcm_dvd (restricted odd cp pr hit' hp dp)
      (ih fun k hk => checks k (List.mem_cons_of_mem _ hk))

theorem terminal [NeZero n] (odd : Odd n) (large : 1<n) (keys : List Bits)
    (checks : ∀ key ∈ keys, (nat key).Prime ∧ n.Coprime (nat key) ∧
      ∃ x : ZMod n, hit K J x key=true)
    (bound : n ≤ commonOrder keys ^ 2) : n.Prime := by
  by_contra bad
  have hp := Nat.minFac_prime large.ne'
  have d := joint odd keys checks hp (Nat.minFac_dvd n)
  have lim := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) d
  have lt : commonOrder keys < n.minFac := by have := hp.one_lt;omega
  have sq := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
  exact (not_lt_of_ge ((Nat.minFac_sq_le_self (by omega) bad).trans bound)) sq

end BitRace.PowerClass.Stretch.Sparse.Atlas

/-! Sequential whole-width powering cannot serve as the only source
of enough distinct orders. This obstruction only charges the two
products per digit, not digit extraction, canonicalization, setup,
or serialization. It does not apply to batched or compressed proofs. -/
namespace BitRace.PowerClass.Stretch.Sparse.Burden
variable {n K J t : ℕ}

def load : List Bits → ℕ
  | [] => 0
  | k::ks => k.length + load ks

open Atlas

theorem high (k : Bits) : nat k < 2^(k.length+1) := by
  induction k with
  | nil => decide
  | cons b bs ih =>
    rw [nat,List.length_cons,pow_succ' 2 (bs.length+1)]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem digits (k : Bits) : nat k ≤ 2^(2*k.length) := by
  cases k with
  | nil => decide
  | cons x xs =>
    have u : 0<(x::xs).length := by simp
    exact (high _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem size (ks : List Bits) : 0<commonOrder ks ∧ commonOrder ks ≤ 2^(2*load ks) := by
  induction ks with
  | nil => decide
  | cons k ks ih =>
    obtain ⟨pos,thin⟩ := ih
    have mul := Nat.mul_pos (nat_pos k) pos
    have multiple : Nat.lcm (nat k) (commonOrder ks) ∣ nat k*commonOrder ks :=
      Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
    rw [commonOrder,load,mul_add,pow_add]
    exact ⟨Nat.lcm_pos (nat_pos k) pos,
      (Nat.le_of_dvd mul multiple).trans (Nat.mul_le_mul (digits k) thin)⟩

theorem bits (ks : List Bits) (hit : n ≤ (commonOrder ks)^2) : n.size ≤ 4*load ks+1 := by
  apply Nat.size_le.mpr
  have hs := Nat.pow_le_pow_left (size ks).2 2
  rw [← pow_mul,show 2*load ks*2=4*load ks by omega] at hs
  exact (hit.trans hs).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

def quote (K J : ℕ) (ks : List Bits) := load ks * (2*J*Mont.cycle K J)

theorem floor (ks : List Bits) (large : 8*K ≤ n.size) (wide : n.size ≤ K*J)
    (hit : n ≤ commonOrder ks ^ 2) (paid : quote K J ks ≤ t) : 80*n.size^2 ≤ t := by
  have lim : 2*K ≤ load ks := by have := bits ks hit; omega
  have col : 20*K*J ≤ Mont.cycle K J := by unfold Mont.cycle;rw [add_mul];omega
  calc
    _ ≤ 80*(K*J)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wide 2)
    _ = 2*K*(2*J*(20*K*J)) := by ring
    _ ≤ quote K J ks := Nat.mul_le_mul lim (Nat.mul_le_mul_left _ col)
    _ ≤ t := paid

theorem strict {v : ℕ} (ks : List Bits) (pos : 0<K)
    (large : 8*K ≤ n.size) (wide : n.size ≤ K*J) (hit : n ≤ commonOrder ks ^ 2)
    (paid : quote K J ks ≤ t) (budget : v ≤ n.size^2) : v<t := by
  have positive : 0<n.size^2 := pow_pos (by omega : 0<n.size) _
  have bound := floor ks large wide hit paid
  omega

end BitRace.PowerClass.Stretch.Sparse.Burden

/-! Replace the square-size terminal by one integer discriminant.
The statement does not assume that the cofactor is prime. No roots
of an arbitrary quadratic need to be supplied to the verifier. -/
namespace BitRace.PowerClass.Stretch.Sparse.Cube
open Atlas

variable {d n H p q a b t : ℕ}

def volume (H n : ℕ) := (n-1)/H
def product (H n : ℕ) := volume H n/H
def trace (H n : ℕ) := volume H n%H
abbrev candidate (s r : ℕ) :=
  0<r ∧ 4*r≤s^2 ∧ Nat.sqrt (s^2-4*r)^2=s^2-4*r

def discard (H n : ℕ) := decide (candidate (trace H n) (product H n))

theorem pair_cases (s r : ℕ) :
    candidate s r ↔ ∃ a b, 0<a ∧ 0<b ∧ s=a+b ∧ r=a*b := by
  constructor
  · rintro ⟨pos,four,root⟩
    let t := Nat.sqrt (s^2-4*r)
    have eq : t^2+4*r=s^2 := by unfold t;rw [root,Nat.sub_add_cancel four]
    have small : t<s := by
      by_contra! h
      have low := Nat.pow_le_pow_left h 2
      omega
    have parity : t%2=s%2 := by
      have h (m : ℕ) : m^2%2=m%2 := by
        rw [pow_two,Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one m with he|he <;> rw [he]
      rw [← h t,← h s];omega
    refine ⟨(s-t)/2,(s+t)/2,by omega,by omega,by omega,?_⟩
    have q1 : 2*((s-t)/2)+t=s := by omega
    have q2 : 2*((s+t)/2)=s+t := by omega
    suffices two : 4*((s-t)/2*((s+t)/2))=4*r by omega
    calc
      _ = (2*((s-t)/2))*(2*((s+t)/2)) := by ring
      _ = 4*r := by
        rw [q2]
        have h := congrArg (fun u => u*(s+t)) q1
        linarith only [eq,h]
  · rintro ⟨a,b,ap,bp,rfl,rfl⟩
    have dec : ∃ t, (a+b)^2=t^2+4*(a*b) := by
      rcases le_total a b with ha|ha
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
        exact ⟨t,by ring⟩
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
        exact ⟨t,by ring⟩
    obtain ⟨t,eq⟩ := dec
    refine ⟨Nat.mul_pos ap bp,by omega,?_⟩
    rw [eq,Nat.add_sub_cancel,Nat.sqrt_eq']

theorem cofactor (hd : H ∣ n-1) (big : 1<n) :
    n=1+H*(trace H n+H*product H n) := by
  have h : H*volume H n=n-1 := Nat.mul_div_cancel' hd
  have k : trace H n+H*product H n=volume H n := Nat.mod_add_div _ _
  rw [k,h]
  omega

theorem safety (hd : H ∣ n-1) (big : 1<n) (pos : 0<H)
    (hit : discard H n=true) : ¬n.Prime := by
  rw [discard,decide_eq_true_eq,pair_cases] at hit
  obtain ⟨a,b,pa,pb,hs,hr⟩ := hit
  have eq : n=(1+H*a)*(1+H*b) := by
    rw [cofactor hd big,hs,hr];ring
  rw [eq]
  intro prime
  have bad := (Nat.dvd_prime prime).mp (Nat.dvd_mul_right (1+H*a) (1+H*b))
  have small : 1+H*a < (1+H*a)*(1+H*b) :=
    lt_mul_of_one_lt_right (by positivity) (by have := Nat.mul_pos pos pb;omega)
  have := Nat.mul_pos pos pa
  omega

theorem split (hd : H∣n-1) (hp : p.Prime) (good : H∣p-1)
    (eq : n=p*q) (large : 1<q) :
    ∃ a b, 0<a ∧ 0<b ∧ n=(1+H*a)*(1+H*b) := by
  obtain ⟨a,ha⟩ := good
  have hp' : p=1+H*a := by have := hp.one_lt;omega
  have ap : 0<a := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hp'
    exact hp.ne_one hp'
  have dq : H∣q-1 := by
    have sum : n-1=q-1+H*(a*q) := by
      rw [eq,hp',add_mul,one_mul,mul_assoc]
      omega
    rw [sum] at hd
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right H (a*q))).mpr hd
  obtain ⟨b,hb⟩ := dq
  have hq' : q=1+H*b := by omega
  have bp : 0<b := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hq'
    omega
  exact ⟨a,b,ap,bp,by rw [eq,hp',hq']⟩

theorem range (u : 0<a) (v : 0<b)
    (fits : (1+H*a)*(1+H*b) ≤ H^3) : a+b<H := by
  have coarse : a+b≤a*b+1 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
    rw [Nat.succ_mul,Nat.mul_succ];omega
  by_contra! h
  have limit : H≤a*b+1 := by omega
  have t := Nat.mul_le_mul_left (H^2) limit
  have d := Nat.mul_le_mul_left H h
  nlinarith

theorem necessary (big : 1<n) (pos : 0<H) (fits : n≤H^3)
    (hd : H∣n-1) (restrict : ∀ p : ℕ, p.Prime → p∣n → H∣p-1)
    (bad : ¬n.Prime) : discard H n=true := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime big.ne'
  have dp : p∣n := Nat.minFac_dvd n
  have sub := restrict p hp dp
  obtain ⟨q,eq⟩ := dp
  have large : 1<q := by
    by_contra! hz
    have h : q=0 ∨ q=1 := by omega
    rcases h with rfl|rfl
    · rw [mul_zero] at eq;omega
    · rw [mul_one] at eq
      exact bad (eq.symm ▸ hp)
  obtain ⟨a,b,u,v,shape⟩ := split hd hp sub eq large
  have small := range u v (H:=H) (by rwa [← shape])
  have val : volume H n=a+b+H*(a*b) := by
    have form : n=1+H*(a+b+H*(a*b)) := by rw [shape];ring
    rw [volume,form,Nat.add_comm 1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
  rw [discard,decide_eq_true_eq,pair_cases]
  refine ⟨a,b,u,v,?_,?_⟩
  · rw [trace,val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  · rw [product,val,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,zero_add]

theorem exit (big : 1<n) (pos : 0<H) (fits : n≤H^3)
    (hd : H∣n-1) (restrict : ∀ p : ℕ, p.Prime → p∣n → H∣p-1) :
    n.Prime ↔ discard H n=false := by
  constructor
  · intro prime
    exact Bool.eq_false_iff.mpr (fun h => safety hd big pos h prime)
  · intro ok
    by_contra bad
    have contra := necessary big pos fits hd restrict bad
    simp [ok] at contra

end BitRace.PowerClass.Stretch.Sparse.Cube
