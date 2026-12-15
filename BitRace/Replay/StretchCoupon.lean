import BitRace.Replay.StretchShuttle

/-! Combine the early square exit, the nineteen-slot route, and the live
continuation without paying for unreachable branches. Neither a successful
local restriction nor a failed square search is an acceptance certificate. -/
namespace BitRace.PowerClass.Stretch.Exchange.Belt
open Replay Nineteen

abbrev Hub (K : ℕ) (S T : Type) :=
  Whole Mux.State (Unit ⊕ S) T K (19*(3*K+1)+K+2) (5*K+1)

def live (K J n : ℕ) : Prop := Screen.flag n=false ∧ Mux.flag K J n ≠ .reject

def time (K J n t : ℕ) := price (5*K+1) K J n (Mux.total K J n t)

def result (K J n : ℕ) (a : Bool) := answer n (Mux.verdict (Mux.flag K J n) a)

variable {K J n x : ℕ} {S T U : Type} {j : Slot} {R : Rail}
    {A : Adapter Slot K (5*K+1) (19*(3*K+1)+K+2)}
    {B : Batch K (19*(3*K+1)+K+2) (5*K+1) (Unit ⊕ S) T}
    {D : Square (Return K (5*K+1) (Hub K S T)) U}

theorem trace (sq : D.RunsOnce R (2^(K/2))) (exec : Executes A B j) (go : Bool → S)
    (hk : 0 < K) (large : 5 ≤ K) (even : 2 ∣ K) (big : 152 < 2^K) (odd : Odd n)
    (width : J=(n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {P : S → Cmd S} {t : ℕ} {a : Bool} {w : Bits}
    (back : live K J n →
      Runs P (go (Mux.hasOrbit (Mux.flag K J n))) w (stack (Trim.frame A.raw J n x) []) []
        (timed t (.halt a))) :
    Runs (roundtrip D (R.codec hk A) (Mux.stage A B go P) (.inl (.entry (true,none,Mux.initial))))
      (.inl (.next true)) w (stack (Trim.frame A.raw J n x) []) []
      (timed (time K J n t) (.halt (result K J n a))) := by
  obtain ⟨pos,fit⟩ := stream_time J n hk odd.pos width
  have xf : x < (2^K)^J := hx.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < 2^K) (show 1 ≤ J from pos))
  apply shuttle sq hk large even pos fit xf src
  intro miss
  exact Mux.normal_run exec go hk big odd width hx src (fun live' => back ⟨miss,live'⟩)

theorem correct (big : 152 < 2^K) {a : Bool}
    (rest : live K J n → (a = true ↔ n.Prime)) :
    result K J n a = true ↔ n.Prime := by
  cases hit : Screen.flag n with
  | true =>
    rw [result,answer,ite_eq_left hit]
    exact iff_of_false (by decide) (Screen.safe hit)
  | false =>
    rw [result,answer,ite_eq_right (Bool.eq_false_iff.mp hit)]
    exact Mux.sound_iff (K:=K) (n:=n) (J:=J) (x:=0) (j:=0) big
      (fun r => rest ⟨hit,r⟩)

def residual (K J n : ℕ) := Mux.space K J n - detour K J

theorem first_exit (hit : Screen.flag n=true) (K J t : ℕ) :
    time K J n t = pre (5*K+1) (9*K-1) J + roots K J := by
  rw [time,price,ite_eq_left hit,add_zero]

theorem miss (clear : Screen.flag n=false) (K J t : ℕ) :
    time K J n t = detour K J + Mux.total K J n t := by
  rw [time,price,ite_eq_right (Bool.eq_false_iff.mp clear),detour]
  omega

theorem reserve (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K) :
    detour K J + Mux.fee K J n + (5*nineteen K J+n.size^2/400) ≤ 16*n.size^2/25 := by
  have a := (budget hk hb width).1
  have b := Mux.reserve hk hb width
  omega

theorem exact_cap (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K)
    (t : ℕ) :
    time K J n t ≤ 16*n.size^2/25 ↔ (live K J n → t ≤ residual K J n) := by
  have room := reserve hk hb width
  unfold live residual Mux.space
  cases hs : Screen.flag n with
  | true =>
    rw [first_exit hs]
    unfold detour at room
    exact iff_of_true (by omega) (fun h => (Bool.noConfusion h.1))
  | false =>
    rw [miss hs,Mux.total]
    by_cases stop : Mux.flag K J n = .reject
    · rw [ite_eq_left stop]
      exact iff_of_true (by omega) (fun h => (h.2 stop).elim)
    · rw [ite_eq_right stop,imp_iff_right (And.intro rfl stop)]
      omega

theorem deadline (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K)
    {H V : ℕ} (external : H + 16*n.size^2/25 < V) (t : ℕ) :
    H + time K J n t < V ↔ (live K J n → t < V-H-detour K J-Mux.fee K J n) := by
  have room := reserve hk hb width
  by_cases pass : live K J n
  · rw [miss pass.1,Mux.total,ite_eq_right pass.2,imp_iff_right pass]
    omega
  · have cap := (exact_cap hk hb width t).mpr (fun r => (pass r).elim)
    exact iff_of_true (by omega) (fun r => (pass r).elim)

end BitRace.PowerClass.Stretch.Exchange.Belt

/-! This is a strict improvement: for each fixed preliminary modulus,
arbitrarily long inputs that evade every recorded earlier screen now exit. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Blind

theorem covered_fixed {K m : ℕ} (hk : 0 < K) (hm : 0 < m) (b : ℕ) :
    ∃ n J : ℕ, b ≤ n.size ∧ Exchange.Screen.flag n=true ∧ Survives K m n J := by
  let a := 57*m
  let j := guard K a + b + 23
  let u := a*(2^K)^j
  let n := product u
  let J := (n.size+K+1)/K
  have ha : 0 < a := by unfold a;omega
  have hj : 0 < j := by unfold j;omega
  have big : j < u := grows hk ha _
  have hu : 0 < u := hj.trans big
  have high : b ≤ n.size := by
    have start := lower (K:=K) ha j
    have l : 2*j ≤ K*(2*j) := (one_mul _).symm.le.trans (Nat.mul_le_mul_right (2*j) hk)
    have base : b ≤ j := by unfold j;omega
    exact (show b ≤ K*(2*j) by omega).trans start.le
  have digits : J = (n.size+K+1)/K := rfl
  have ext : 2*j < J ∧ J-2*j ≤ radius a := length hk ha j digits
  have mdiv : m ∣ u := (Nat.dvd_mul_left m 57).trans (Nat.dvd_mul_right _ _)
  have three : 3 ∣ u := (show 3 ∣ 57 by decide).trans
    ((Nat.dvd_mul_right 57 m).trans (Nat.dvd_mul_right _ _))
  have prime : 19 ∣ a := (show 19 ∣ 57 by decide).trans (Nat.dvd_mul_right _ _)
  have disp : 2^K ∣ u := (dvd_pow_self _ hj.ne').trans (Nat.dvd_mul_left _ _)
  have two : 2 ∣ u := (dvd_pow_self _ hk.ne').trans disp
  have odd : Odd n := Nat.odd_iff.mpr (one_mod two)
  have low : n % 2^K = 1 := (show n % 2^K = 1 % 2^K from one_mod disp).trans
    (Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk.ne'))
  have res : n % 19 = 1 := one_mod (prime.trans (Nat.dvd_mul_right _ _))
  have fit := (stream_time J n hk odd.pos digits).2
  have huge : guard K a < u+1 := by
    have l : guard K a < j := by unfold j;omega
    omega
  have large : 22 < n := by
    have more : 22 < u := by unfold j at big;omega
    exact (show 22 < u+1 by omega).trans_le
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 4*u+1))
  have hit := (Exchange.Screen.pairs n).mpr ⟨large,u,Or.inl rfl⟩
  refine ⟨n,J,high,hit,digits,odd,composite hu,?_,nonsquare hu,gaps hu,coprime mdiv,low,res,
    not_flagged low res fit,?_⟩
  · exact ⟨u+1,4*u+1,by omega,by omega,separate three,rfl⟩
  · intro x y raw scaled
    exact blocked hu prime huge ext.1 ext.2 raw scaled

end BitRace.PowerClass.Stretch.Nineteen.Blind
