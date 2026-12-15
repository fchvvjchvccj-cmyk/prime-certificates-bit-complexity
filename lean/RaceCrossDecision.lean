import RaceCrossMirror

/-! 对后继三进赋值为零且前驱含三的输入，优先使用跨侧证据。
    只有一层三因子或短指数命中弱根时，改走双符号筛。 -/
namespace BitRace.PlusTrace.Cross
open Band Route

variable {n s u j : ℕ}

def applyRoot (n s u j : ℕ) : Bool :=
  if j=1 then Free.basic n s u else if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    let z := root n
    if z=1 then Free.basic n s u
    else if z^2+z+1=0 then choose n s u (3^j)
    else false
  else false

theorem applyRoot_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hj : 0 < j) (hd : 3^j ∣ n-1) :
    applyRoot n s u j = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have h₃ : 3 ∣ n-1 := (dvd_pow_self _ hj.ne').trans hd
  have h3 : n%3=1 := by omega
  simp only [applyRoot,dite_eq_left h]
  split
  · exact Free.basic_iff hn h4 hu h3
  split
  · exact Free.basic_iff hn h4 hu h3
  next hz =>
    split
    next hs =>
      have rule : LeftRule n (3^j) := by
        obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        obtain ⟨w,hw⟩ := hd
        rw [hr] at hw ⊢
        exact force h4 h3 hw hs
      exact choose_iff hn h4 hu (show Odd (3:ℕ) by decide).pow hd rule
    next hs =>
      have hnp : ¬ n.Prime := fun hp => hs ((root_prime hp h4 h3).resolve_left hz)
      simp [hnp]

def dispatch (n j k : ℕ) : Bool :=
  if n%4=3 ∧ 0<j then
    let m := (n+1)/4
    let s := ones (m-1).bits
    applyRoot n s (m/2^s) j
  else Lift.route n k

theorem dispatch_iff {k : ℕ} (hj : 3^j ∣ n-1) (hk : 3^k ∣ (n+1)/4) :
    dispatch n j k = true ↔ n.Prime := by
  unfold dispatch
  split
  next h =>
    let m := (n+1)/4
    let s := ones (m-1).bits
    obtain ⟨u,ho,he⟩ := factor (m-1)
    rw [Nat.sub_add_cancel (by unfold m;omega : 1 ≤ m)] at he
    change m=2^s*u at he
    have hd : m/2^s=u := by rw [he,Nat.mul_div_cancel_left _ (by positivity)]
    have ht : 2^(s+2)*u=4*m := by rw [he,pow_add];ring
    change applyRoot n s (m/2^s) j = true ↔ _
    rw [hd]
    exact applyRoot_iff (by unfold m at ht;omega) h.1 ho h.2 hj
  · exact Lift.route_iff _ _ hk

def test (B n : ℕ) := dispatch n (Lift.depth B (n-1)) (Lift.depth B ((n+1)/4))

theorem all (B n : ℕ) : test B n = true ↔ n.Prime :=
  dispatch_iff (Lift.depth_dvd B _) (Lift.depth_dvd B _)

end BitRace.PlusTrace.Cross
