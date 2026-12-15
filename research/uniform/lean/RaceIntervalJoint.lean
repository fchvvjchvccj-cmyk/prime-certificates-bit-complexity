import RaceIntervalForce
import RaceDuoPair

/-! 两个底数可对每个标签分别选边，乘积保证同一个真实素因子。 -/
namespace BitRace.Interval
variable {A B C H n N : ℕ}

def drop (N : ℕ) (x y : ZMod n) (d : ℕ) : ZMod n :=
  if x^(N/d)=1 then y^(N/d)-1 else x^(N/d)-1

theorem joint (big : 1<n) (a : 4≤A) (hp : 0<H) (b : 0<B)
    (sn : n=A*C+1) (pn : 0<N) (nd : N ∣ n-1)
    (take : A*B ∣ N) (rough : ∀ p, Nat.Prime p → p ∣ B → H≤p)
    (L : List ℕ) (all : ∀ p, Nat.Prime p → p ∣ A → p ∈ L)
    (valid : ∀ p ∈ L, p ∣ A)
    (x y : ZMod n) (xx : x^N=1) (yy : y^N=1)
    (nonzero : ((B::L).map (drop N x y)).prod ≠ 0)
    (no : Band n A C H) : n.Prime := by
  have dv (j : ℕ) (hj : j ∈ B::L) : j ∣ N := by
    rcases List.mem_cons.mp hj with rfl|h
    · exact (dvd_mul_left ..).trans take
    exact (valid _ h).trans ((dvd_mul_right ..).trans take)
  have cp : (n-1).Coprime n := by
    have e : n-1+1=n := by omega
    nth_rw 2 [←e];simp
  have stable (j : ℕ) (hj : j ∈ B::L) :
      drop N x y j ^2 ∣ drop N x y j := by
    have d := dv j hj
    have t (z : ZMod n) (hz : z^N=1) : (z^(N/j)-1)^2 ∣ z^(N/j)-1 := by
      have top : (z^(N/j))^j=1 := by rw [←pow_mul,Nat.div_mul_cancel d,hz]
      exact LucasIdeal.stable (Nat.pos_of_dvd_of_pos d pn)
        ((ZMod.isUnit_iff_coprime j n).mpr (cp.of_dvd_left (d.trans nd))) top
        (one_pow j : (1:ZMod n)^j=1)
    unfold drop
    split
    · exact t y yy
    · exact t x xx
  obtain ⟨r,pr,dr,ok⟩ := Duo.shared _ _ stable nonzero big
  let : Fact r.Prime := ⟨pr⟩
  let f := ZMod.castHom dr (ZMod r)
  have hx : f x^N=1 := by rw [←map_pow,xx,map_one]
  have hy : f y^N=1 := by rw [←map_pow,yy,map_one]
  let E := Nat.lcm (orderOf (f x)) (orderOf (f y))
  have ev : E ∣ N := Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy)
  have axis (v : ZMod r) (hv : v^N=1) : r ≡ 1 [MOD orderOf v] := by
    apply Duo.aligned (isUnit_of_dvd_unit (dvd_pow_self _ pn.ne') (by rw [hv];exact isUnit_one))
    rw [ZMod.pow_card,pow_one]
  have dir : r ≡ 1 [MOD E] := Duo.both (axis _ hx) (axis _ hy)
  have miss (j : ℕ) (hj : j ∈ B::L) : ¬ E ∣ N/j := by
    intro bad
    have h : f (drop N x y j) ≠ 0 := ok _ hj
    have i := orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_lcm_left (orderOf (f x)) (orderOf (f y))).trans bad)
    have k := orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_lcm_right (orderOf (f x)) (orderOf (f y))).trans bad)
    apply h
    unfold drop
    split <;> rw [map_sub,map_pow,map_one] <;> simp [i,k]
  exact prime big a hp pr dr (.inl dir) (.inl ⟨sn,ev.trans nd⟩)
    (force (by omega) b take pn ev (fun p q d => miss p (List.mem_cons_of_mem _ (all p q d)))
      (miss B List.mem_cons_self) rough) no

end BitRace.Interval
