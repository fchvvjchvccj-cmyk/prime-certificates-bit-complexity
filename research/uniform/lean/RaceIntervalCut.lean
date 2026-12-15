import RaceIntervalJoint

/-! 用正余数限制阶商。将全部短商投影到同一个指数，不要求剩余块粗糙。 -/
namespace BitRace.Interval
variable {A B C K J R n N E r : ℕ}

theorem short {i j f : ℕ} (_pa : 0 < A) (pi : 0 < i) (pj : 0 < j)
    (_pf : 0 < f) (fi : f ∣ i) (fj : f ∣ j) (eq : C=A*(i*j)+(i+j))
    (lo : ∀ s : ℕ, 0 < s → s ≡ C [MOD A] → R ≤ s) :
    A*R*f+2*R≤2*C := by
  have v : R ≤ i+j := by
    apply lo _ (by omega)
    rw [eq,add_comm (A*_)]
    simp [Nat.ModEq,Nat.add_mod]
  have a := Nat.le_of_dvd pi fi
  have b := Nat.le_of_dvd pj fj
  have t : R*f≤2*(i*j) := by
    nlinarith only [Nat.mul_le_mul_right f v,Nat.mul_le_mul_left i b,Nat.mul_le_mul_left j a]
  nlinarith only [eq,v,Nat.mul_le_mul_left A t]

theorem cutoff (big : 1 < n) (pa : 0 < A) (sn : n=A*C+1) (pr : r.Prime) (dr : r ∣ n)
    (dir : r ≡ 1 [MOD E]) (ev : E ∣ n-1) (ea : A ∣ E) (miss : ¬ E ∣ A*J)
    (lo : ∀ s : ℕ, 0 < s → s ≡ C [MOD A] → R ≤ s)
    (cover : ∀ f : ℕ, 0 < f → f ∣ C → A*R*f+2*R≤2*C → f ∣ J) :
    n.Prime := by
  by_contra bad
  have l := ((Nat.modEq_iff_dvd' big.le).mpr ev).symm
  obtain ⟨x,y,hx,hy,eq,dx,dy⟩ := Duo.orient big pr dr (.inl dir) (by simpa using l.pow 2) bad
  obtain ⟨f,ef⟩ := ea
  have fd : f ∣ C := by
    rw [ef,sn,Nat.add_sub_cancel] at ev
    exact (Nat.mul_dvd_mul_iff_left pa).mp ev
  have fp := Nat.pos_of_dvd_of_pos fd (show 0 < C by by_contra! h;rw [show C=0 by omega] at sn;simp at sn;omega)
  obtain ⟨a,ax⟩ := (Nat.modEq_iff_dvd' hx.le).mp dx.symm
  obtain ⟨b,byy⟩ := (Nat.modEq_iff_dvd' hy.le).mp (dy.trans l).symm
  rw [ef,mul_assoc] at ax byy
  have ex : x=A*(f*a)+1 := by omega
  have ey : y=A*(f*b)+1 := by omega
  have fi : 0 < f*a := by by_contra! h;rw [show f*a=0 by omega,mul_zero] at ex;omega
  have fj : 0 < f*b := by by_contra! h;rw [show f*b=0 by omega,mul_zero] at ey;omega
  have c : C=A*(f*a*(f*b))+(f*a+f*b) := by
    apply Nat.eq_of_mul_eq_mul_left pa
    rw [ex,ey,sn] at eq
    nlinarith only [eq]
  exact miss (by rw [ef];exact Nat.mul_dvd_mul_left A (cover f fp fd (short pa fi fj fp (dvd_mul_right ..) (dvd_mul_right ..) c lo)))

theorem publicPrime (big : 1 < n) (pa : 0 < A) (sn : n=A*C+1)
    (cj : C=B*J) (L : List ℕ) (all : ∀ p, Nat.Prime p → p ∣ A → p ∈ L)
    (valid : ∀ p ∈ L, p ∣ A)
    (x y : ZMod n) (xx : x^(n-1)=1) (yy : y^(n-1)=1)
    (nonzero : ((B::L).map (drop (n-1) x y)).prod ≠ 0)
    (lo : ∀ s : ℕ, 0 < s → s ≡ C [MOD A] → R ≤ s)
    (cover : ∀ f : ℕ, 0 < f → f ∣ C → A*R*f+2*R≤2*C → f ∣ J) :
    n.Prime := by
  let N := n-1
  have pn : 0 < N := by unfold N;omega
  have nd : N ∣ n-1 := dvd_refl _
  have nb : N=A*B*J := by unfold N;rw [sn,Nat.add_sub_cancel,cj,mul_assoc]
  have take : A*B ∣ N := ⟨_,nb⟩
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
  have ea : A ∣ E := by
    have bb := Nat.pos_of_dvd_of_pos ((dvd_mul_left B A).trans take) pn
    obtain ⟨g,_,_,h⟩ := force pa bb take pn ev (fun p q d => miss p (List.mem_cons_of_mem _ (all p q d)))
      (miss B List.mem_cons_self) (H:=1) (fun _ p _ => p.one_lt.le)
    exact (dvd_mul_right A g).trans h
  have me := miss B List.mem_cons_self
  have bp := Nat.pos_of_dvd_of_pos ((dvd_mul_left B A).trans take) pn
  have div : N/B=A*J := by rw [nb,mul_comm A B,mul_assoc,Nat.mul_div_cancel_left _ bp]
  rw [div] at me
  exact cutoff big pa sn pr dr dir ev ea me lo cover

theorem least (pc : 0 < C) (s : ℕ) (ps : 0 < s) (con : s ≡ C [MOD A]) :
    (C-1)%A+1 ≤ s := by
  have h : s-1 ≡ C-1 [MOD A] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    simpa [Nat.sub_add_cancel ps,Nat.sub_add_cancel pc] using con
  change (s-1)%A=(C-1)%A at h
  rw [← h]
  have t := Nat.mod_le (s-1) A
  omega

theorem covered (p : 0 < A*R) (f : ℕ) (pf : 0 < f) (fc : f ∣ C)
    (bound : A*R*f+2*R≤2*C) :
    f ∣ Nat.gcd C (Nat.factorial ((2*C-2*R)/(A*R))) := by
  apply Nat.dvd_gcd fc
  apply Nat.dvd_factorial pf
  rw [Nat.le_div_iff_mul_le p,mul_comm]
  omega

def key (A C : ℕ) : ℕ :=
  let R := (C-1)%A+1
  Nat.gcd C (Nat.factorial ((2*C-2*R)/(A*R)))

theorem certificate (big : 1 < n) (pa : 0 < A) (sn : n=A*C+1)
    (L : List ℕ) (all : ∀ p, Nat.Prime p → p ∣ A → p ∈ L)
    (valid : ∀ p ∈ L, p ∣ A)
    (x y : ZMod n) (xx : x^(n-1)=1) (yy : y^(n-1)=1)
    (nonzero : (((C/key A C)::L).map (drop (n-1) x y)).prod ≠ 0) : n.Prime := by
  have pc : 0 < C := by by_contra! h;rw [show C=0 by omega] at sn;simp at sn;omega
  have dj : key A C ∣ C := Nat.gcd_dvd_left ..
  exact publicPrime big pa sn (Nat.div_mul_cancel dj).symm L all valid x y xx yy nonzero
    (least pc) (covered (by positivity))

end BitRace.Interval
