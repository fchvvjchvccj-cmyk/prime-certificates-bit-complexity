import tools.e3.CrushPacket
namespace BitRace.Crush

/-- 若负侧余因子已经足够粗糙，删去整个正侧和二次环。 -/
theorem scalar {t j : ℕ} (dv : 2^j ∣ t) (hi : 7<2^j) (pos : 0<t)
    (cp : (24*t+7).Coprime 2730)
    (fr : (3:ZMod (24*t+7))^(3*(4*t+1))= -1)
    (u : (5:ZMod (4*t+1))^(2*t)= -1)
    (rough : ∀ r : ℕ,1<r → r ∣ 4*t+1 → r ≡ 1 [MOD 2^j] →
      4*(24*t+7) ≤ 2^j*r^2) : (24*t+7).Prime := by
  let n := 24*t+7
  have big : 1<n := by unfold n;omega
  obtain ⟨q,pr,qn⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  let : Fact q.Prime := ⟨pr⟩
  have a : (3:ZMod q)^(3*(4*t+1))= -1 := by
    simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (ZMod.castHom qn (ZMod q)) fr
  have z : (728:ZMod q)≠0 := by exact_mod_cast clean (K:=ZMod q) (m:=728) pr cp qn (by decide)
  have nz : (3:ZMod q)≠0 := by exact_mod_cast clean (K:=ZMod q) (m:=3) pr cp qn (by decide)
  have b : (3:ZMod q)^(6*(4*t+1))=1 := by
    rw [show 6*(4*t+1)=3*(4*t+1)*2 by omega,pow_mul,a];norm_num
  obtain ⟨e,ee,ec,eo⟩ := residual (by decide) b (constLeft z) (by omega)
  have oc : Odd (4*t+1) := ⟨2*t,by omega⟩
  have res := inherits (by omega : 0<4*t+1)
    (fun _ => aux oc (by omega) (by omega) u j (by simpa using dvd_mul_of_dvd_right dv 4)) ec
  have h : n ≡ 7 [MOD 2^j] := by
    simpa [n] using ((Nat.modEq_zero_iff_dvd.mpr dv).mul_left 24).add_right 7
  have en : e ∣ n-1 := by rw [show n-1=6*(4*t+1) by unfold n;omega];exact dvd_mul_of_dvd_right ec _
  obtain ⟨y,eq⟩ := qn
  change n.Prime
  by_cases hy : 1<y
  · obtain ⟨x,w,k,hx,hw,l,r⟩ := oriented eq pr.one_lt hy (Nat.coprime_one_right e)
      en (one_dvd _) (eo.trans (ZMod.orderOf_dvd_card_sub_one nz)) (.inl (one_dvd _))
    exact (exclude k hx hw l r res (Nat.ModEq.refl _) hi (by decide) h
      (by rw [mul_one];exact rough e ee ec res)).elim
  have zy : y≠0 := by intro c;rw [c,mul_zero] at eq;omega
  rwa [eq,show y=1 by omega,mul_one]
end BitRace.Crush
