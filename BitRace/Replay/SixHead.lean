import BitRace.Replay.SixScan

/-! 逐项展开原扫描器。合数上也保留匹配根之后的完整报告，
    包括后面的认证、幂请求和所有拒绝点。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion EF.Criterion.LargeOrder

variable {n a h e f : ℕ} {auth : ℕ → Bool} {l : List ℕ}

theorem cast_power (a n e : ℕ) : ((a^e%n : ℕ) : ZMod n) = (a : ZMod n)^e := by
  rw [ZMod.natCast_mod,Nat.cast_pow]

theorem mod_one (hn : 1 < n) (u : (a : ZMod n)^e = 1) : a^e%n = 1 := by
  have h := power_one_iff.mp u
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hn] at h

theorem mod_neg (hn : 1 < n) (u : (a : ZMod n)^e = -1) : a^e%n = n-1 := by
  have h : a^e ≡ n-1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,u,
      Nat.cast_sub hn.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : n-1 < n)] at h

theorem head (hb : 6 ≤ n.size) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) :
    test auth n a (2::l) = withPower (3*h)
      (if a^(3*h)%n = 1 then scan auth n a l (3*h) 1 1 true
       else retain auth n 2 (a^(3*h)%n) false (fun _ =>
         scan auth n a l (6*h) 2 (accumulate n 1 (a^(3*h)%n)) true)) := by
  obtain ⟨one,_,large,_⟩ := long_both hb (by omega) eq
  rw [test,ite_eq_left ⟨lo,lt⟩,eq,scan,ite_eq_right (by decide : (1:ℕ) ≠ 0),
    ite_eq_right one,ite_eq_left large]
  simp [show 2 ∣ 6*h by omega,show 6*h/2 = 3*h by omega,Binary.value]

theorem strip2 (hb : 6 ≤ n.size) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) (u : ((a : ZMod n)^h)^3 = 1) :
    test auth n a (2::l) =
      withPower (3*h) (scan auth n a l (3*h) 1 1 true) := by
  rw [head hb eq lo lt,ite_eq_left (mod_one (by omega)
    (by rw [mul_comm 3 h,pow_mul,u]))]

theorem keep2 (hb : 6 ≤ n.size) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) (u : ((a : ZMod n)^h)^3 = -1) :
    test auth n a (2::l) =
      withPower (3*h) (scan auth n a l (6*h) 2 1 true) := by
  have hn : 1 < n := by omega
  have ne : n-1 ≠ 1 := by omega
  have hm : a^(3*h)%n = n-1 := mod_neg hn (by rw [mul_comm 3 h,pow_mul,u])
  have uv : IsUnit (((n-1:ℕ) : ZMod n)-1) := by
    rw [Nat.cast_sub hn.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
    exact unit2 eq hn
  rw [head hb eq lo lt,hm,ite_eq_right ne]
  simp only [retain,↓reduceIte,beq_self_eq_true,Bool.or_true]
  rw [acc_unit hn (by simp : IsUnit ((1:ℕ) : ZMod n)) uv]

theorem second (notLong : ¬ Long n f) (long : Long n (3*e))
    (ok : f ∣ e) (fresh : ¬ 3 ∣ f) (check : auth 3 = true) :
    scan auth n a (3::l) (3*e) f 1 true = withPower e
      (if a^e%n = 1 then scan auth n a l e f 1 true
       else withCheck 3 (scan auth n a l (3*e) (f*3) (accumulate n 1 (a^e%n)) true)) := by
  rw [scan,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right notLong,ite_eq_left long]
  simp [Nat.mul_div_cancel_left _ (by decide : 0 < 3),ok,fresh,Binary.value,retain,check]

theorem strip3 (hn : 1 < n) (notLong : ¬ Long n f) (long : Long n (3*e))
    (ok : f ∣ e) (fresh : ¬ 3 ∣ f) (check : auth 3 = true)
    (u : (a : ZMod n)^e = 1) :
    scan auth n a (3::l) (3*e) f 1 true = withPower e (scan auth n a l e f 1 true) := by
  rw [second notLong long ok fresh check,ite_eq_left (mod_one hn u)]

theorem keep3 (hn : 1 < n) (notLong : ¬ Long n f) (long : Long n (3*e))
    (ok : f ∣ e) (fresh : ¬ 3 ∣ f) (check : auth 3 = true)
    (u : IsUnit ((a : ZMod n)^e-1)) :
    scan auth n a (3::l) (3*e) f 1 true =
      withPower e (withCheck 3 (scan auth n a l (3*e) (f*3) 1 true)) := by
  have : Fact (1 < n) := ⟨hn⟩
  have uv : IsUnit (((a^e%n:ℕ) : ZMod n)-1) := by rw [cast_power];exact u
  have ne : a^e%n ≠ 1 := fun he => uv.ne_zero (by rw [he,Nat.cast_one,sub_self])
  rw [second notLong long ok fresh check,ite_eq_right ne,
    acc_unit hn (by simp : IsUnit ((1:ℕ) : ZMod n)) uv]

end BitRace.ShortOrder.Prefix.Reuse.Sixth
