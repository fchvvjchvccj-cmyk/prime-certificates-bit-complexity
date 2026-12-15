import BitRace.Replay.SixHead

/-! 一次六分之一幂和至多一次平方同时消费前两个因子。
    报告只计通用幂请求。末次平方、比较和装帧仍须独立收费。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion EF.Criterion.LargeOrder

variable {n a h : ℕ} {auth : ℕ → Bool} {l : List ℕ}

def old (h f : ℕ) (r : Report) : Report :=
  withPower (3*h) (withPower (if 2 ∣ f then 2*h else h)
    (if 3 ∣ f then withCheck 3 r else r))

def rest (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (h f : ℕ) : Report :=
  scan auth n a l (f*h) f 1 true

theorem before (hb : 6 ≤ n.size) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) (check : auth 3 = true)
    (matchx : slot ((a : ZMod n)^h) ≠ 0) :
    test auth n a (2::3::l) = old h (slot ((a : ZMod n)^h))
      (rest auth n a l h (slot ((a : ZMod n)^h))) := by
  have hn : 1 < n := by omega
  obtain ⟨one,two,big,half⟩ := long_both hb hn eq
  have alt : 6*h = 3*(2*h) := by ring
  have full : Long n (3*(2*h)) := by rwa [← alt]
  rcases cases_of_match matchx with ⟨k,eq1⟩|⟨k,eq2⟩|⟨k,eq3⟩|⟨k,eq6⟩
  · rw [k,strip2 hb eq lo lt (by rw [eq1,one_pow]),
      strip3 hn one half (one_dvd _) (by decide) check eq1]
    simp [old,rest]
  · rw [k,keep2 hb eq lo lt (by rw [eq2];norm_num),alt,
      strip3 hn two full (dvd_mul_right 2 h) (by decide) check
        (by rw [mul_comm 2 h,pow_mul,eq2];norm_num)]
    simp [old,rest]
  · obtain ⟨s,v⟩ := plus eq hn eq3
    rw [k,strip2 hb eq lo lt s,keep3 hn one half (one_dvd _) (by decide) check v]
    simp [old,rest,show ¬ (2:ℕ) ∣ 3 by decide]
  · obtain ⟨s,v⟩ := minus eq hn eq6
    rw [k,keep2 hb eq lo lt s,alt,keep3 hn two full (dvd_mul_right 2 h)
      (by decide) check (by rw [mul_comm 2 h,pow_mul];exact v)]
    simp [old,rest,alt,show (2:ℕ) ∣ 6 by decide,show (3:ℕ) ∣ 6 by decide]

def run (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (h : ℕ) : Report :=
  let f := slot (((Binary.compute n a h).1 : ℕ) : ZMod n)
  withPower h (if f=0 then reject else rest auth n a l h f)

theorem after (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (h : ℕ) :
    run auth n a l h = withPower h (if slot ((a : ZMod n)^h) = 0 then reject
      else rest auth n a l h (slot ((a : ZMod n)^h))) := by
  simp only [run,Binary.value,cast_power]

theorem equivalent (hb : 6 ≤ n.size) (eq : n-1 = 6*h)
    (lo : 0 < a) (lt : a < n) (check : auth 3 = true)
    (safe : ∀ q, auth q = true → Nat.Prime q) :
    (run auth n a l h).yes = (test auth n a (2::3::l)).yes := by
  rw [after]
  by_cases m : slot ((a : ZMod n)^h) = 0
  · rw [ite_eq_left m]
    symm
    apply Bool.eq_false_iff.mpr
    exact fun yes => match_prime (sound safe yes) eq lo lt m
  rw [ite_eq_right m,before hb eq lo lt check m]
  simp only [old,withPower,withCheck]
  split <;> rfl

/-- 仅当头两个请求分别是 2、3 且 3 可以直接认证时合并。其余完整回退。 -/
def select (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Report :=
  match l with
  | 2::3::xs =>
    if 6 ≤ n.size ∧ 6 ∣ n-1 ∧ 0 < a ∧ a < n ∧ auth 3 = true
    then run auth n a xs ((n-1)/6) else test auth n a l
  | _ => test auth n a l

theorem select_eq (safe : ∀ q, auth q = true → Nat.Prime q) :
    (select auth n a l).yes = (test auth n a l).yes := by
  unfold select
  split
  · split
    next ok =>
      obtain ⟨hb,dv,lo,lt,au⟩ := ok
      exact equivalent hb (Nat.mul_div_cancel' dv).symm lo lt au safe
    next => rfl
  · rfl

theorem short (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (h : ℕ) :
    Budget 1 (l.length+1) (run auth n a l h) := by
  rw [after]
  apply charge
  split
  · exact empty _ _
  next =>
    unfold rest
    have b := budget auth n a l (slot ((a:ZMod n)^h)*h) (slot ((a:ZMod n)^h)) 1 true
    refine ⟨b.none,b.unique,?_,by simpa [extra] using b.maxPow⟩
    intro q mem
    obtain ⟨ne,no⟩ := b.fresh q mem
    exact ⟨ne,fun dv => no (dv.trans (one_dvd _))⟩

end BitRace.ShortOrder.Prefix.Reuse.Sixth
