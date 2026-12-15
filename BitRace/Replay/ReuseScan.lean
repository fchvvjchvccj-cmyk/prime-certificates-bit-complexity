import BitRace.Replay.ReuseBase

/-! A zero-test version of the adaptive scan. New nontrivial prime
factors are checked at most once. The first retained residue can validate
the original exponent without requesting that full power again. -/
namespace BitRace.ShortOrder.Prefix.Reuse

open EF.Criterion EF.Criterion.LargeOrder

def retain (auth : ℕ → Bool) (n q v : ℕ) (seen : Bool) (next : Unit → Report) :=
  if q = 2 then
    if seen || v == n-1 then next () else reject
  else withCheck q (if auth q then
    if seen then next () else withPower q (if confirm n q v then next () else reject)
    else reject)

theorem retain_iff (auth : ℕ → Bool) (n q v : ℕ) (seen : Bool) (next : Unit → Report) :
    (retain auth n q v seen next).yes = true ↔
      (q=2 ∨ auth q = true) ∧ (seen = true ∨ confirm n q v = true) ∧ (next ()).yes = true := by
  by_cases two : q=2
  · subst q
    cases seen <;> by_cases eq : v=n-1 <;> simp [retain,eq,confirm,reject]
  · cases seen <;> cases h : auth q <;> cases ck : confirm n q v <;>
      simp [retain,withPower,withCheck,reject,two,h,ck]

/-- No initial projection, no terminal gcd or main power. Repeated
factors can grow f without any authentication or modpow request. -/
def scan (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) : Report :=
  if c=0 then reject
  else if Long n f then ⟨seen,[],[],none⟩
  else if Long n e then
    match l with
    | [] => reject
    | q::rest =>
      if 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q then
        if q ∣ f then scan auth n a rest e (f*q) c seen
        else
          let v := (Binary.compute n a (e/q)).1
          withPower (e/q) (if v = 1 then scan auth n a rest (e/q) f c true
            else retain auth n q v seen fun _ =>
              scan auth n a rest e (f*q) (accumulate n c v) true)
      else reject
  else reject

def test (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Report :=
  if 0 < a ∧ a < n then scan auth n a l (n-1) 1 1 false else reject

variable {n a e f c q : ℕ} {seen : Bool} {l : List ℕ} {auth : ℕ → Bool}

theorem scan_sound (hn : 1 < n) (ha : 0 < a)
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (he : e ∣ n-1) (hf : f ∣ e) (hc : c < n)
    (unit : seen = true → a ^ e ≡ 1 [MOD n]) (van : Zero.Vanish n a e f c)
    (yes : (scan auth n a l e f c seen).yes = true) : n.Prime := by
  induction l generalizing e f c seen with
  | nil =>
    rw [scan] at yes
    split at yes
    case isTrue => contradiction
    next ne =>
      split at yes
      next big => exact Zero.nonzero hn ha he hf big (unit yes) van hc ne
      next => split at yes <;> contradiction
  | cons q l ih =>
    rw [scan] at yes
    split at yes
    case isTrue => contradiction
    next ne =>
      split at yes
      next big => exact Zero.nonzero hn ha he hf big (unit yes) van hc ne
      split at yes
      case isFalse => contradiction
      simp only [Binary.value,withPower] at yes
      split at yes
      case isFalse => contradiction
      next allow =>
        obtain ⟨_,dv,fd⟩ := allow
        have eq := Nat.div_mul_cancel dv
        have df := Nat.mul_dvd_mul_right fd q
        rw [eq] at df
        split at yes
        next repeatQ => exact ih he df hc unit (vanishes repeatQ van) yes
        have old : Zero.Vanish n a (e/q*q) f c := by rwa [eq]
        split at yes
        next hit =>
          have u : a^(e/q) ≡ 1 [MOD n] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
          exact ih ((Nat.div_dvd_of_dvd dv).trans he) fd hc (fun _ => u) (Zero.drop old fd) yes
        next miss =>
          obtain ⟨ok,confirmed,next⟩ := (retain_iff _ _ _ _ _ _).mp yes
          have prime := ok.elim (fun t => t.symm ▸ Nat.prime_two) (safe q)
          have u : a^e ≡ 1 [MOD n] := by
            rcases confirmed with hs | hp
            · exact unit hs
            · have hi := ascends hn (checked hn hp)
              rwa [eq] at hi
          have v := Zero.keep hn ha prime old
          rw [eq] at v
          exact ih he df (Nat.mod_lt _ (by omega)) (fun _ => u) v next

theorem sound (safe : ∀ q, auth q = true → Nat.Prime q)
    (h : (test auth n a l).yes = true) : n.Prime := by
  rw [test] at h
  split at h
  next valid =>
    exact scan_sound (by omega) valid.1 safe (dvd_refl _) (one_dvd _) (by omega)
      (by simp) (fun _ hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim) h
  next => contradiction

end BitRace.ShortOrder.Prefix.Reuse
