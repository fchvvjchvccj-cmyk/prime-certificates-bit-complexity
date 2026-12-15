import BitRace.Replay.Kept

/-! 只记因子身份的按需判据。可只缓存固定小集合，也可以把全部键存入工作栈。 -/

namespace BitRace.ShortOrder.Prefix.Memo

open EF.Criterion EF.Criterion.LargeOrder

def run (save auth : ℕ → Bool) (n a : ℕ) (l : List ℕ)
    (e f c : ℕ) (seen : Bool) (keys : List ℕ) : Report :=
  if Long n f then finish n a e c seen
  else if Long n e then
    match l with
    | [] => reject
    | q :: rest =>
      if 2 ≤ q ∧ q ∣ e ∧ f ∣ e / q then
        if q ∈ keys then run save auth n a rest e (f*q) c seen keys
        else
          let v := (Binary.compute n a (e/q)).1
          withPower (e/q) (if v = 1 then run save auth n a rest (e/q) f c true keys
            else withCheck q (if auth q then
              run save auth n a rest e (f*q) (accumulate n c v) seen (record save q keys)
              else reject))
      else reject
  else reject

def test (save auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Report :=
  if 0 < a ∧ a < n then run save auth n a l (n-1) 1 1 false [] else reject

variable {auth save : ℕ → Bool} {n a e f c s : ℕ} {l keys : List ℕ} {seen : Bool}

theorem run_refines (hn : 1 < n) (ha : 0 < a) (h : Known auth n a e c keys)
    (eq : n.Coprime c ↔ n.Coprime s) :
    Refines n a (run save auth n a l e f c seen keys) (scan auth n a l e f s seen) := by
  induction l generalizing e f c s seen keys with
  | nil =>
    rw [run,scan]
    split
    · exact finish_eq eq
    split <;> exact identical _ _ _
  | cons q l ih =>
    rw [run,scan]
    split
    · exact finish_eq eq
    split
    case isFalse => exact identical _ _ _
    simp only [Binary.value]
    split
    case isFalse => exact identical _ _ _
    next ok =>
      obtain ⟨hq,hd,_⟩ := ok
      split
      next hit =>
        obtain ⟨good,ne,preserve⟩ := h.hit hn hit hd
        rw [ite_eq_right ne,ite_eq_left good]
        have same : n.Coprime c ↔ n.Coprime (accumulate n s (a^(e/q)%n)) := by
          rw [combined hn ha]
          exact ⟨fun hc => ⟨eq.mp hc,preserve hc⟩,fun hs => eq.mpr hs.1⟩
        exact (ih h same).skip q (by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn])
      next =>
        split
        · exact (ih (h.lower (Nat.div_dvd_of_dvd hd)) eq).power _
        next ne =>
          split
          next good =>
            have same : n.Coprime (accumulate n c (a^(e/q)%n)) ↔
                n.Coprime (accumulate n s (a^(e/q)%n)) := by
              rw [combined hn ha,combined hn ha,eq]
            exact ((ih (h.insert hn ha hq (Nat.div_mul_cancel hd) good ne)
              same).check q).power _
          next => exact identical _ _ _

theorem refines (save auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) :
    Refines n a (test save auth n a l) (Prefix.test auth n a l) := by
  rw [test,Prefix.test]
  split
  next range => exact run_refines (by omega) range.1 (empty _ _ _ _ _) Iff.rfl
  next => exact identical _ _ _

theorem sound (safe : ∀ q, auth q = true → Nat.Prime q)
    (yes : (test save auth n a l).yes = true) : n.Prime :=
  Prefix.sound safe ((refines save auth n a l).same.symm.trans yes)

theorem long_request (yes : (test save auth n a l).yes = true) :
    PaidPower n a (test save auth n a l).powers := by
  have h := refines save auth n a l
  obtain ⟨d,mem,big,unit⟩ := Prefix.long_request (h.same.symm.trans yes)
  exact ⟨d,h.units _ mem unit,big,unit⟩


/-- 每个允许记住的因子只认证一次，连失败前缀也一样。 -/
theorem once (save auth : ℕ → Bool) (n a : ℕ) (l : List ℕ)
    (e f c : ℕ) (seen : Bool) (keys : List ℕ) :
    let xs := (run save auth n a l e f c seen keys).certify.filter save
    xs.Nodup ∧ ∀ q ∈ xs, q ∉ keys := by
  have stop (e c : ℕ) (seen : Bool) :
      (finish n a e c seen).certify = [] := by
    cases seen <;> simp [finish,withPower,pay,reject]
    split <;> simp
  induction l generalizing e f c seen keys with
  | nil =>
    rw [run]
    split
    · simp [stop]
    split <;> simp [reject]
  | cons q l ih =>
    rw [run]
    split
    · simp [stop]
    split
    case isFalse => simp [reject]
    simp only [withPower,withCheck]
    split
    case isFalse => simp [reject]
    split
    · exact ih _ _ _ _ _
    next fresh =>
      split
      · exact ih _ _ _ _ _
      split
      case isFalse =>
        cases hq : save q <;> simp [reject,hq,fresh]
      let c' := accumulate n c (Binary.compute n a (e/q)).1
      cases hq : save q
      · simpa only [List.filter_cons,hq,Bool.false_eq_true,ite_false,record] using
          ih e (f*q) c' seen keys
      · have h := ih e (f*q) c' seen (q::keys)
        simp only [List.filter_cons,hq,ite_true,record,List.nodup_cons]
        refine ⟨⟨fun hm => h.2 q hm List.mem_cons_self,h.1⟩,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · exact fresh
        · exact fun hk => h.2 x hm (List.mem_cons_of_mem _ hk)

theorem all_distinct (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) :
    (test (fun _ => true) auth n a l).certify.Nodup := by
  rw [test]
  split
  · simpa using (once (fun _ => true) auth n a l (n-1) 1 1 false []).1
  · exact List.nodup_nil

end BitRace.ShortOrder.Prefix.Memo
