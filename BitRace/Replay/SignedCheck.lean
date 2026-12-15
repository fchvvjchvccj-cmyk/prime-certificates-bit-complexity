import BitRace.Replay.SignedTrack

/-! 可执行的按需正负根判据。允许奇合数请求，未经认证的新因子不能直接保留。
    允许平移参数来自已知的平方链，查表及保证这些幂的代价由实现支付。 -/

namespace BitRace.ShortOrder.Prefix.Shift

def walk (auth : ℕ → Bool) (n a : ℕ) (v : Cursor) (c : ZMod n) (l : List Move) : Bool :=
  if c = 0 then false
  else if Long n v.f then true
  else if Long n v.e then
    match l with
    | [] => false
    | m::tail =>
      if Valid v m then
        if m.q ∣ v.f then walk auth n a (up v m.q) c tail
        else
          let d := diff n a v m
          if d = 0 then walk auth n a (down v m.q) c tail
          else if auth m.q then walk auth n a (up v m.q) (c*d) tail
          else false
      else false
  else false

def check (auth : ℕ → Bool) (n a u s : ℕ) (l : List Move) : Bool :=
  if n = 2 then true
  else if 1 < n ∧ Odd n ∧ 0 < a ∧ a < n ∧ u*2^s = n-1 then
    match boot n a u s with
    | none => false
    | some v => walk auth n a v 1 l
  else false

variable {auth : ℕ → Bool} {n a u s p t j : ℕ}
  {v : Cursor} {c : ZMod n} {l : List Move}

theorem walk_sound (safe : ∀ q, auth q = true → Nat.Prime q)
    (hn : 1 < n) (ha : 0 < a) (g : Good n a v c) (yes : walk auth n a v c l = true) :
    n.Prime := by
  induction l generalizing v c with
  | nil =>
    rw [walk] at yes
    split at yes
    case isTrue => contradiction
    split at yes
    · exact g.pay hn ha (by assumption) (by assumption)
    · split at yes <;> contradiction
  | cons m l ih =>
    rw [walk] at yes
    split at yes
    case isTrue => contradiction
    split at yes
    · exact g.pay hn ha (by assumption) (by assumption)
    split at yes
    case isFalse => contradiction
    dsimp only at yes
    split at yes
    case isFalse => contradiction
    next ok =>
      split at yes
      next dup => exact ih (g.duplicate dup ok.2.2.2.1) yes
      split at yes
      next hit => exact ih (g.drop hn ok hit) yes
      split at yes
      next good => exact ih (g.keep (safe _ good) ok.2.2.2.1 (vote g hn ok).1) yes
      next => contradiction

theorem sound (safe : ∀ q, auth q = true → Nat.Prime q) (ok : check auth n a u s l = true) :
    n.Prime := by
  rw [check] at ok
  split at ok
  next h => rw [h]; exact Nat.prime_two
  split at ok
  case isFalse => contradiction
  next h =>
    split at ok
    case h_1 => contradiction
    next v root =>
      obtain ⟨hn,odd,ha,_,eq⟩ := h
      exact walk_sound safe hn ha (boot_good odd eq root) ok

/-- 每次直接取 b=0、j=1，即可将奇部列表转换为合法请求。 -/
def direct (q : ℕ) : Move := ⟨q,1,0⟩

def Source (auth : ℕ → Bool) (l : List Move) :=
  ∀ m ∈ l, m.q.Prime ∧ Odd m.q ∧ m.j.Coprime m.q ∧ auth m.q = true

def mass (l : List Move) := (l.map Move.q).prod

theorem mass_cons (m : Move) (l : List Move) : mass (m::l) = m.q * mass l := rfl

theorem big_enough (u : ℕ) (hu : u ≤ 2^j)
    (gt : 2^((p.size+1)/2+j) < v.e) (rep : v.e = v.f*u) : Long p v.f := by
  by_contra bad
  have low : v.f < 2^((p.size+1)/2) := Nat.size_le.mp (le_of_not_gt bad)
  rw [rep,pow_add] at gt
  exact gt.not_ge (Nat.mul_le_mul low.le hu)

theorem allowed {m : Move} (hq : 1 < m.q) (odd : Odd m.q)
    (cop : m.j.Coprime m.q) (rep : v.e = v.f*(t*mass (m::l))) : Valid v m := by
  have hd : v.f*m.q ∣ v.e := by
    rw [rep,mass_cons]
    exact ⟨t*mass l,by ring⟩
  have unit : m.q.Coprime (stride v.neg) := by
    cases v.neg
    · exact Nat.coprime_one_right _
    · exact (Nat.coprime_two_left.mpr odd).symm
  exact ⟨hq,odd,unit.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hd),hd,cop⟩

theorem walk_complete (hp : n.Prime) (g : Good n a v c) (ne : c ≠ 0)
    (base : t ≤ 2^j) (strong : 2^((n.size+1)/2+j) < orderOf (a : ZMod n))
    (src : Source auth l) (rep : v.e = v.f*(t*mass l)) : walk auth n a v c l = true := by
  let : Fact n.Prime := ⟨hp⟩
  induction l generalizing v c with
  | nil =>
    have pos : 0 < v.e := Nat.pos_of_dvd_of_pos g.exponent (by have := hp.one_lt; omega)
    have gt := strong.trans_le (Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one (total g.root)))
    have done := big_enough t base gt (by simpa [mass] using rep)
    rw [walk,ite_eq_right ne,ite_eq_left done]
  | cons m l ih =>
    have pos : 0 < v.e := Nat.pos_of_dvd_of_pos g.exponent (by have := hp.one_lt; omega)
    have gt := strong.trans_le (Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one (total g.root)))
    have long : Long n v.e := Nat.lt_size.mpr
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (n.size+1)/2 ≤ (n.size+1)/2+j)).trans gt.le)
    obtain ⟨hi,odd,co,ok⟩ := src m List.mem_cons_self
    have valid := allowed hi.one_lt odd co rep
    have tail : Source auth l := fun w hw => src w (List.mem_cons_of_mem _ hw)
    have uprep : (up v m.q).e = (up v m.q).f*(t*mass l) := by
      change v.e = v.f*m.q * (t*mass l)
      rw [rep,mass_cons]; ring
    rw [walk,ite_eq_right ne]
    split
    · rfl
    split
    next dup => exact ih (g.duplicate dup valid.2.2.2.1) ne tail uprep
    dsimp only
    split
    next zero =>
      apply ih (g.drop hp.one_lt valid zero) ne tail
      apply Nat.eq_of_mul_eq_mul_right hi.pos
      rw [down_eq valid.2.2.1,rep,mass_cons]
      change v.f * _ = v.f * _ * _
      ring
    next nz =>
      exact ih (g.keep hi valid.2.2.2.1 (vote g hp.one_lt valid).1)
        (mul_ne_zero ne nz) tail uprep


/-- 与按需版相同的高阶充分条件。分解可以根据实际底数选择。 -/
theorem complete (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (lt : a < p)
    (eq : u*2^s = p-1) (base : t ≤ 2^j)
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p))
    (src : Source auth l) (supply : u = t*mass l) : check auth p a u s l = true := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := boot_complete hp ha lt eq
  rw [check]
  split
  · rfl
  rw [ite_eq_left (show 1 < p ∧ Odd p ∧ 0 < a ∧ a < p ∧ u*2^s = p-1 from
    ⟨hp.one_lt,ho,ha,lt,eq⟩),hv]
  have r := (opened hv).1
  rw [supply] at r
  exact walk_complete hp (boot_good ho eq hv) one_ne_zero base strong src r

end BitRace.ShortOrder.Prefix.Shift
