import LucasNorm

/-! 首尾两块给出范数候选。中段任意非零块均使本次识别失效。 -/
namespace BitRace.EF.Criterion.LucasEnds
open BitRace.Replay Sweep MulDigit LucasNorm BitRace.PowerClass
open LucasSweep (Full)
variable {K n x M : ℕ}

abbrev Memory (K : ℕ) := Option (Digit K) × Digit K × Bool

def start (K : ℕ) : Memory K := (none,digit K 0,true)

def update (q : Memory K) (z : Digit K) : Memory K :=
  match q.1 with
  | none => (some z,digit K 0,true)
  | some a => (some a,z,q.2.2 && decide (q.2.1.val = 0))

def scan (d : Full K) (w : Mont.Ext K) (q : Memory K) (c : Column (Mont.wide K)) :=
  update q (BitRace.Frame.Watch.digitN d w c)

def low (q : Memory K) := (q.1.getD (digit K 0)).val
def high (q : Memory K) := q.2.1.val
def value (q : Memory K) := low q + (2^K)^8 * high q
def rootX (q : Memory K) := (2^K)^4 * (high q).sqrt
def rootY (q : Memory K) := (low q / 19).sqrt

variable (d : Full K) (w : Mont.Ext K)

private theorem step (m n x : ℕ) (q : Memory K) :
    (BitRace.Frame.ready d w (m+1) n x).foldl (scan d w) q =
      (BitRace.Frame.ready d w m (n/2^K) (x/2^K)).foldl (scan d w)
        (update q (digit K n)) := by
  unfold BitRace.Frame.ready
  rw [Mont.sheet_cons,List.foldl_cons]
  simp [scan,BitRace.Frame.Watch.digitN,lane]

private theorem split_zero (n b m : ℕ) :
    n % b^(m+1) = 0 ↔ n % b = 0 ∧ (n/b) % b^m = 0 := by
  rw [pow_succ',← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, (Nat.dvd_div_iff_mul_dvd (dvd_trans
      (dvd_mul_right _ _) h)).mpr h⟩
  · rintro ⟨a,c⟩
    exact (Nat.dvd_div_iff_mul_dvd a).mp c

private theorem tail (m n x : ℕ) (a z : Digit K) (ok : Bool) :
    (BitRace.Frame.ready d w (m+1) n x).foldl (scan d w) (some a,z,ok) =
      (some a,digit K (n/(2^K)^m),ok && decide (z.val=0) && decide (n%(2^K)^m=0)) := by
  induction m generalizing n x z ok with
  | zero =>
    rw [step]
    simp [BitRace.Frame.ready,Mont.sheet,rows,Mont.digits,Sweep.attach,update,Nat.mod_one]
  | succ m ih =>
    rw [step]
    simp only [update,ih,Nat.div_div_eq_div_mul]
    have aux : decide (n%(2^K)^(m+1)=0) =
        (decide (n%2^K=0) && decide (n/2^K%(2^K)^m=0)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,split_zero]
    rw [aux,pow_succ' (2^K)]
    simp only [digit,Bool.and_assoc]
    rfl

def memory (n x : ℕ) := (BitRace.Frame.ready d w 9 n x).foldl (scan d w) (start K)

theorem result (n x : ℕ) : memory d w n x =
    (some (digit K n),digit K (n/(2^K)^8),decide ((n/2^K)%(2^K)^7=0)) := by
  unfold memory
  rw [step d w 8]
  simp only [start,update,tail,Nat.div_div_eq_div_mul]
  rw [← pow_succ' (2^K)]
  simp [digit]

theorem recovered (hn : n < (2^K)^9) (ok : (memory d w n x).2.2 = true) :
    value (memory d w n x) = n := by
  rw [result] at ok ⊢
  have mid : (n/2^K)%(2^K)^7=0 := of_decide_eq_true ok
  have hi : n/(2^K)^8 < 2^K := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [← pow_succ'])
  have hm := Nat.mod_add_div (n/2^K) ((2^K)^7)
  rw [mid,zero_add,Nat.div_div_eq_div_mul] at hm
  simp only [value,low,high,Option.getD_some,digit,Nat.mod_eq_of_lt hi]
  rw [pow_succ' (2^K) 7,mul_assoc,hm,Nat.mod_add_div]

theorem ninth (cop : n.Coprime 19) : 9 ∣ period n 19 ↔ (n%19)^6%19 ≠ 1 := by
  have hd : period n 19 ∣ 18 := by
    rw [unit_period cop]
    have h := orderOf_dvd_natCard (ZMod.unitOfCoprime n cop)
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime (by decide)] at h
    exact h
  have he : period n 19 ∣ 6 ↔ (n%19)^6%19 = 1 := by
    rw [period,orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow,← Nat.cast_one (R := ZMod 19),
      ZMod.natCast_eq_natCast_iff]
    simp [Nat.ModEq,Nat.pow_mod]
  rw [ne_eq,← he]
  have top := Nat.le_of_dvd (by decide : 0 < 18) hd
  have test : ∀ t : Fin 19, t.val ∣ 18 → (9 ∣ t.val ↔ ¬ t.val ∣ 6) := by decide
  exact test ⟨period n 19,by omega⟩ hd

/-- 用六次幂的有限余数检验代替求阶。两个块均来自实际输入。 -/
def check (n x y : ℕ) := decide (n=x^2+19*y^2 ∧ 1<n ∧ Nat.Coprime (2*y) n ∧
  n.Coprime 19 ∧ (n%19)^6%19 ≠ 1)

theorem checked {y : ℕ} : check n x y = true ↔ Valid n x y := by
  rw [check,decide_eq_true_eq]
  constructor
  · rintro ⟨eq,h,u,c,p⟩
    exact ⟨eq,h,u,c,(ninth c).mpr p⟩
  · intro h
    exact ⟨h.norm,h.large,h.unit,h.cop,(ninth h.cop).mp h.order⟩

def admit (q : Memory K) : Bool := q.2.2 && check (value q) (rootX q) (rootY q)

theorem valid (hn : n < (2^K)^9) :
    admit (memory d w n x) = true ↔
      (memory d w n x).2.2 = true ∧ Valid n (rootX (memory d w n x)) (rootY (memory d w n x)) := by
  simp only [admit,Bool.and_eq_true,checked]
  exact and_congr_right fun h => by rw [recovered d w hn h]

theorem generate {a b : ℕ} (lo : 19*b^2 < 2^K) (hi : a^2 < 2^K)
    (eq : n = 19*b^2+(2^K)^8*a^2) (x : ℕ) :
    let q := memory d w n x
    q.2.2 = true ∧ rootX q = (2^K)^4*a ∧ rootY q = b := by
  have hk : 0 < 2^K := by positivity
  have hlo := lo.trans_le (Nat.le_self_pow (by decide : 8 ≠ 0) (2^K))
  have h₁ : n/2^K = (2^K)^7*a^2 := by
    rw [eq,pow_succ' (2^K) 7,mul_assoc,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt lo,zero_add]
  have h₂ : n%(2^K) = 19*b^2 := by
    rw [eq,pow_succ' (2^K) 7,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
  have h₃ : n/(2^K)^8 = a^2 := by
    rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlo,zero_add]
  rw [result]
  simp [rootX,rootY,high,low,digit,h₁,h₂,h₃,Nat.mod_eq_of_lt hi]

end BitRace.EF.Criterion.LucasEnds
