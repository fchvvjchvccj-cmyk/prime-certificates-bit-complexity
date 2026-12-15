import BitRace.Replay.TowerRead

/-! 输入为奇数时，由第二位决定递推类型，无须预知长度或递推层数。 -/
namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K n s : ℕ} {S : Type} (e : Lane K ≃ Column (width K))
  (go : Bool → Bool → S) (P : S → Cmd S) {tree : Tree}

def mode (n : ℕ) := decide (n%4=3)
def base (v : Bool) := if v then 3 else 2
def addend (v : Bool) := if v then 4 else 0
def offset (v : Bool) := if v then 2 else 1
def target (n : ℕ) := n-offset (mode n)

abbrev Panel (K : ℕ) (S : Type) := Bool ⊕ Bool × (Load.State K ⊕ Board K S)

def loadAt (v : Bool) (q : Load.State K) : Panel K S := .inr (v,.inl q)
def calcAt (v : Bool) (q : Board K S) : Panel K S := .inr (v,.inr q)

def route {T : Type} (f : S → T) : Cmd S → Cmd T
  | .halt v => .halt v
  | .read j => .read (fun o => f (j o))
  | .toss j => .toss (fun v => f (j v))
  | .putA v q => .putA v (f q)
  | .putB v q => .putB v (f q)
  | .getA j => .getA (fun o => f (j o))
  | .getB j => .getB (fun o => f (j o))

def panel : Panel K S → Cmd (Panel K S)
  | .inl false => .read (fun _ => .inl true)
  | .inl true => .read (fun o => loadAt (o.getD false) (.start (o.getD false)))
  | .inr (v,.inl q) => Load.code e (base v) (addend v) (offset v) (loadAt v)
      (calcAt v (.inl (again K))) q
  | .inr (v,.inr q) => route (calcAt v) (code e (addend v) (go v) P q)

theorem routed (v : Bool) {q : Board K S} {u a b : Bits}
    (r : Runs (code e (addend v) (go v) P) q u a b tree) :
    Runs (panel e go P) (calcAt v q) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [calcAt,panel,h];rfl)
  | read h _ ih => exact .read (by rw [calcAt,panel,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [calcAt,panel,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [calcAt,panel,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [calcAt,panel,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [calcAt,panel,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [calcAt,panel,h];rfl) ih

theorem header (hn : 5<n) (odd : n%2=1) :
    n.bits = [true,mode n] ++ (n/4).bits := by
  let m := n/4
  have pos : 0 < m := by unfold m;omega
  have eq : n=Nat.bit true (Nat.bit (mode n) m) := by
    by_cases t : n%4=3 <;> simp [Nat.bit_val,mode,m,t] <;> omega
  have g := congrArg Nat.bits eq
  rw [Nat.bits_append_bit _ true (by simp),Nat.bits_append_bit _ _ (by omega)] at g
  exact g

def loadPrice (K b : ℕ) := b+3+4*(width K+1)*(b/K+1)

def space (K b : ℕ) := 2*(b/K+1)

theorem settings (v : Bool) (hk : 3≤K) :
    2≤base v ∧ base v+addend v < 2^K ∧ addend v ≤ 4 ∧ base v+offset v ≤ 5 := by
  have lo : 8≤2^K := Nat.pow_le_pow_right (by decide : 0<2) hk
  cases v <;> simp [base,addend,offset] <;> omega

theorem load (hk : 3≤K) (hn : 5<n) (odd : n%2=1)
    (r : Runs (code e (addend (mode n)) (go (mode n)) P) (.inl (again K)) []
      (stack (ready e (space K n.size) (addend (mode n)) (base (mode n)) (target n)) []) [] tree) :
    Runs (panel e go P) (.inl false) n.bits [] [] (timed (loadPrice K n.size) tree) := by
  let v := mode n
  let l := (n/4).bits
  have eq : n.bits=[true,v]++l := header hn odd
  have len : n.size=2+l.length := by rw [←Nat.size_eq_bits_len,eq];simp;omega
  have hw : Load.Wired e (base v) (addend v) (offset v) (panel e go P) (loadAt v)
      (calcAt v (.inl (again K))) := fun _ => rfl
  have ok : Load.low true (offset v) ≤ Frame.val ([true,v]++l)%2^K := by
    rw [←eq,Frame.decode_bits]
    have m : 4 ∣ 2^K := pow_dvd_pow 2 (by omega : 2≤K)
    have t := Nat.mod_mod_of_dvd n m
    simp [Load.low,offset,v,mode]
    split <;> omega
  have out := routed e go P v r
  have rd := Load.collect hw (settings v hk).2.1 true 0 [true,v] l
    (by simp;omega) ok (b:=[]) (tree:=tree) (by
      rw [←eq]
      simpa [Load.cells,Frame.count,Load.low,Frame.decode_bits,Nat.size_eq_bits_len,
        space,ready,frame,target,v,Nat.mod_one] using out)
  have price : loadPrice K n.size=Load.ticks K [true,v] l []+1+1+1 := by
    rw [Load.ticks,←eq,Frame.count,Nat.size_eq_bits_len n,loadPrice,List.length_nil];omega
  rw [price,eq,timed_succ,timed_succ,timed_succ]
  exact .read (by rw [panel]) (.read (by rw [panel]) (.putA (hw (.start v)) rd))

end BitRace.Tower
