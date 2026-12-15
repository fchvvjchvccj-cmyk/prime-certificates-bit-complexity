import RaceCreditSelect
import RaceDuoWord

/-! 一位表示一份或两份贡献。计数 r 偏移一位，零表示尚余一份，
    一表示刚好用完，二以上表示当前输入位还欠 r−1 份。 -/
namespace BitRace.OrbitEnd.Credit

def value : Bits → ℕ
  | [] => 0
  | a::xs => 1+a.toNat+value xs

def tape (L : List Packet) : Bits :=
  L.flatMap fun a => List.replicate a.bits a.twice ++ List.replicate a.bonus.toNat false

theorem append (a b : Bits) : value (a++b)=value a+value b := by
  induction a with
  | nil => simp [value]
  | cons x a ih => simp only [List.cons_append,value,ih];omega

theorem repeated (n : ℕ) (b : Bool) :
    value (List.replicate n b)=(if b then 2*n else n) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [List.replicate_succ,value,ih]
    cases b <;> simp <;> omega

theorem count (L : List Packet) : value (tape L)=total L := by
  induction L with
  | nil => simp [tape,total,value]
  | cons a L ih =>
    change value ((List.replicate a.bits a.twice ++ List.replicate a.bonus.toNat false) ++ tape L)
      = a.points+total L
    rw [append,append,repeated,repeated,ih]
    rfl

def clock (d r : ℕ) (a b : Bits) : ℕ :=
  if r≤1 then
    match b with
    | [] => 2
    | _::ys => clock d (r+d) a ys + 1
  else
    match a with
    | [] => 2
    | x::xs => clock d (r-(1+x.toNat)) xs b + 1
termination_by a.length+b.length
decreasing_by all_goals simp

def result (d r : ℕ) (a b : Bits) := decide (r+b.length*d≤value a+1)

theorem duration (d r : ℕ) (a b : Bits) : 2≤clock d r a b ∧
    clock d r a b ≤ a.length+b.length+2 ∧
    clock d r a b ≤ b.length+(r+b.length*d-1)+2 := by
  induction r,a,b using clock.induct d <;> rw [clock.eq_def] <;>
    simp_all only [ite_true,ite_false,List.length_cons,List.length_nil,Nat.succ_mul,zero_mul] <;>
    omega

theorem takeB {d r : ℕ} (a b : Bits) (x : Bool) :
    result d r a (x::b)=result d (r+d) a b := by
  simp only [result,List.length_cons,Nat.succ_mul]
  rw [show r+(b.length*d+d)=r+d+b.length*d by omega]

theorem takeA {d r : ℕ} (a b : Bits) (x : Bool) (hr : 1<r) :
    result d r (x::a) b=result d (r-(1+x.toNat)) a b := by
  simp only [result,value]
  have h : r+b.length*d≤1+x.toNat+value a+1 ↔ r-(1+x.toNat)+b.length*d≤value a+1 := by
    cases x <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  simp only [h]

end BitRace.OrbitEnd.Credit
