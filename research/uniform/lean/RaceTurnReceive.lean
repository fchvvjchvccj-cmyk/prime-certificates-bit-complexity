import RaceTurnEmit

/-! 定长阶证书的同步读入。截短或多余都在本段拒绝，不扫描任意长的尾串。 -/
namespace BitRace.PlusTrace.Turn.Receive

variable {k : ℕ} {P : Code k} {read check bad next : Fin (k+1)}
  {test right : Bool → Fin (k+1)} {left : Bool → Bool → Fin (k+1)}

structure Wired {k : ℕ} (P : Code k) (read check bad next : Fin (k+1))
    (test right : Bool → Fin (k+1)) (left : Bool → Bool → Fin (k+1)) : Prop where
  get : P read=(1,false,fun v => match v with | none => check | some d => test d)
  cert : ∀ d, P (test d)=(2,false,fun v => match v with | none => bad | some e => left d e)
  put : ∀ d e, P (left d e)=(3,d,fun _ => right e)
  save : ∀ e, P (right e)=(5,e,fun _ => read)
  endWord : P check=(2,false,fun v => if v.isNone then next else bad)
  reject : P bad=(0,false,fun _ => bad)

variable (h : Wired P read check bad next test right left)
include h

theorem step (d e : Bool) (x y a b : Bits) (t : ℕ) :
    loop P false (t+4) read (d::x) (e::y) a b [] =
    loop P false t read x y (d::a) (e::b) [] := by
  rw [loop_step,h.get]
  change loop P false (t+3) (test d) x (e::y) a b [] = _
  rw [loop_step,h.cert]
  change loop P false (t+2) (left d e) x y a b [] = _
  rw [loop_step,h.put]
  change loop P false (t+1) (right e) x y (d::a) b [] = _
  rw [loop_step,h.save]
  rfl

theorem full (x y a b : Bits) (eq : y.length=x.length) (t : ℕ) :
    loop P false (t+(4*x.length+2)) read x y a b [] =
    loop P false t next [] [] (x.reverse++a) (y.reverse++b) [] := by
  induction x generalizing y a b with
  | nil =>
    have := List.length_eq_zero_iff.mp eq
    subst y
    rw [List.length_nil,loop_step,h.get]
    change loop P false (t+1) check [] [] a b [] = _
    rw [loop_step,h.endWord]
    rfl
  | cons d x ih =>
    cases y with
    | nil => simp at eq
    | cons e y =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      rw [List.length_cons,show t+(4*(x.length+1)+2)=t+(4*x.length+2)+4 by omega,step h,
        ih y _ _ eq,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
      rfl

theorem mismatch (x y a b : Bits) (ne : y.length≠x.length) :
    let r := 4*min x.length y.length
    loop P false (r+3) read x y a b [] = some (false,[]) ∧
      loop P false (r+2) read x y a b [] = none := by
  induction x generalizing y a b with
  | nil =>
    cases y with
    | nil => contradiction
    | cons e y =>
      change loop P false 3 read [] (e::y) a b []=_ ∧ loop P false 2 read [] (e::y) a b []=_
      rw [loop_step,h.get,loop_step P false 1 read,h.get]
      change loop P false 2 check [] (e::y) a b []=_ ∧ loop P false 1 check [] (e::y) a b []=_
      rw [loop_step,h.endWord,loop_step P false 0 check,h.endWord]
      change loop P false 1 bad [] y a b []=_ ∧ loop P false 0 bad [] y a b []=_
      rw [loop_step,h.reject]
      exact ⟨rfl,rfl⟩
  | cons d x ih =>
    cases y with
    | nil =>
      simp only [List.length_nil,Nat.min_zero,mul_zero,zero_add]
      rw [loop_step,h.get,loop_step P false 1 read,h.get]
      change loop P false 2 (test d) x [] a b []=_ ∧ loop P false 1 (test d) x [] a b []=_
      rw [loop_step,h.cert,loop_step P false 0 (test d),h.cert]
      change loop P false 1 bad x [] a b []=_ ∧ loop P false 0 bad x [] a b []=_
      rw [loop_step,h.reject]
      exact ⟨rfl,rfl⟩
    | cons e y =>
      simp only [List.length_cons,Nat.succ.injEq,ne_eq] at ne
      simp only [List.length_cons,show min (x.length+1) (y.length+1)=min x.length y.length+1 by omega]
      rw [show 4*(min x.length y.length+1)+3=4*min x.length y.length+3+4 by omega,
        show 4*(min x.length y.length+1)+2=4*min x.length y.length+2+4 by omega,step h,step h]
      exact ih y _ _ ne

section Example
omit h

def ask (d : Bool) : Fin 12 := if d then 5 else 4
def keep (e : Bool) : Fin 12 := if e then 7 else 6
def put (d e : Bool) : Fin 12 := if d then (if e then 11 else 10) else (if e then 9 else 8)

-- 给后端保留地址 3，单独验证前端时该地址也拒绝。
def code : Code 11 := fun pc => match pc.val with
  | 0 => (1,false,fun v => match v with | none => 1 | some d => ask d)
  | 1 => (2,false,fun v => if v.isNone then 3 else 2)
  | 4 => (2,false,fun v => match v with | none => 2 | some e => put false e)
  | 5 => (2,false,fun v => match v with | none => 2 | some e => put true e)
  | 6 => (5,false,fun _ => 0)
  | 7 => (5,true,fun _ => 0)
  | 8 => (3,false,fun _ => 6)
  | 9 => (3,false,fun _ => 7)
  | 10 => (3,true,fun _ => 6)
  | 11 => (3,true,fun _ => 7)
  | _ => (0,false,fun _ => 2)

theorem wired : Wired code 0 1 2 3 ask keep put :=
  ⟨rfl,by intro d;cases d <;> rfl,by intro d e;cases d <;> cases e <;> rfl,
    by intro e;cases e <;> rfl,rfl,rfl⟩

theorem reject (n : ℕ) (z : Bits) (hne : z.length≠n.size) :
    let t := 4*min n.size z.length
    run 11 code false n z (t+3)=some (false,[]) ∧ run 11 code false n z (t+2)=none := by
  rw [← Nat.size_eq_bits_len] at hne
  simpa only [run_eq_loop,Nat.size_eq_bits_len] using mismatch wired n.bits z [] [] hne

end Example
end BitRace.PlusTrace.Turn.Receive
