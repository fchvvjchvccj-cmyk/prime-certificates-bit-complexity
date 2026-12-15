import tools.e3.QuartBill
import BitRace.Replay.FrameReader
import BitRace.Replay.Simulation

/-! 低位先读，每位询问一次证书，块满即写乙栈。空读反转后直接进入平方。 -/
namespace BitRace.Replay.Composite.Third
open BitRace.EF.Criterion Sweep MulDigit LucasSweep
open BitRace.Frame (buf buf_val val val_cons parts)
variable {K R : ℕ}

def room (K : ℕ) := 2*(bits K+1)+1
abbrev Test (R : ℕ) := ZMod R × ZMod R
def evalAt (s : Test R) (x : ZMod R) := s.1+s.2*x
def advance (s : Test R) (w : Bool) : Test R := (s.1+s.2*w.toNat,s.2*2)
def steps (K l : ℕ) := (l+1)/K+1

noncomputable section
inductive Front (K R : ℕ) [NeZero R] where
  | rd (s : Test R) (v x : Buffer K)
  | ask (s : Test R) (v x : Buffer K) (w : Bool)
  | wr (s : Option (Test R)) (w : Bool) (l : Buffer (room K))
  | rev
  | put (w : Bool)
  | out (ok : Bool)
  deriving Fintype
end

variable [NeZero R]
def sendTo (s : Option (Test R)) : Bits → Front K R
  | [] => match s with
    | none => .rev
    | some t => .rd t (buf K []) (buf K [])
  | w::l => .wr s w (buf (room K) l)

def col (d : Codec K) (v x : Bits) : Column (bits K) :=
  d (digit K (val x),digit K (val v),0,false)
def ended (d : Codec K) (v x : Bits) :=
  stack (ready d (steps K v.length) (val x) (val v)) []
def rdPC (s : Test R) (v x : Bits) : Front K R := .rd s (buf K v) (buf K x)

def askNext (d : Codec K) (s : Test R) (v x : Bits) (w c : Bool) : Front K R :=
  if v.length+1=K then sendTo (some (advance s w)) (true :: (col d (v++[w]) (x++[c])).val)
  else rdPC (advance s w) (v++[w]) (x++[c])

def inputNext (d : Codec K) (s : Test R) (v x : Buffer K) : Option Bool → Front K R
  | some w => .ask s v x w
  | none => if s.1 = 1 then sendTo none (ended d v.val x.val) else .out true

variable {A : Type}
def front (d : Codec K) (i : Front K R → A) (startSq : A) : Front K R → Cmd A
  | .rd s v x => .read (fun w => i (inputNext d s v x w))
  | .ask s v x w => .toss (fun c => i (askNext d s v.val x.val w c))
  | .wr s w l => .putB w (i (sendTo s l.val))
  | .rev => .getB (fun w => match w with | none => startSq | some z => i (.put z))
  | .put w => .putA w (i .rev)
  | .out ok => .halt ok

def Rejects (P : A → Cmd A) (s : A) (u a b : Bits) (t : ℕ) : Prop :=
  ∃ tree, Runs P s u a b tree ∧ ∀ c, tree.accept c=false ∧ tree.time c ≤ t

variable {P : A → Cmd A} {d : Codec K} {i : Front K R → A} {core : A}
    (conn : ∀ q, P (i q)=front d i core q)
    {s : Test R} {u a b : Bits} {t : ℕ}

include conn
theorem writeBits (g : Option (Test R)) (l : Bits) (hl : l.length ≤ room K)
    (h : Rejects P (i (sendTo g [])) u a (l.reverse++b) t) :
    Rejects P (i (sendTo g l)) u a b (l.length+t) := by
  induction l generalizing b with
  | nil => simpa using h
  | cons w l ih =>
    simp only [List.length_cons] at hl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    obtain ⟨tree,r,ok⟩ := ih (by omega) h
    refine ⟨.tick tree,.putB (by rw [sendTo,conn,front,buf_val (by omega : l.length ≤ room K)]) r,?_⟩
    intro c
    specialize ok c
    simp only [Tree.accept,Tree.time,List.length_cons]
    exact ⟨ok.1,by omega⟩

theorem reverseBits (l : Bits) (h : Rejects P core u (l.reverse++a) [] t) :
    Rejects P (i .rev) u a l (2*l.length+1+t) := by
  induction l generalizing a with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at h
    obtain ⟨tree,r,ok⟩ := h
    refine ⟨.tick tree,.getB (j:=fun w => match w with | none => core | some z => i (.put z))
      (conn _) r,?_⟩
    intro c
    specialize ok c
    simp only [Tree.accept,Tree.time,List.length_nil]
    exact ⟨ok.1,by omega⟩
  | cons w l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    obtain ⟨tree,r,ok⟩ := ih h
    refine ⟨.tick (.tick tree),.getB
      (j:=fun v => match v with | none => core | some z => i (.put z))
      (conn _) (.putA (conn (.put w)) r),?_⟩
    intro c
    specialize ok c
    simp only [Tree.accept,Tree.time,List.length_cons]
    exact ⟨ok.1,by omega⟩

omit conn in
theorem stack_len (d : Codec K) (N z n : ℕ) :
    (stack (ready d N z n) []).length = (bits K+1)*N+1 := by
  have h : (layout (ready d N z n)).length = (bits K+1)*N := by
    induction N generalizing z n with
    | zero => simp [ready,layout]
    | succ N ih =>
      simp only [ready,layout,List.length_cons,List.length_append,(d (digit K z, digit K n,0,false)).property,ih,mul_add,mul_one]
      omega
  simp [stack,h]

theorem field (hk : 0 < K) (v x : Bits) (hv : v.length < K) (hx : x.length=v.length)
    (hit : evalAt s (val u) = 1)
    (r : ∀ l : Bits, l.length = u.length →
      Rejects P (i .rev) [] [] ((stack (ready d (steps K (v++u).length)
        (val (x++l)) (val (v++u))) []).reverse++b) t) :
    Rejects P (i (rdPC s v x)) u [] b
      (2*u.length+1+((bits K+1)*steps K (v++u).length+1)+t) := by
  induction u generalizing s v x b with
  | nil =>
    have h := r [] rfl
    simp only [List.append_nil] at h
    have l := stack_len d (steps K v.length) (val x) (val v)
    have sz : steps K v.length ≤ 2 := by
      unfold steps
      have := (Nat.div_lt_iff_lt_mul hk).mpr (by omega : v.length+1<2*K)
      omega
    have le : (ended d v x).length ≤ room K := by
      rw [ended,l,room]
      nlinarith
    obtain ⟨tree,rc,ok⟩ := writeBits conn none _ le h
    have eq : s.1=1 := by simpa [evalAt,val,StackSaving.prepend] using hit
    refine ⟨.tick tree,.read (j:=fun w => i (inputNext d s (buf K v) (buf K x) w))
      (conn _) ?_,?_⟩
    · simpa only [List.head?_nil,List.tail_nil,inputNext,ite_eq_left eq,buf_val hv.le,
        buf_val (by omega : x.length ≤ K)] using rc
    intro c
    specialize ok c
    rw [ended,l] at ok
    simp only [Tree.time,Tree.accept,List.length_nil,List.append_nil]
    exact ⟨ok.1,by omega⟩
  | cons w u ih =>
    have up : evalAt (advance s w) (val u)=1 := by
      rw [val_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hit
      unfold evalAt at *
      simp only [advance]
      linear_combination hit
    have sub (c : Bool) : Rejects P (i (askNext d s v x w c)) u [] b
        (2*u.length+1+((bits K+1)*steps K (v++w::u).length+1)+t) := by
      let a := v++[w]
      let f := x++[c]
      have same : f.length=a.length := by simp [f,a,hx]
      have av : v++w::u=a++u := by simp [a]
      have ax (l : Bits) : x++c::l=f++l := by simp [f]
      rw [askNext,av]
      split
      next full =>
        have avk : a.length=K := by simp [a,full]
        have fxk := same.trans avk
        let line := true :: (col d a f).val
        have ll : line.length=bits K+1 := by simp only [line,List.length_cons,(col d a f).property]
        have e : steps K (a++u).length=steps K u.length+1 := by
          rw [steps,List.length_append,avk,show K+u.length+1=u.length+1+K by omega,
            Nat.add_div_right _ hk,steps]
        have h := ih (s:=advance s w) (b:=line.reverse++b) [] [] hk rfl up
        simp only [List.nil_append] at h
        have rr : Rejects P (i (rdPC (advance s w) [] [])) u [] (line.reverse++b)
            (2*u.length+1+((bits K+1)*steps K u.length+1)+t) := by
          apply h
          intro l hl
          have z := r (c::l) (by simp [hl])
          rw [ax,av,e,ready,(parts a u avk).1,(parts f l fxk).1,(parts a u avk).2,
            (parts f l fxk).2,stack,layout] at z
          change Rejects P _ _ _ ((true :: ((col d a f).val ++ layout _ ) ++ [false]).reverse ++ b) _ at z
          simpa only [stack,line,List.cons_append,List.reverse_cons,List.reverse_append,List.append_assoc,
            List.singleton_append] using z
        have q := writeBits conn (some (advance s w)) line
          (by rw [ll,room];omega) (t:=2*u.length+1+((bits K+1)*steps K u.length+1)+t) rr
        rw [ll] at q
        rw [e,mul_add,mul_one]
        convert q using 1
        omega
      next small =>
        have less : a.length<K := by simp [a];omega
        exact ih a f less same up (fun l hl => by
          have z := r (c::l) (by simp [hl])
          rw [av,ax] at z
          exact z)
    obtain ⟨l,left,lok⟩ := sub false
    obtain ⟨j,right,rok⟩ := sub true
    refine ⟨.tick (.fork l j),.read (j:=fun z => i (inputNext d s (buf K v) (buf K x) z))
      (conn _) (.toss (j:=fun c => i (askNext d s v x w c)) ?_ left right),?_⟩
    · simp only [List.head?_cons,inputNext,conn,front,buf_val hv.le,buf_val (by omega : x.length ≤ K)]
    intro l
    cases l with
    | nil => simp only [Tree.time,Tree.accept,List.length_cons];exact ⟨trivial,by omega⟩
    | cons c cs =>
      specialize lok cs
      specialize rok cs
      cases c <;> simp only [Tree.time,Tree.accept,List.length_cons]
      · exact ⟨lok.1,by omega⟩
      exact ⟨rok.1,by omega⟩

end BitRace.Replay.Composite.Third
