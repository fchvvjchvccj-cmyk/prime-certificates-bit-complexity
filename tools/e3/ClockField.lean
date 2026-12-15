import tools.e3.ClockBridge
namespace BitRace.Replay.Composite.ClockField
open BitRace.EF.Criterion Sweep LucasSweep Third
open BitRace.Frame (buf buf_val val val_cons parts)

variable {A : Type} {P : A → Cmd A} {K R : ℕ} [NeZero R]

def Exact (P : A → Cmd A) (s : A) (u a b : Bits) (t : ℕ) (f : Bits → Bool) :=
  ∃ y, Runs P s u a b y ∧ (∀ c, y.time c ≤ t) ∧
    (∀ c, y.accept c = true ↔ c.length=u.length ∧ f c=true)

variable {d : Codec K} {i : Front K R → A} {core : A}
    (conn : ∀ q, P (i q)=front d i core q)
    {u a b : Bits} {t : ℕ} {f : Bits → Bool}

include conn
theorem write (g : Option (Test R)) (l : Bits) (hl : l.length ≤ room K)
    (h : Exact P (i (sendTo g [])) u a (l.reverse++b) t f) :
    Exact P (i (sendTo g l)) u a b (l.length+t) f := by
  induction l generalizing b with
  | nil => simpa using h
  | cons w l ih =>
    simp only [List.length_cons] at hl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    obtain ⟨tree,r,ok,acc⟩ := ih (by omega) h
    refine ⟨.tick tree,.putB (by rw [sendTo,conn,front,buf_val (by omega : l.length ≤ room K)]) r,?_,acc⟩
    intro c
    specialize ok c
    rw [Tree.time,List.length_cons]
    omega

theorem reverse (l : Bits) (h : Exact P core u (l.reverse++a) [] t f) :
    Exact P (i .rev) u a l (2*l.length+1+t) f := by
  induction l generalizing a with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at h
    obtain ⟨tree,r,ok,acc⟩ := h
    refine ⟨.tick tree,.getB (j:=fun w => match w with | none => core | some z => i (.put z))
      (conn _) r,?_,acc⟩
    intro c
    specialize ok c
    rw [Tree.time,List.length_nil]
    omega
  | cons w l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    obtain ⟨tree,r,ok,acc⟩ := ih h
    refine ⟨.tick (.tick tree),.getB
      (j:=fun v => match v with | none => core | some z => i (.put z))
      (conn _) (.putA (conn (.put w)) r),?_,acc⟩
    intro c
    specialize ok c
    simp only [Tree.time,List.length_cons]
    omega

theorem field {s : Test R} (hk : 0 < K) (v x : Bits) (hv : v.length < K) (hx : x.length=v.length)
    (F : Bits → Bool) (tp : 0 < t)
    (r : ∀ l : Bits, l.length=u.length → evalAt s (val u) = 1 →
      Exact P (i .rev) [] [] ((stack (ready d (steps K (v++u).length)
        (val (x++l)) (val (v++u))) []).reverse++b) t (fun _ => F (x++l)))
    (skip : evalAt s (val u) ≠ 1 → ∀ l : Bits, l.length=u.length → F (x++l)=true) :
    Exact P (i (rdPC s v x)) u [] b
      (2*u.length+1+((bits K+1)*steps K (v++u).length+1)+t) (fun l => F (x++l)) := by
  induction u generalizing s v x b F with
  | nil =>
    have e : evalAt s (val [])=s.1 := by simp [evalAt,val,StackSaving.prepend]
    by_cases hit : s.1=1
    · have h := r [] rfl (e.trans hit)
      simp only [List.append_nil] at h
      have l := stack_len d (steps K v.length) (val x) (val v)
      have sz : steps K v.length ≤ 2 := by
        unfold steps
        have := (Nat.div_lt_iff_lt_mul hk).mpr (by omega : v.length+1<2*K)
        omega
      have le : (ended d v x).length ≤ room K := by
        rw [ended,l,room];nlinarith
      obtain ⟨tree,rc,ok,acc⟩ := write conn none _ le h
      refine ⟨.tick tree,.read (j:=fun w => i (inputNext d s (buf K v) (buf K x) w))
        (conn _) ?_,?_,?_⟩
      · simpa only [List.head?_nil,List.tail_nil,inputNext,ite_eq_left hit,buf_val hv.le,
          buf_val (by omega : x.length ≤ K)] using rc
      · intro c
        specialize ok c
        rw [ended,l] at ok
        simp only [Tree.time,List.length_nil,List.append_nil]
        omega
      · intro c
        cases c <;> simp [Tree.accept,acc]
    · have yes := skip (fun h => hit (e.symm.trans h)) [] rfl
      refine ⟨.tick (.halt true),.read (j:=fun w => i (inputNext d s (buf K v) (buf K x) w))
         (conn _) (.halt ?_),?_,?_⟩
      · simp only [List.head?_nil,inputNext,ite_eq_right hit,conn,front]
      · intro c; simp [Tree.time];omega
      · intro c;cases c <;> simp_all only [Tree.accept,List.isEmpty_nil,List.isEmpty_cons,
          Bool.and_true,Bool.and_false,List.length_nil,List.length_cons,Nat.succ_ne_zero,
          Bool.false_eq_true,false_and,true_and]
  | cons w u ih =>
    have up : evalAt (advance s w) (val u) = evalAt s (val (w::u)) := by
      rw [val_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      simp only [advance,evalAt];ring
    let T := 2*u.length+1+((bits K+1)*steps K (v++w::u).length+1)+t
    have sub (c : Bool) : Exact P (i (askNext d s v x w c)) u [] b T
        (fun l => F (x++c::l)) := by
      let a := v++[w]
      let m := x++[c]
      have same : m.length=a.length := by simp [m,a,hx]
      have av : v++w::u=a++u := by simp [a]
      have ax (l : Bits) : x++c::l=m++l := by simp [m]
      have sk : evalAt (advance s w) (val u) ≠ 1 → ∀ l : Bits, l.length=u.length → F (m++l)=true := by
        intro hh l hl
        rw [← ax]
        exact skip (by rwa [← up]) _ (by simp [hl])
      unfold T
      rw [askNext,av]
      split
      next full =>
        have ak : a.length=K := by simp [a,full]
        have mk := same.trans ak
        let line := true :: (Third.col d a m).val
        have ll : line.length=bits K+1 := by simp only [line,List.length_cons,(Third.col d a m).property]
        have e : steps K (a++u).length=steps K u.length+1 := by
          rw [steps,List.length_append,ak,show K+u.length+1=u.length+1+K by omega,
            Nat.add_div_right _ hk,steps]
        have h := ih (s:=advance s w) (b:=line.reverse++b) [] [] hk rfl (fun l => F (x++c::l))
        simp only [List.nil_append] at h
        have rr : Exact P (i (rdPC (advance s w) [] [])) u [] (line.reverse++b)
            (2*u.length+1+((bits K+1)*steps K u.length+1)+t) (fun l => F (x++c::l)) := by
          -- 归纳时保留高位未读部分的判定函数。
          apply h
          case skip => simpa only [ax] using sk
          intro l hl hit
          have z := r (c::l) (by simp [hl]) (up ▸ hit)
          rw [ax,av,e,ready,(parts a u ak).1,(parts m l mk).1,(parts a u ak).2,
            (parts m l mk).2,stack,layout] at z
          simpa only [stack,line,Third.col,List.cons_append,List.reverse_cons,List.reverse_append,List.append_assoc,
            List.singleton_append,ax] using z
        have q := write conn (some (advance s w)) line (by rw [ll,room];omega) rr
        rw [ll] at q
        rw [e,mul_add,mul_one]
        convert q using 1
        omega
      next small =>
        have less : a.length<K := by simp [a];omega
        simp only [ax,List.append_nil]
        apply ih a m less same F _ sk
        intro l hl hit
        have z := r (c::l) (by simp [hl]) (up ▸ hit)
        rw [av,ax] at z
        exact z
    obtain ⟨l,left,lok,la⟩ := sub false
    obtain ⟨j,right,rok,ra⟩ := sub true
    refine ⟨.tick (.fork l j),.read (j:=fun z => i (inputNext d s (buf K v) (buf K x) z))
      (conn _) (.toss (j:=fun c => i (askNext d s v x w c)) ?_ left right),?_,?_⟩
    · simp only [List.head?_cons,inputNext,conn,front,buf_val hv.le,buf_val (by omega : x.length ≤ K)]
    · intro c
      cases c with
      | nil => simp only [Tree.time,List.length_cons];omega
      | cons d l =>
        specialize lok l
        specialize rok l
        unfold T at *
        cases d <;> simp only [Tree.time,List.length_cons] <;> omega
    · intro c
      cases c with
      | nil => simp [Tree.accept]
      | cons d l => cases d <;> simp [Tree.accept,la,ra]

end BitRace.Replay.Composite.ClockField
