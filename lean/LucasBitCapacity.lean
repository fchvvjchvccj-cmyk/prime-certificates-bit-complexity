import LucasBitReplay
import LucasOrbitCuts

/-! 以固定长度消息给出非标准表示的高位清单容量。记录的是可见前缀，
并不声称副栈所有位都必须付费读取。 -/
namespace BitRace.Replay.LucasBit
open BitRace.EF.Criterion LucasCut LucasSweep
variable {S : Type} {K J U V m h T d : ℕ}

def word : Bits → ℕ
  | [] => 1
  | b :: l => 2*word l + b.toNat

theorem size (l : Bits) : 1 ≤ word l ∧ word l < 2^(l.length+1) := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [word,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem word_inj : Function.Injective word := by
  intro l r
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp
    | cons b r => have := size r;rw [word,word];omega
  | cons b l ih =>
    cases r with
    | nil => have := size l;rw [word,word];omega
    | cons c r =>
      rw [word,word]
      intro eq
      cases b <;> cases c <;> simp at eq ⊢ <;> first | omega | exact ih (by omega)

abbrev Token (S : Type) (d : ℕ) := (S × Fin (2^(d+1))) ⊕ Option Bool
abbrev Packet (S : Type) (d T : ℕ) := Fin T → Option (Token S d)

noncomputable def unpack (l : Packet S d T) : Tape S :=
  (List.ofFn l).filterMap fun x => match x with
  | none => none
  | some (.inl (s,i)) => some (.enter s (Function.invFun word i.val))
  | some (.inr v) => some (.external v)

def Fits (d : ℕ) : Tape S → Prop
  | [] => True
  | .enter _ b :: t => b.length ≤ d ∧ Fits d t
  | .external _ :: t => Fits d t

theorem encode (l : Tape S) (hf : Fits d l) (len : l.length ≤ T) :
    ∃ f : Packet S d T, unpack f = l := by
  induction T generalizing l with
  | zero =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨Fin.elim0,by simp [unpack,e]⟩
  | succ T ih =>
    cases l with
    | nil =>
      obtain ⟨r,hr⟩ := ih [] trivial (by simp)
      refine ⟨Fin.cons none r,?_⟩
      simpa [unpack,List.ofFn_succ] using hr
    | cons a l =>
      have len' : l.length ≤ T := by simpa using len
      cases a with
      | external v =>
        obtain ⟨r,hr⟩ := ih l hf len'
        refine ⟨Fin.cons (some (.inr v)) r,?_⟩
        simpa [unpack,List.ofFn_succ] using hr
      | enter s b =>
        obtain ⟨hb,hl⟩ := hf
        obtain ⟨r,hr⟩ := ih l hl len'
        have pos : word b < 2^(d+1) := (size b).2.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        refine ⟨Fin.cons (some (.inl (s,⟨word b,pos⟩))) r,?_⟩
        simpa [unpack,List.ofFn_succ,Function.leftInverse_invFun word_inj b] using hr

abbrev Rows (K : ℕ) := LucasOrbitCost.Rows K
variable (P : S → Cmd S) (h : ℕ)
    (pre : Rows K → Fin U → Bits) (post : Bits → Fin V → Rows K)

/-- 旧高位的编码清单和新高位的解码清单可不同。 -/
def Via (m d T : ℕ) : RelationAt (bits K) := fun x y =>
  ∃ i j, ∃ f : Packet S d T,
    y.drop m = post (decode P h (pre (x.drop m) i) (unpack f)) j

theorem capacity [Fintype S] :
    Capacity (Via P h pre post m d T) m
      (U*V*(Fintype.card S*2^(d+1)+4)^T) := by
  intro L src dst base low inj works
  choose u v f done using works
  have one : Function.Injective (fun i => ((u i,v i),f i)) := by
    intro i j eq
    obtain ⟨e,w⟩ := Prod.mk.inj eq
    obtain ⟨a,b⟩ := Prod.mk.inj e
    apply inj
    change (dst i).drop m = (dst j).drop m
    rw [done,done,low,low,a,b,w]
  simpa [Packet,Token,Fintype.card_fun,Fintype.card_option,Fintype.card_sum,
    Fintype.card_prod,Nat.add_assoc] using Fintype.card_le_of_injective _ one

/-- 直接以真实指令区间作为容量关系的见证，地址与两份清单额外计入。 -/
theorem wire {s : S} {x a b z : Bits} {t : Tree} (ok : Runs P s x a b t)
    (leaf : z ∈ t.leaves) (start len floor : ℕ) (fit : start+len ≤ t.time z-1)
    (u : State S) (atStart : u = (next P)^[start] ⟨s,a,b,x,z⟩)
    (low : h < u.a.length) (exit : h < ((next P)^[len] u).a.length)
    (safe : ∀ i ≤ len, Safe h floor ((next P)^[i] u))
    (short : (log P h floor len u).length ≤ T)
    (small : Fits d (log P h floor len u))
    (src dst : Rows K) (i : Fin U) (j : Fin V)
    (enc : pre (src.drop m) i = u.a.drop (u.a.length-h))
    (dec : post (((next P)^[len] u).a.drop (((next P)^[len] u).a.length-h)) j = dst.drop m) :
    Via P h pre post m d T src dst := by
  obtain ⟨f,hf⟩ := encode _ small short
  refine ⟨i,j,f,?_⟩
  rw [hf,enc,(window P h floor ok leaf start len fit u atStart low exit safe).1,dec]

def reads : ℕ → State S → ℕ
  | 0, _ => 0
  | k+1, u =>
    (match P u.pc with | .read _ | .toss _ => 1 | _ => 0) + reads k (next P u)

open Finset

/-- 一条真实栈指令至多进入一个界面。外部读取则按界面分别收取。 -/
theorem sum_log (I : Finset ℕ) (floor : ℕ → ℕ) (u : State S) (k : ℕ) :
    (∑ j ∈ I, (log P j (floor j) k u).length) ≤ k + #I * reads P k u := by
  induction k generalizing u with
  | zero => simp [log,reads]
  | succ k ih =>
    simp only [log,List.length_append,sum_add_distrib,reads]
    let r : ℕ := match P u.pc with | .read _ | .toss _ => 1 | _ => 0
    have bound (j : ℕ) (_ : j ∈ I) :
        (msg P j (floor j) u).length ≤ (if u.a.length-1 = j then 1 else 0) + r := by
      have dep : u.a.length ≤ (next P u).a.length+1 := by
        cases e : P u.pc <;> simp [next,e] <;> omega
      unfold msg
      split
      · cases e : P u.pc <;> simp [r,e]
      · split
        · rw [ite_eq_left (by omega : u.a.length-1 = j)]
          simp
        · simp
    have first := sum_le_sum bound
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq] at first
    have h' := ih (next P u)
    rw [mul_add]
    change _ ≤ k+1+(#I*r + #I*reads P k (next P u))
    split at first <;> omega

/-- 按每次进入时的真实副栈高度限制可见前缀长度，不限制低侧的临时空间。 -/
theorem fit_log (floor : ℕ) (u : State S) (k : ℕ)
    (width : ∀ i < k, let v := (next P)^[i] u
      h < v.a.length → (next P v).a.length ≤ h → v.b.length ≤ floor+d) :
    Fits d (log P h floor k u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    have tail := ih (next P u) fun i hi => width (i+1) (by omega)
    have e : h < u.a.length → (next P u).a.length ≤ h → u.b.length ≤ floor+d :=
      width 0 (by omega)
    rw [log,msg]
    split
    · cases P u.pc <;> simpa [Fits] using tail
    · split
      · simp only [List.cons_append,List.nil_append,Fits,List.length_take]
        exact ⟨by omega,tail⟩
      · exact tail

/-- 把两份清单和整条消息统一装进上一轮 manyCuts 的消息空间。 -/
theorem pack [Fintype S] {q : ℕ}
    (cap : U*V*(Fintype.card S*2^(d+1)+4)^T ≤ 2^q) :
    ∃ F : Rows K → Fin (2^q) → Rows K, ∀ x y, Via P h pre post m d T x y →
      LucasOrbitCost.decoded m F x y := by
  classical
  let A := (Fin U × Fin V) × Packet S d T
  have small : Fintype.card A ≤ 2^q := by
    simpa [A,Packet,Token,Fintype.card_fun,Fintype.card_option,Fintype.card_sum,
      Fintype.card_prod,Nat.add_assoc] using cap
  let f : A → Fin (2^q) := fun a => Fin.castLE small (Fintype.equivFin A a)
  have inj : Function.Injective f := by
    intro i j e
    have ev := congrArg Fin.val e
    exact (Fintype.equivFin A).injective (Fin.ext ev)
  let out := fun (x : Rows K) (a : A) =>
    post (decode P h (pre x a.1.1) (unpack a.2)) a.1.2
  let F := fun x t => if e : ∃ a, f a = t then out x e.choose else []
  refine ⟨F,?_⟩
  rintro x y ⟨i,j,z,he⟩
  let a : A := ((i,j),z)
  refine ⟨f a,?_⟩
  unfold F
  split
  next e => rw [inj e.choose_spec]; exact he
  next e => exact (e ⟨a,rfl⟩).elim

end BitRace.Replay.LucasBit
