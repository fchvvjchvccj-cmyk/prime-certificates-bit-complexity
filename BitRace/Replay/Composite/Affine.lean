import BitRace.Replay.Composite.Columns

/-! 一列为每轨一位。对固定组仿射式同时执行有符号计算。
    写回低位，溢出值留在有限控制内，供比较、取高位及循环分支使用。 -/
namespace BitRace.Replay.Composite.Affine

open Columns
noncomputable section

abbrev Vec (T : Type) := T → ℤ

variable {T J S : Type}

/-- 左侧分量写回，右侧只供分支。线性部分单独列出，常数恰好加一次。 -/
structure Op (T J S : Type) where
  lin : S → Vec T → Vec (T ⊕ J)
  bias : S → Vec (T ⊕ J)
  split : ∀ s x y i, lin s (fun t => x t + 2*y t) i = lin s x i + 2*lin s y i
  next : S → Vec (T ⊕ J) → Option S

def value (A : Op T J S) (s : S) (x : Vec T) (i : T ⊕ J) :=
  A.bias s i + A.lin s x i

def Fits (n : ℕ) (x : Vec T) := ∀ t, 0 ≤ x t ∧ x t < 2^n

def bit (z : ℤ) : Bool := decide (z%2 = 1)
def num (d : Bool) : ℤ := if d then 1 else 0

theorem bit_eq (z : ℤ) : num (bit z) + 2*(z/2) = z := by
  simp only [num,bit,decide_eq_true_eq]
  split <;> omega

variable [Fintype T] [Fintype J] [Fintype S]

abbrev Codebook (T : Type) [Fintype T] := (T → Bool) ≃ Row (Fintype.card T)

def book (T : Type) [Fintype T] : Codebook T :=
  (Equiv.arrowCongr (Fintype.equivFin T) (Equiv.refl Bool)).trans
    (Equiv.vectorEquivFin Bool _).symm

def rows (n : ℕ) (x : Vec T) : List (Row (Fintype.card T)) :=
  match n with
  | 0 => []
  | k+1 => book T (fun t => bit (x t)) :: rows k (fun t => x t / 2)

theorem rows_len (n : ℕ) (x : Vec T) : (rows n x).length = n := by
  induction n generalizing x <;> simp_all [rows]

structure Bound (A : Op T J S) where
  m : ℤ
  pos : 0 ≤ m
  start : ∀ s i, |A.bias s i| ≤ m
  inc : ∀ s (d : T → Bool) i, |A.lin s (fun t => num (d t)) i| ≤ m

variable (A : Op T J S)

def bound : Bound A := by
  classical
  let f := fun s : S => fun d : T → Bool => fun i : T ⊕ J =>
    |A.bias s i| + |A.lin s (fun t => num (d t)) i|
  let m := ∑ s, ∑ d, ∑ i, f s d i
  have hn (s d i) : 0 ≤ f s d i := by unfold f; positivity
  have h (s d i) : f s d i ≤ m := by
    unfold m
    exact (Finset.single_le_sum (f := f s d) (fun i _ => hn s d i) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (f := fun d => ∑ i, f s d i)
        (fun d _ => Finset.sum_nonneg fun i _ => hn s d i) (Finset.mem_univ d)).trans
      (Finset.single_le_sum (f := fun s => ∑ d, ∑ i, f s d i)
        (fun s _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => hn s d i)
        (Finset.mem_univ s)))
  exact ⟨m, by unfold m f; positivity,
    fun s i => (le_add_of_nonneg_right (abs_nonneg _)).trans (h s (fun _ => false) i),
    fun s d i => (le_add_of_nonneg_left (abs_nonneg _)).trans (h s d i)⟩

abbrev Carry := Set.Icc (-(bound A).m) (bound A).m
abbrev Ctrl := S × ((T ⊕ J) → Carry A)

def beginAt (s : S) : Ctrl A :=
  (s, fun i => ⟨_,abs_le.mp ((bound A).start s i)⟩)

def add (c : Ctrl A) (d : T → Bool) (i : T ⊕ J) :=
  (c.2 i).val + A.lin c.1 (fun t => num (d t)) i

def advance (c : Ctrl A) (d : T → Bool) : Ctrl A :=
  (c.1, fun i => ⟨add A c d i / 2, by
    have hl := (c.2 i).property
    have hr := abs_le.mp ((bound A).inc c.1 d i)
    rw [Set.mem_Icc] at hl ⊢
    unfold add
    constructor <;> omega⟩)

def rule : Rule (Ctrl A) (Fintype.card T) := fun c r =>
  let d := (book T).symm r
  (advance A c d, book T (fun t => bit (add A c d (.inl t))))

def total (c : Ctrl A) (x : Vec T) (i : T ⊕ J) := (c.2 i).val + A.lin c.1 x i

theorem cut (c : Ctrl A) (x : Vec T) (i : T ⊕ J) :
    total A c x i = add A c (fun t => bit (x t)) i +
      2*A.lin c.1 (fun t => x t / 2) i := by
  have hs := A.split c.1 (fun t => num (bit (x t))) (fun t => x t / 2) i
  simp only [bit_eq] at hs
  unfold total add
  rw [hs,add_assoc]

theorem scan (n : ℕ) (x : Vec T) (hx : Fits n x) (c : Ctrl A) :
    let out := walk (rule A) c (rows n x)
    out.1.1 = c.1 ∧ (∀ i, (out.1.2 i).val = total A c x i / 2^n) ∧
      out.2 = rows n (fun t => total A c x (.inl t)) := by
  induction n generalizing c x with
  | zero =>
    have hx' : x = fun _ => 0 := funext fun t => by
      have h := hx t
      rw [pow_zero] at h
      omega
    subst x
    refine ⟨rfl,fun i => ?_,rfl⟩
    have h := A.split c.1 (fun _ => 0) (fun _ => 0) i
    simp only [mul_zero,add_zero] at h
    simp only [rows,walk,total,pow_zero,Int.ediv_one]
    omega
  | succ n ih =>
    let d := fun t => bit (x t)
    let y := fun t => x t / 2
    have hy : Fits n y := fun t => by
      have h := hx t
      rw [pow_succ] at h
      unfold y
      omega
    have he (i : T ⊕ J) : total A (advance A c d) y i = total A c x i / 2 := by
      rw [cut A c x]
      change add A c d i / 2 + A.lin c.1 y i = (add A c d i + 2*A.lin c.1 y i)/2
      omega
    obtain ⟨h₁,h₂,h₃⟩ := ih y hy (advance A c d)
    simp only [rows,walk,rule,Equiv.symm_apply_apply]
    refine ⟨h₁,fun i => ?_,?_⟩
    · rw [h₂,he,Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 2),pow_succ']
    · have hh : (fun t => bit (add A c d (.inl t))) =
          (fun t => bit (total A c x (.inl t))) := by
        funext t
        rw [cut A c x]
        simp [d,bit]; rfl
      rw [h₃,hh]
      simp only [he]

def branch (c : Ctrl A) : Option (Ctrl A) :=
  (A.next c.1 (fun i => (c.2 i).val)).map (beginAt A)

theorem rows_mod (n : ℕ) (x : Vec T) :
    rows n (fun t => x t % (2^n)) = rows n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h (t : T) : x t % (2^(n+1)) % 2 = x t % 2 :=
      Int.emod_emod_of_dvd _ (dvd_pow_self _ (by omega))
    have eq (t : T) : x t % (2^(n+1)) / 2 = x t / 2 % 2^n := by
      rw [pow_succ',Int.emod_def,Int.emod_def, mul_assoc,
        Int.sub_mul_ediv_left _ _ (by decide), Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    simp only [rows,bit,h,eq]
    exact congrArg _ (ih (fun t => x t / 2))

/-- 证明时给出的整帧转移。控制分支仅能看见最终进位。 -/
structure Step (n : ℕ) (s : S) (x : Vec T) (u : Option S) (y : Vec T) : Prop where
  fits : Fits n x
  go : A.next s (fun i => value A s x i / 2^n) = u
  out : ∀ t, value A s x (.inl t) % 2^n = y t

inductive Path (A : Op T J S) (n : ℕ) : S → Vec T → ℕ → S → Vec T → Prop
  | refl (s x) : Path A n s x 0 s x
  | cons {s x v y k z a} (h : Step A n s x (some v) y) (p : Path A n v y k z a) :
      Path A n s x (k+1) z a

variable {A} {n k l : ℕ} {s v z : S} {x y a : Vec T} {u : Option S}

theorem Step.walked (h : Step A n s x u y) :
    let r := walk (rule A) (beginAt A s) (rows n x)
    branch A r.1 = u.map (beginAt A) ∧ r.2 = rows n y := by
  obtain ⟨hs,hc,he⟩ := scan A n x h.fits (beginAt A s)
  constructor
  · unfold branch
    simp only [hs,hc]
    exact congrArg (Option.map (beginAt A)) h.go
  · rw [he]
    exact (rows_mod n (fun t => value A s x (.inl t))).symm.trans
      (congrArg (rows n) (funext h.out))

omit [Fintype T] [Fintype J] [Fintype S] in
theorem Path.join (p : Path A n s x k v y) (q : Path A n v y l z a) :
    Path A n s x (k+l) z a := by
  induction p with
  | refl => simpa using q
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih q)

theorem Path.series (p : Path A n s x k v y) (h : Step A n v y none a) :
    ∃ c, branch A c = none ∧ c.1 = v ∧
      Series (rule A) (branch A) (beginAt A s) (rows n x) (k+1) c (rows n a) := by
  induction p with
  | refl =>
    obtain ⟨h₁,h₂⟩ := h.walked
    refine ⟨_,h₁,(scan A n _ h.fits (beginAt A _)).1,?_⟩
    rw [← h₂]
    exact .last h₁
  | cons h' _ ih =>
    obtain ⟨c,hc,hv,ht⟩ := ih h
    obtain ⟨h₁,h₂⟩ := h'.walked
    exact ⟨c,hc,hv,.next h₁ (by rw [h₂]; exact ht)⟩

theorem Path.runs (hw : 0 < Fintype.card T) (p : Path A n s x k v y)
    (h : Step A n v y none a) (exit : S → Cmd (PC (Ctrl A) (Fintype.card T)))
    {ok : Bool} (last : exit v = .halt ok) (tape : Bits) :
    Runs (table (rule A) (resume (rule A) (branch A) (fun c => exit c.1)))
      (start false (beginAt A s)) tape (pack (rows n x)) []
      (pad ((k+1)*(4*Fintype.card T*n+2)) (.halt ok)) := by
  obtain ⟨c,hc,hv,ht⟩ := p.series h
  have he := series_runs (exit := fun c => exit c.1) (x := tape) (t := .halt ok) hw ht
    (.halt (by rw [table,resume,hc]; exact hv.symm ▸ last))
  rw [rows_len] at he
  exact he

end
end BitRace.Replay.Composite.Affine
