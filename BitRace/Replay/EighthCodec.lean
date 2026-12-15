import BitRace.CompletePrefix

/-! 将原始标记字的第 3 至 5 位放在列标记之后。列宽、蒙哥马利缩放和
    既有前端完全不变。额外的门只需检查栈顶的四位。 -/

namespace BitRace.Frame.Eighth

open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep

variable {K N : ℕ}

def head (x : ℕ) : Fin 8 := ⟨x%64/8,by omega⟩

def rest (hk : 6 ≤ K) (x : Digit K) : Fin (2^(K-3)) :=
  ⟨8*(x.val/64)+x.val%8,by
    have hx : x.val < 2^(K-6)*64 := by
      simpa only [show 2^(K-6)*64=2^K by
        rw [show (64:ℕ)=2^6 by decide,← pow_add,Nat.sub_add_cancel hk]] using x.isLt
    rw [show K-3=K-6+3 by omega,pow_add]
    omega⟩

theorem distinguish (hk : 6 ≤ K) {x y : Digit K}
    (h : head x.val = head y.val) (g : rest hk x = rest hk y) : x = y := by
  apply Fin.ext
  have hh := congrArg Fin.val h
  have gg := congrArg Fin.val g
  simp only [head,rest] at hh gg
  omega

theorem count (m : ℕ) : Fintype.card (Column m) = 2^m := by
  have he : Fintype.card (Column m) = Fintype.card (Fin m → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool m)
  rw [he,Fintype.card_fun]
  simp

abbrev Tail (K : ℕ) := Column (width K) × Fin (2^(K-3))

theorem code_exists (hk : 6 ≤ K) : Nonempty (Tail K ≃ Column (wide K - 3)) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_prod,count,Fintype.card_fin,count,← pow_add,MulDigit.width,wide]
  congr 1
  omega

theorem prefix_exists : Nonempty (Fin 8 ≃ Column 3) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_fin,count]
  decide

def form (hk : 6 ≤ K) (c : Fin 8 ≃ Column 3) (r : Tail K ≃ Column (wide K - 3))
    (z : Column (width K) × Digit K) : Column (wide K) :=
  ⟨(c (head z.2.val)).val ++ (r (z.1,rest hk z.2)).val, by
    rw [List.length_append,(c _).property,(r _).property,wide]
    omega⟩

theorem first {a b : Column 3} {l m : Bits} (h : a.val ++ l = b.val ++ m) :
    a = b ∧ l = m := by
  have eq := congrArg (List.take 3) h
  have t (c : Column 3) (v : Bits) : (c.val ++ v).take 3 = c.val := by
    simpa only [c.property] using List.take_left (l₁ := c.val) (l₂ := v)
  rw [t,t] at eq
  exact ⟨Subtype.ext eq,List.append_cancel_left (eq ▸ h)⟩

def Front (d : Ext K) (c : Fin 8 ≃ Column 3) := ∀ (v : Column (width K)) (x : Digit K),
  ∃ l, (d (v,x)).val = (c (head x.val)).val ++ l

theorem front (hk : 6 ≤ K) (c : Fin 8 ≃ Column 3) : ∃ d : Ext K, Front d c := by
  obtain ⟨r⟩ := code_exists hk
  have inj : Function.Injective (form hk c r) := by
    intro a b h
    obtain ⟨h1,h2⟩ := first (a := c (head a.2.val)) (b := c (head b.2.val))
      (l := (r (a.1,rest hk a.2)).val) (m := (r (b.1,rest hk b.2)).val)
      (congrArg Subtype.val h)
    have hr := r.injective (Subtype.ext h2)
    exact Prod.ext (Prod.mk.inj hr).1
      (distinguish hk (c.injective h1) (Prod.mk.inj hr).2)
  obtain ⟨e⟩ := ext_exists K
  have surj := (Fintype.bijective_iff_injective_and_card (form hk c r)).mpr
    ⟨inj,Fintype.card_congr e⟩
  exact ⟨Equiv.ofBijective _ surj,fun v x => ⟨(r (v,rest hk x)).val,rfl⟩⟩

theorem top {d : Ext K} {c : Fin 8 ≃ Column 3} (h : Front d c)
    (e : Lane K ≃ Column (width K)) (hk : 6 ≤ K) (hn : 0 < N) (n x : ℕ) :
    ∃ l, stack (Frame.ready e d N n x) [] = true :: ((c (head x)).val ++ l) := by
  have he : head (digit K x).val = head x := by
    have dv : 64 ∣ 2^K := pow_dvd_pow 2 hk
    simp [head,digit,Nat.mod_mod_of_dvd _ dv]
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨l,hl⟩ := h (e (lane K 0 0 n x 0)) (digit K x)
    rw [he] at hl
    simp only [ready,sheet,attach,rows,digits,List.zipWith_cons_cons,put,orient,
      Bool.false_eq_true,↓reduceIte,stack,layout,List.cons_append,hl,List.append_assoc]
    exact ⟨_,rfl⟩

end BitRace.Frame.Eighth
