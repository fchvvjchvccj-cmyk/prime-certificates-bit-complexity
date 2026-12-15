import LucasFlex

/-! 稀疏窗口数字链的转置。计入连续平方、组内归并和全部中间数字。 -/
namespace LucasDictionary
open LucasFusion Finset

abbrev Terms := List (ℕ × ℕ)

def value : Terms → ℕ
  | [] => 0
  | (d,e) :: xs => d * e + value xs

def ready (xs : Terms) (D V : Finset ℕ) : Prop :=
  ∀ p ∈ xs, p.1 ∈ D ∧ p.2 ∈ V

-- 把键 z 的所有非空项合成一项。这里仅处理至少出现一次的情况。
private theorem collect {z : ℕ} {D V : Finset ℕ} {xs : Terms}
    (ok : ready xs (insert z D) V) (hit : ∃ e, (z,e) ∈ xs) :
    ∃ W k ys e, Chain V W k ∧ ready ys D W ∧ e ∈ W ∧
      value xs = z * e + value ys ∧ k + ys.length + 1 = xs.length := by
  induction xs with
  | nil => simp at hit
  | cons p xs ih =>
    obtain ⟨d,b⟩ := p
    have ⟨hd, hb⟩ := ok (d,b) (by simp)
    have tail : ready xs (insert z D) V := fun p h => ok p (List.mem_cons_of_mem _ h)
    by_cases more : ∃ e, (z,e) ∈ xs
    · obtain ⟨W,k,ys,e,r,hy,he,eq,sz⟩ := ih tail more
      by_cases same : d = z
      · subst d
        have step : Chain W (insert (b+e) W) 1 := .step (r.sub hb) he
        refine ⟨_, _, ys, b+e, r.seq step, ?_, mem_insert_self _ _, ?_, ?_⟩
        · exact fun p hp => ⟨(hy p hp).1, step.sub (hy p hp).2⟩
        · rw [value, eq, mul_add, add_assoc]
        · simp only [List.length_cons]; omega
      · refine ⟨W,k,(d,b) :: ys,e,r,?_,he,?_,?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | mem
          · exact ⟨(mem_insert.mp hd).resolve_left same, r.sub hb⟩
          · exact hy p mem
        · rw [value, value, eq, add_left_comm]
        · simp only [List.length_cons]; omega
    · obtain ⟨e,he⟩ := hit
      have eq := (List.mem_cons.mp he).resolve_right (fun h => more ⟨e,h⟩)
      have : z = d := (Prod.mk.inj eq).1
      subst d
      refine ⟨V,0,xs,b,.nil _,?_,hb,rfl,by simp⟩
      rintro ⟨i,j⟩ h
      exact ⟨(mem_insert.mp (tail _ h).1).resolve_left
        (fun e => more ⟨j, by change i = z at e; rwa [← e]⟩), (tail _ h).2⟩

-- 每逆行一步，先合并旧桶再拆为两个子桶。空桶可以直接跳过。
theorem transpose {A D : Finset ℕ} {n : ℕ} (digits : Chain A D n)
    {V : Finset ℕ} {xs : Terms} (ok : ready xs D V) (pos : xs ≠ []) :
    ∃ W k ys, Chain V W k ∧ ready ys A W ∧ ys ≠ [] ∧
      value xs = value ys ∧ k + ys.length ≤ n + xs.length := by
  induction digits generalizing V xs with
  | nil => exact ⟨V,0,xs,.nil _,ok,pos,rfl,by simp⟩
  | @step D x y hx hy =>
    by_cases hit : ∃ e, (x+y,e) ∈ xs
    · obtain ⟨W,k,ys,e,r,hy',he,eq,sz⟩ := collect ok hit
      refine ⟨W,k,(x,e) :: (y,e) :: ys,r,?_,by simp,?_,?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | h
        · exact ⟨hx,he⟩
        · exact ⟨hy,he⟩
        · exact hy' p h
      · rw [eq, add_mul, add_assoc, value, value]
      · simp only [List.length_cons]; omega
    · refine ⟨V,0,xs,.nil _,?_,pos,rfl,by omega⟩
      rintro ⟨i,j⟩ h
      exact ⟨(mem_insert.mp (ok _ h).1).resolve_left
        (fun e => hit ⟨j, by change i = x+y at e; rwa [← e]⟩), (ok _ h).2⟩
  | seq _ _ l r =>
    obtain ⟨W,k,ys,rk,hy,py,ey,sy⟩ := r ok pos
    obtain ⟨U,m,zs,rm,hz,pz,ez,sz⟩ := l hy py
    exact ⟨U,_,zs,rk.seq rm,hz,pz,ey.trans ez,by omega⟩

-- 只剩单位键，收集最后一个桶。一个数字链无需对每次出现分别构造。
theorem dictionary {D : Finset ℕ} {n : ℕ} (digits : Chain {1} D n)
    {V : Finset ℕ} {xs : Terms} (ok : ready xs D V) (pos : xs ≠ []) :
    ∃ W k, Chain V W k ∧ value xs ∈ W ∧ k + 1 ≤ n + xs.length := by
  obtain ⟨W,k,ys,rk,hy,py,ey,sy⟩ := transpose digits ok pos
  have hit : ∃ e, (1,e) ∈ ys := by
    obtain ⟨⟨d,e⟩,h⟩ := List.exists_mem_of_ne_nil ys py
    have hd : d = 1 := mem_singleton.mp (hy _ h).1
    exact ⟨e, by rwa [← hd]⟩
  obtain ⟨U,m,zs,e,rm,hz,he,ez,sz⟩ := collect (D := ∅) (z := 1) hy hit
  have empty : zs = [] := by
    by_contra h
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil zs h
    exact notMem_empty _ (hz p hp).1
  rw [ey, ez, empty, value, one_mul, add_zero]
  exact ⟨U,_,rk.seq rm,he,by omega⟩

-- 多个输出共享一张平方表。每个输出单独给出窗口列表和合法的数字链。
structure Window where
  keys : Finset ℕ
  price : ℕ
  terms : Terms
  digits : Chain {1} keys price
  positive : terms ≠ []
  valid : ∀ p ∈ terms, p.1 ∈ keys

def fee (w : Window) := w.price + w.terms.length - 1

def fits (w : Window) (h : ℕ) := ∀ p ∈ w.terms, ∃ j ≤ h, p.2 = 2^j

theorem shared (ws : List Window) (h : ℕ) (ok : ∀ w ∈ ws, fits w h) (a N : ℕ) :
    ∃ W n, Run (fun x y => x*y % N) {a % N} W n ∧
      (∀ w ∈ ws, a ^ value w.terms % N ∈ W) ∧ n ≤ h + (ws.map fee).sum := by
  have aux : ∃ V n, Chain {1} V n ∧ (∀ j ≤ h, 2^j ∈ V) ∧
      (∀ w ∈ ws, value w.terms ∈ V) ∧ n ≤ h + (ws.map fee).sum := by
    induction ws with
    | nil =>
      obtain ⟨v,r,hv⟩ := ladder (mem_singleton_self (1 : ℕ)) h
      exact ⟨v,h,r,by simpa [term] using hv,by simp,by simp⟩
    | cons w ws ih =>
      obtain ⟨v,n,r,hv,hw,cost⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
      have ready' : ready w.terms w.keys v := by
        intro p hp
        obtain ⟨j,hj,e⟩ := ok w (by simp) p hp
        exact ⟨w.valid p hp,e.symm ▸ hv j hj⟩
      obtain ⟨u,m,t,hu,price⟩ := dictionary w.digits ready' w.positive
      refine ⟨u,_,r.seq t,fun j hj => t.sub (hv j hj),?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact hu
        · exact t.sub (hw x mem)
      · rw [List.map_cons, List.sum_cons]
        unfold fee at *
        omega
  obtain ⟨v,n,r,_,hw,b⟩ := aux
  have run := replay r a N
  rw [image_singleton, pow_one] at run
  exact ⟨_,n,run,fun w i => mem_image_of_mem _ (hw w i),b⟩

-- h = p·(r·d)。第二段已给出 r·p·2^i，第一段只须补 r·(p·2^i mod d)。
theorem cross {R : Type*} [CommRing R] {a : R} {p r d i : ℕ}
    (hp : 1 < p) (ho : Odd p) (hr : 0 < r) (hd : 0 < d)
    (ha : a ^ (p * (r * d)) = -1)
    (hj : (p * 2^i / d).Coprime p) :
    IsUnit (a ^ (2 * (p * (r * d)) / p) - 1) ↔
      IsUnit (a ^ (r * p * 2^i) - (-1) ^ (p * 2^i / d) * a ^ (r * (p * 2^i % d))) := by
  have pos := Nat.mul_pos (by omega : 0 < p) (Nat.mul_pos hr hd)
  have step := LucasFlex.shifted (b := r * (p * 2^i % d)) ha pos hp ho
    (dvd_mul_right p (r * d)) hj
  have eq : r * (p * 2^i % d) + p * 2^i / d * (r * d) = r * p * 2^i := by
    calc
      _ = r * (p * 2^i % d + d * (p * 2^i / d)) := by ring
      _ = _ := by rw [Nat.mod_add_div, mul_assoc]
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < p), eq] at step
  exact step

end LucasDictionary
