import LucasSweep

/-! 固定帧往返的传递能力。每次从低到高穿过分界线时，只有有限控制
    能把新信息交给高位。允许每轮任意选初态，也允许提前停下。 -/

namespace BitRace.EF.Criterion.LucasCut

open Sweep LucasSweep MulDigit

variable {Q : Type} {w K t m N x y n L e : ℕ}

private theorem tail (g : Bool → Rule Q w) (q : Q) (a : Column w) (cs : List (Column w)) :
    (both g q (a::cs)).2.tail = (both g (g false q a).1 cs).2 := by
  have append (s : Q) (l : List (Column w)) (c : Column w) :
      (walk (g true) s (l ++ [c])).2 =
        (walk (g true) s l).2 ++ [(g true (walk (g true) s l).1 c).2] := by
    induction l generalizing s with
    | nil => rfl
    | cons b l ih => simp only [List.cons_append,walk,ih]
  simp [both,walk,Sweep.flip,append]

theorem high (g : Bool → Rule Q w) (q : Q) (cs : List (Column w)) (m : ℕ) :
    ∃ p, (both g q cs).2.drop m = (both g p (cs.drop m)).2 := by
  induction m generalizing cs q with
  | zero => exact ⟨q,rfl⟩
  | succ m ih =>
    cases cs with
    | nil => exact ⟨q,rfl⟩
    | cons a cs =>
      obtain ⟨p,h⟩ := ih (g false q a).1 cs
      refine ⟨p,?_⟩
      rw [← tail g q a cs] at h
      simpa [List.drop_tail] using h

/-- none 为补齐到同一上界的空步。每轮允许任意选择控制状态。 -/
def run (g : Bool → Rule Q w) : (t : ℕ) → (Fin t → Option Q) →
    List (Column w) → List (Column w)
  | 0, _, cs => cs
  | t+1, f, cs =>
    run g t (fun i => f i.succ) (match f 0 with | none => cs | some q => (both g q cs).2)

theorem transcript (g : Bool → Rule Q w) (t : ℕ) (f : Fin t → Option Q)
    (cs : List (Column w)) (m : ℕ) :
    ∃ h, (run g t f cs).drop m = run g t h (cs.drop m) := by
  induction t generalizing cs with
  | zero => exact ⟨f,rfl⟩
  | succ t ih =>
    rw [run]
    cases hf : f 0 with
    | none =>
      obtain ⟨h,hh⟩ := ih (fun i => f i.succ) cs
      refine ⟨Fin.cons (α := fun _ => Option Q) none h,?_⟩
      simpa only [run,Fin.cons_zero,Fin.cons_succ] using hh
    | some q =>
      obtain ⟨h,hh⟩ := ih (fun i => f i.succ) (both g q cs).2
      obtain ⟨p,hp⟩ := high g q cs m
      rw [hp] at hh
      refine ⟨Fin.cons (α := fun _ => Option Q) (some p) h,?_⟩
      simpa only [run,Fin.cons_zero,Fin.cons_succ] using hh

theorem capacity [Fintype Q] (g : Bool → Rule Q w) (t m : ℕ)
    (src dst : Fin L → List (Column w))
    (base : List (Column w)) (low : ∀ i, (src i).drop m = base)
    (distinct : Function.Injective (fun i => (dst i).drop m))
    (works : ∀ i, ∃ f, run g t f (src i) = dst i) :
    L ≤ (Fintype.card Q + 1)^t := by
  choose f hf using works
  choose h hh using fun i => transcript g t (f i) (src i) m
  have inj : Function.Injective h := by
    intro i j he
    apply distinct
    change (dst i).drop m = (dst j).drop m
    rw [← hf i,← hf j,hh,hh,low,low,he]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective h inj

theorem dropReady (d : Codec K) (N m x n : ℕ) :
    (ready d N x n).drop m = ready d (N-m) (x/(2^K)^m) (n/(2^K)^m) := by
  induction m generalizing N x n with
  | zero => simp
  | succ m ih =>
    cases N with
    | zero => simp [ready]
    | succ N => simp [ready,ih,pow_succ' (2^K), ← Nat.div_div_eq_div_mul]

theorem ready_inj (d : Codec K) (hx : x < (2^K)^N) (hy : y < (2^K)^N)
    (h : ready d N x n = ready d N y n) : x = y := by
  induction N generalizing x y n with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ N ih =>
    have small (v : ℕ) (hv : v < (2^K)^(N+1)) : v/2^K < (2^K)^N :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    simp only [ready,List.cons.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at h
    have hh : x%2^K = y%2^K := congrArg Fin.val h.1.1
    have ht := ih (small x hx) (small y hy) h.2
    have hx' := Nat.mod_add_div x (2^K)
    rw [ht,hh,Nat.mod_add_div] at hx'
    exact hx'.symm


def base (i : Fin L) := 2*L + 2*i.val

private theorem gap (he : 2 ≤ e) {i j : Fin L} (h : i < j) :
    4*(base i)^e + 32*L ≤ 4*(base j)^e := by
  have hij : i.val < j.val := h
  have hi : 2*L ≤ base i := by unfold base; omega
  have hd : base i+2 ≤ base j := by unfold base; omega
  have hp : 0 < base i := by omega
  induction e, he using Nat.le_induction with
  | base => nlinarith only [Nat.pow_le_pow_left hd 2,hi]
  | succ e he ih =>
    rw [pow_succ,pow_succ]
    have hv := Nat.mul_le_mul_right (base i) ih
    have h₁ := Nat.mul_le_mul_left (4*base j^e) (show base i ≤ base j by omega)
    have h₂ := Nat.mul_le_mul_left (32*L) (show 1 ≤ base i by omega)
    nlinarith only [hv,h₁,h₂]

private theorem close (h : x/(32*L) = y/(32*L)) (hl : 0 < L) :
    x < y + 32*L ∧ y < x + 32*L := by
  have h₁ := Nat.mod_add_div x (32*L)
  rw [h] at h₁
  have h₂ := Nat.mod_add_div y (32*L)
  have h₃ := Nat.mod_lt x (show 0 < 32*L by omega)
  have h₄ := Nat.mod_lt y (show 0 < 32*L by omega)
  omega

private theorem rep {z p : ℕ} (hz : z < 2*n) (hp : p < n) (he : z ≡ p [MOD n]) :
    z = p ∨ z = p+n := by
  rw [Nat.ModEq,Nat.mod_eq_of_lt hp] at he
  by_cases h : z < n
  · rw [Nat.mod_eq_of_lt h] at he
    exact Or.inl he
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : z-n<n)] at he
    omega

theorem separate (he : 2 ≤ e) (hn : 64*(4*L)^e ≤ 4*n+4)
    (i j : Fin L) (hij : i < j) (hx : x < 2*n) (hy : y < 2*n)
    (ex : x ≡ 4*base i^e [MOD n]) (ey : y ≡ 4*base j^e [MOD n]) :
    x/(32*L) ≠ y/(32*L) := by
  have hL : 0 < L := by omega
  have h₁ := Nat.pow_le_pow_left (show base i ≤ 4*L by unfold base; omega) e
  have h₂ := Nat.pow_le_pow_left (show base j ≤ 4*L by unfold base; omega) e
  have h₃ := Nat.pow_le_pow_right (show 0 < 4*L by omega) he
  have h₄ : 16*L ≤ (4*L)^e := by nlinarith only [h₃,hL]
  have hg := gap he hij
  intro eq
  obtain ⟨ha,hb⟩ := close eq hL
  rcases rep hx (by omega) ex with ht|ht <;>
    rcases rep hy (by omega) ey with hu|hu <;> omega

/-- 极端输入族的每个成员都是合法冗余代表，且具有相同的高位。 -/
theorem family (hL : 0 < L) (he : 2 ≤ e) (hr : 4*n+4 = (32*L)^e) :
    Odd n ∧ 4*n ≤ (32*L)^e ∧ (32*L)^e ≤ 8*n ∧
    64*(4*L)^e ≤ 4*n+4 ∧
    ∀ i : Fin L, 4*base i < 2*n ∧ 4*base i < 32*L ∧
      4*base i ≡ (32*L)^e*base i [MOD n] := by
  have hv : 64*(4*L)^e ≤ (32*L)^e := by
    rw [show 32*L=8*(4*L) by ring,mul_pow 8]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 8) he)
  have hp : 4*L ≤ (4*L)^e := by
    simpa using Nat.pow_le_pow_right (show 0 < 4*L by omega) (show 1 ≤ e by omega)
  have hd : 8 ∣ (32*L)^e := dvd_pow (by exact ⟨4*L,by ring⟩) (by omega)
  obtain ⟨u,hu⟩ := hd
  have hm : (32*L)^e ≡ 4 [MOD n] := by rw [← hr]; simp [Nat.ModEq]
  refine ⟨⟨u-1,by omega⟩,by omega,by omega,by omega,?_⟩
  intro i
  exact ⟨by unfold base; omega,by unfold base; omega,hm.symm.mul_right _⟩

/-- 将算术区分性与栈操作分开。W 描述给定资源内可实现的帧变换。 -/
abbrev RelationAt (w : ℕ) := List (Column w) → List (Column w) → Prop

def Powers (W : RelationAt (bits K)) (d : Codec K) (N n e : ℕ) : Prop :=
  ∀ x v, x < 2*n → x ≡ (2^K)^N*v [MOD n] →
    ∃ z, z < 2*n ∧ z ≡ (2^K)^N*v^e [MOD n] ∧
      W (ready d N x n) (ready d N z n)

def Capacity (W : RelationAt w) (m B : ℕ) : Prop :=
  ∀ {L : ℕ} (src dst : Fin L → List (Column w)) (base : List (Column w)),
    (∀ i, (src i).drop m = base) →
    Function.Injective (fun i => (dst i).drop m) →
    (∀ i, W (src i) (dst i)) → L ≤ B

def fixed (g : Bool → Rule Q w) (t : ℕ) : RelationAt w :=
  fun l r => ∃ f, run g t f l = r

def Computes (g : Bool → Rule Q (bits K)) (d : Codec K) (N n e t : ℕ) : Prop :=
  Powers (fixed g t) d N n e

theorem fixed_capacity [Fintype Q] (g : Bool → Rule Q w) (t m : ℕ) :
    Capacity (fixed g t) m ((Fintype.card Q + 1)^t) :=
  fun {_} => capacity g t m

variable {W : RelationAt (bits K)} {B : ℕ}

theorem power_of_capacity (cap : Capacity W m B) (d : Codec K)
    (hL : 0 < L) (he : 2 ≤ e) (hm : (2^K)^m = 32*L)
    (hr : 4*n+4 = (2^K)^(m*e)) (ok : Powers W d (m*e) n e) :
    L ≤ B := by
  have hR : (2^K)^(m*e) = (32*L)^e := by rw [pow_mul,hm]
  obtain ⟨_,_,_,hn,hf⟩ := family hL he (hr.trans hR)
  have hmod : (2^K)^(m*e) ≡ 4 [MOD n] := by rw [← hr]; simp [Nat.ModEq]
  choose z hz heq hw using fun i : Fin L =>
    ok (4*base i) (base i) (hf i).1 (by rw [hR]; exact (hf i).2.2)
  have hv (i : Fin L) : z i ≡ 4*base i^e [MOD n] := (heq i).trans (hmod.mul_right _)
  apply cap (fun i => ready d (m*e) (4*base i) n)
    (fun i => ready d (m*e) (z i) n) (ready d (m*e-m) 0 (n/(2^K)^m)) _ _ hw
  · intro i
    rw [dropReady,Nat.div_eq_of_lt (show 4*base i < (2^K)^m by rw [hm]; exact (hf i).2.1)]
  · have small (i : Fin L) : z i/(2^K)^m < (2^K)^(m*e-m) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel
        (show m ≤ m*e by simpa using Nat.mul_le_mul_left m (show 1 ≤ e by omega))]
      have := hz i
      omega
    intro i j hij
    simp only [dropReady] at hij
    have ha := ready_inj d (small i) (small j) hij
    rw [hm] at ha
    rcases lt_trichotomy i j with h|h|h
    · exact (separate he hn i j h (hz i) (hz j) (hv i) (hv j) ha).elim
    · exact h
    · exact (separate he hn j i h (hz j) (hz i) (hv j) (hv i) ha.symm).elim

theorem lower [Fintype Q] (g : Bool → Rule Q (bits K)) (d : Codec K)
    (hL : 0 < L) (he : 2 ≤ e) (hm : (2^K)^m = 32*L)
    (hr : 4*n+4 = (2^K)^(m*e)) (ok : Computes g d (m*e) n e t) :
    L ≤ (Fintype.card Q + 1)^t :=
  power_of_capacity (fixed_capacity g t m) d hL he hm hr ok

/-- 若状态连空步可以用 s 位编码，跨平方的整个段也至少要传 K*m-5 位。 -/
theorem bit_bound [Fintype Q] {s : ℕ} (g : Bool → Rule Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (he : 2 ≤ e) (hm : 5 ≤ K*m)
    (hr : 4*n+4 = (2^K)^(m*e)) (ok : Computes g d (m*e) n e t) :
    K*m ≤ s*t+5 := by
  have hb : (2^K)^m = 32*2^(K*m-5) := by
    rw [← pow_mul,show (32:ℕ) = 2^5 by decide,← pow_add,Nat.add_sub_of_le hm]
  have h := (lower g d (by positivity) he hb hr ok).trans (Nat.pow_le_pow_left hs t)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  omega

/-- 对任意奇模数，用低位输入 U*i 使平方满足 C*z ≡ i²。若高位相同，
    去掉公共整块后，剩余部分与 i² 都足够小，可以消掉模号。 -/
private theorem apart (he : 2 ≤ e) {B C : ℕ} (hp : 0 < B) (hn : C*B ≤ n) (hl : L^e ≤ C)
    {i j : Fin L} (hi : C*x ≡ i.val^e [MOD n]) (hj : C*y ≡ j.val^e [MOD n])
    (h : x/B = y/B) : i = j := by
  have small (k : Fin L) : k.val^e < C :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left k.isLt (by omega)) hl
  have same (a : ℕ) : C*a = C*(a/B*B) + C*(a%B) := by
    rw [← mul_add,Nat.div_add_mod' a B]
  have hr := hi.add hj.symm
  rw [same x,same y,h,add_assoc,add_comm (i.val^e),add_assoc] at hr
  have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hr
  have bound (a : ℕ) (k : Fin L) : C*(a%B)+k.val^e < n := by
    have hm := Nat.mul_le_mul_left C (show a%B+1 ≤ B from Nat.mod_lt a hp)
    rw [mul_add,mul_one] at hm
    have := small k
    omega
  have eq := he.eq_of_lt_of_lt (bound x j) (bound y i)
  have hi' := congrArg (fun a => a%C) eq
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (small j),Nat.mod_eq_of_lt (small i)] at hi'
  exact Fin.ext ((Nat.pow_left_injective (n := e) (by omega)) hi'.symm)

/-- 通用整段幂下界。U、C 可以按实际填充位数选取，无需假设模数接近某个特殊值。 -/
theorem exponent_of_capacity {U C : ℕ} (cap : Capacity W m B) (d : Codec K)
    (he : 2 ≤ e) (ho : Odd n) (hn : 1 < n) (hR : 4*n ≤ (2^K)^N) (hm : m ≤ N)
    (hc : 0 < C) (hu : 0 < U) (hr : ((2^K)^N)^(e-1) = U^e*C)
    (ha : C*(2^K)^m ≤ n) (hb : U*L ≤ (2^K)^m) (hl : L^e ≤ C)
    (ok : Powers W d N n e) : L ≤ B := by
  have cp := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  obtain ⟨a,_,ha'⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hn
  have inv : 1 ≡ (2^K)^N*a [MOD n] := by rw [Nat.ModEq, Nat.mod_eq_of_lt hn,ha']
  have low (i : Fin L) : U*i.val < (2^K)^m :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left i.isLt hu) hb
  have ht : (2^K)^m ≤ n := by
    exact (Nat.le_mul_of_pos_left _ hc).trans ha
  have raw (i : Fin L) : U*i.val ≡ (2^K)^N*(a*(U*i.val)) [MOD n] := by
    simpa only [one_mul,mul_assoc] using inv.mul_right (U*i.val)
  choose z hz hv hw using fun i : Fin L =>
    ok _ _ (show U*i.val < 2*n by have := low i; omega) (raw i)
  have reduced (i : Fin L) : C*z i ≡ i.val^e [MOD n] := by
    have cp' : Nat.Coprime (U^e) n := (cp.pow_left (e-1)).of_dvd_left ⟨C,hr⟩
    apply Nat.ModEq.cancel_left_of_coprime cp'.symm
    rw [← mul_assoc,← hr,← mul_pow]
    exact ((hv i).mul_left _).trans (by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ e by omega),← mul_pow]
      exact ((raw i).pow e).symm)
  apply cap (fun i => ready d N (U*i.val) n)
    (fun i => ready d N (z i) n) (ready d (N-m) 0 (n/(2^K)^m)) _ _ hw
  · intro i
    rw [dropReady,Nat.div_eq_of_lt (low i)]
  · have small (i : Fin L) : z i/(2^K)^m < (2^K)^(N-m) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel hm]
      have := hz i
      omega
    intro i j hij
    simp only [dropReady] at hij
    exact apart he (by positivity) ha hl (reduced i) (reduced j) (ready_inj d (small i) (small j) hij)

theorem square_of_capacity {U C : ℕ} (cap : Capacity W m B) (d : Codec K)
    (ho : Odd n) (hn : 1 < n) (hR : 4*n ≤ (2^K)^N) (hm : m ≤ N)
    (hc : 0 < C) (hu : 0 < U) (hr : (2^K)^N = U^2*C)
    (ha : C*(2^K)^m ≤ n) (hb : U*L ≤ (2^K)^m) (hl : L^2 ≤ C)
    (ok : Powers W d N n 2) : L ≤ B :=
  exponent_of_capacity cap d (by decide : 2 ≤ 2) ho hn hR hm hc hu (by simpa using hr) ha hb hl ok

theorem square [Fintype Q] {U C : ℕ} (g : Bool → Rule Q (bits K)) (d : Codec K)
    (ho : Odd n) (hn : 1 < n) (hR : 4*n ≤ (2^K)^N) (hm : m ≤ N)
    (hc : 0 < C) (hu : 0 < U) (hr : (2^K)^N = U^2*C)
    (ha : C*(2^K)^m ≤ n) (hb : U*L ≤ (2^K)^m) (hl : L^2 ≤ C)
    (ok : Computes g d N n 2 t) : L ≤ (Fintype.card Q + 1)^t :=
  square_of_capacity (fixed_capacity g t m) d ho hn hR hm hc hu hr ha hb hl ok

/-- 取低半帧作分界。pad 上界化了缩放相对模数多出的位数。
    整数下取整由自然数除法给出。 -/
theorem bits_of_capacity {pad : ℕ} (cap : Capacity W (N/2) (2^B)) (d : Codec K)
    (ho : Odd n) (hn : 1 < n)
    (hR : 4*n ≤ (2^K)^N) (hp : 2^(K*N-pad) ≤ n) (ok : Powers W d N n 2) :
    (K*(N/2)-pad)/2 ≤ B := by
  let m := N/2
  let l := (K*m-pad)/2
  let j := K*m-l
  let c := K*N-2*j
  have half : K*m*2 ≤ K*N := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left K (Nat.div_mul_le_self N 2)
  by_cases tiny : K*m ≤ pad
  · change l ≤ _
    unfold l
    omega
  have scale : (2^K)^N = (2^j)^2*2^c := by
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    unfold c j l
    omega
  have bound : 2^c*(2^K)^m ≤ n := by
    rw [← pow_mul,← pow_add]
    apply le_trans _ hp
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold c j l
    omega
  have src : 2^j*2^l ≤ (2^K)^m := by
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold j l
    omega
  have dst : (2^l)^2 ≤ 2^c := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold c j l
    omega
  have h := square_of_capacity cap d ho hn hR (show m ≤ N by unfold m; omega) (by positivity)
    (by positivity) scale bound src dst ok
  rwa [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h

theorem square_bits [Fintype Q] {s pad : ℕ} (g : Bool → Rule Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (ho : Odd n) (hn : 1 < n)
    (hR : 4*n ≤ (2^K)^N) (hp : 2^(K*N-pad) ≤ n) (ok : Computes g d N n 2 t) :
    (K*(N/2)-pad)/2 ≤ s*t :=
  bits_of_capacity (W := fixed g t) (by
    intro L src dst base low inj hw
    have h := (fixed_capacity g t (N/2) src dst base low inj hw).trans (Nat.pow_le_pow_left hs t)
    rwa [← pow_mul] at h) d ho hn hR hp ok

/-- 选择整列分界，直接计算整个 e 次幂必须传递的位数。 -/
def demand (K N e pad : ℕ) :=
  (K*(N/e)-pad-(K*N*(e-1))%e)/e

theorem exponent_bits {pad : ℕ} (cap : Capacity W (N-N/e) (2^B)) (d : Codec K)
    (he : 2 ≤ e) (ho : Odd n) (hn : 1 < n)
    (hR : 4*n ≤ (2^K)^N) (hp : 2^(K*N-pad) ≤ n)
    (ok : Powers W d N n e) : demand K N e pad ≤ B := by
  let m := N-N/e
  let D := K*N*(e-1)
  let r := D%e
  let u := D/e
  let l := demand K N e pad
  let j := u-l
  let c := r+l*e
  have he' : 0 < e := by omega
  have hn' : N/e ≤ N := Nat.div_le_self N e
  have sum : K*m + K*(N/e) = K*N := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hn']
  have de : r+u*e = D := by
    rw [Nat.mul_comm u]
    exact Nat.mod_add_div _ _
  have src : u ≤ K*m := by
    have h₁ := Nat.mul_le_mul_left K (Nat.div_mul_le_self N e)
    rw [← Nat.mul_assoc] at h₁
    have hd : D = K*N*e-K*N := by unfold D; rw [Nat.mul_sub,Nat.mul_one]
    have h₃ : K*m*e + K*(N/e)*e = K*N*e := by rw [← Nat.add_mul,sum]
    exact Nat.le_of_mul_le_mul_right (by omega : u*e ≤ K*m*e) he'
  have small : l ≤ u := by
    have h : K*N ≤ D := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.div_le_div_right (show K*(N/e)-pad-r ≤ D by omega)
  by_cases zero : l = 0
  · exact zero.le.trans (Nat.zero_le _)
  have eq : ((2^K)^N)^(e-1) = (2^j)^e*2^c := by
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
    rw [← Nat.mul_assoc K]
    change 2^D = 2^((u-l)*e+(r+l*e))
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right e small
    congr 1
    omega
  have bound : 2^c*(2^K)^m ≤ n := by
    rw [← pow_mul,← pow_add]
    apply le_trans _ hp
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have h : l*e ≤ K*(N/e)-pad-r := Nat.div_mul_le_self _ _
    have := Nat.mul_pos (Nat.pos_of_ne_zero zero) he'
    unfold c
    omega
  have low : 2^j*2^l ≤ (2^K)^m := by
    rw [← pow_add,← pow_mul,show j+l=u from Nat.sub_add_cancel small]
    exact Nat.pow_le_pow_right (by decide) src
  have high : (2^l)^e ≤ 2^c := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have h := exponent_of_capacity cap d he ho hn hR (Nat.sub_le _ _)
    (by positivity) (by positivity) eq bound low high ok
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end BitRace.EF.Criterion.LucasCut
