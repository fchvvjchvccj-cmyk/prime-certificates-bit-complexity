import LucasCache

/-! 把相邻 H 个三轨列作为一个物理窗口读取。中间各列的标记位全部保留，
外部标准帧的位串和栈底逐位不变。中间状态的热点位在窗口内重复。 -/
namespace BitRace.EF.Criterion.LucasTiles
open BitRace.Replay Sweep MulDigit LucasSweep LucasPair
variable {K H N : ℕ} (d : Codec K)

def width (K H : ℕ) := (bits K+1)*H-1

theorem width_eq (K H : ℕ) [NeZero H] : width K H+1 = (bits K+1)*H := by
  have : 0 < (bits K+1)*H := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos H)
  unfold width
  omega

def split : ℕ → ℕ → ℕ → ℕ → Bool → List (Col K)
  | 0,_,_,_,_ => []
  | h+1,x,n,z,m => d (digit K x,digit K n,digit K z,m) ::
      split h (x/2^K) (n/2^K) (z/2^K) m

theorem length (h x n z : ℕ) (m : Bool) : (split d h x n z m).length = h := by
  induction h generalizing x n z <;> simp [split, *]

private theorem low (h x n : ℕ) :
    split d h (x % (2^K)^h) (n % (2^K)^h) 0 false = ready d h x n := by
  induction h generalizing x n with
  | zero => rfl
  | succ h ih =>
    rw [split,ready,pow_succ',Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      Nat.zero_div,ih]
    have a (t : ℕ) : digit K (t % (2^K*(2^K)^h)) = digit K t := by
      exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
    rw [a,a]
    rfl

private theorem recover {h x y n p z t : ℕ} {m f : Bool}
    (hx : x < (2^K)^h) (hy : y < (2^K)^h) (hn : n < (2^K)^h) (hp : p < (2^K)^h)
    (hz : z < (2^K)^h) (ht : t < (2^K)^h)
    (he : split d h x n z m = split d h y p t f) :
    x=y ∧ n=p ∧ z=t ∧ (0<h → m=f) := by
  induction h generalizing x y n p z t with
  | zero => simp only [pow_zero] at *; omega
  | succ h ih =>
    have small (v : ℕ) (hv : v < (2^K)^(h+1)) : v/2^K < (2^K)^h :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    simp only [split,List.cons.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at he
    obtain ⟨a,b,c,_⟩ := ih (small _ hx) (small _ hy) (small _ hn) (small _ hp)
      (small _ hz) (small _ ht) he.2
    have join (i j : ℕ) (e : digit K i = digit K j) (r : i/2^K = j/2^K) : i=j := by
      have u : i%2^K = j%2^K := congrArg Fin.val e
      have g := Nat.mod_add_div i (2^K)
      rw [r,u,Nat.mod_add_div] at g
      exact g.symm
    exact ⟨join _ _ he.1.1 a,join _ _ he.1.2.1 b,join _ _ he.1.2.2.1 c,fun _ => he.1.2.2.2⟩

variable [NeZero H] (e : Codec (K*H))

def rows (c : Col (K*H)) :=
  let v := e.symm c
  split d H v.1.val v.2.1.val v.2.2.1.val v.2.2.2

def encode (c : Col (K*H)) : Column (width K H) :=
  ⟨(layout (rows d e c)).tail,by rw [List.length_tail,layout_length,rows,length];rfl⟩

theorem head (c : Col (K*H)) : true :: (encode d e c).val = layout (rows d e c) := by
  have h : (rows d e c).length = H := length _ _ _ _ _ _
  cases g : rows d e c with
  | nil => rw [g,List.length_nil] at h; exact (NeZero.ne H h.symm).elim
  | cons a l => simp only [encode,g];rfl

theorem injective : Function.Injective (encode d e) := by
  intro s t h
  have eq : layout (rows d e s) = layout (rows d e t) := by rw [← head,← head,h]
  have g := congrArg (LucasCache.unpack (bits K) H) eq
  rw [LucasCache.decode _ (by rw [rows,length]),LucasCache.decode _ (by rw [rows,length])] at g
  have small (v : Digit (K*H)) : v.val < (2^K)^H := by rw [← pow_mul];exact v.isLt
  obtain ⟨a,b,c,m⟩ := recover d (small _) (small _) (small _) (small _) (small _) (small _) g
  exact e.symm.injective (Prod.ext (Fin.ext a) (Prod.ext (Fin.ext b)
    (Prod.ext (Fin.ext c) (m (NeZero.pos H)))))

private theorem cat (h n x p : ℕ) :
    ready d (h+n) x p = ready d h x p ++ ready d n (x/(2^K)^h) (p/(2^K)^h) := by
  induction h generalizing x p with
  | zero => simp [ready]
  | succ h ih =>
    rw [Nat.succ_add,ready,ready,ih,pow_succ',Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    rfl

theorem same (N x n : ℕ) :
    layout ((ready e N x n).map (encode d e)) = layout (ready d (H*N) x n) := by
  induction N generalizing x n with
  | zero => simp [ready,layout]
  | succ N ih =>
    rw [Nat.mul_succ,Nat.add_comm (H*N) H,cat d H,layout_append,ready,List.map_cons,layout,ih]
    have y : rows d e (e (digit (K*H) x,digit (K*H) n,0,false)) = ready d H x n := by
      rw [rows,Equiv.symm_apply_apply]
      change split d H (x % 2^(K*H)) (n % 2^(K*H)) 0 false = _
      rw [pow_mul,low]
    rw [← y,← head,← pow_mul]
    rfl

end BitRace.EF.Criterion.LucasTiles
