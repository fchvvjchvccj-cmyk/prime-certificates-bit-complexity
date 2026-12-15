import LucasFive
import LucasCut

/-! 首次双轮去程越过低位前缀时的可达状态数。固定高位，独立改变根和奇模数。 -/
namespace BitRace.EF.Criterion.LucasReach

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair
open LucasPhase (Driver)
variable {K N x n y p : ℕ}

theorem recover (d : Codec K) (hx : x < (2^K)^N) (hy : y < (2^K)^N)
    (hn : n < (2^K)^N) (hp : p < (2^K)^N)
    (h : ready d N x n = ready d N y p) : x = y ∧ n = p := by
  induction N generalizing x n y p with
  | zero => simp only [pow_zero] at *; omega
  | succ N ih =>
    have small (v : ℕ) (hv : v < (2^K)^(N+1)) : v/2^K < (2^K)^N :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    simp only [ready,List.cons.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at h
    obtain ⟨h₁,h₂⟩ := ih (small _ hx) (small _ hy) (small _ hn) (small _ hp) h.2
    have eq (a b : ℕ) (e : digit K a = digit K b) (r : a/2^K = b/2^K) : a = b := by
      have u : a%2^K = b%2^K := congrArg Fin.val e
      have z := Nat.mod_add_div a (2^K)
      rw [r,u,Nat.mod_add_div] at z
      exact z.symm
    exact ⟨eq _ _ h.1.1 h₁,eq _ _ h.1.2.1 h₂⟩

variable (B : Driver K) (d : Codec K)

def state (l : List (Col K)) : B.Payload :=
  let x := walk (LucasBridge.engine d .pair false) (initial K,none,none) (l.take B.len)
  B.beginAt d .pair x.2 x.1

def decode (s : B.Payload) (r : List (Col K)) :=
  let y := both (B.run d .pair) s r
  ((B.unload d .pair y.1).1.2 ++ y.2).map (LucasStop.erase d)

private theorem readout (l r : List (Col K)) (hl : l.length = B.len) :
    decode B d (state B d (l++r)) r =
      (result d (initial K) (l++r)).2.map (LucasStop.erase d) := by
  let g := LucasBridge.engine d .pair
  let u := walk (g false) (initial K,none,none) l
  have hu : u.2.length = B.len := (length_walk _ _ _).trans hl
  have hw : u.1.2 = (none,none) := by
    suffices ∀ (cs : List (Col K)) (q : LucasThin.Control K),
        (walk (g false) q cs).1.2 = q.2 from this l _
    intro cs
    induction cs with
    | nil => intro; rfl
    | cons c cs ih => intro q; rw [walk,ih]; rfl
  have sim := B.correct d .pair u.2 u.1 r hu hw
  have hp := congrArg Prod.fst sim
  have ho := congrArg Prod.snd sim
  have he : (result d (initial K) (l++r)).2 = (both g (initial K,none,none) (l++r)).2 := by
    simp only [g,LucasBridge.engine,LucasWatch.attached]
    rfl
  rw [he,LucasCache.split,state,show (l++r).take B.len = l by rw [← hl,List.take_left]]
  dsimp only [u,g] at hp ho
  dsimp only [decode,g]
  rw [hp,ho]
  rfl

theorem first (e : Full K) (hh : B.len ≤ N) (hN : 2 < N)
    (hn : 0 < n) (hr : 4*n ≤ (2^K)^N) (hx : x < 2*n) :
    decode B d (state B d (ready d N x n)) ((ready d N x n).drop B.len) = ready d N x n := by
  have h := readout B d ((ready d N x n).take B.len) ((ready d N x n).drop B.len)
    (by rw [List.length_take,LucasCache.size,Nat.min_eq_left hh])
  rw [List.take_append_drop] at h
  have g := (groupStep e d hn hr hx (show 0 < N by omega)).2
  rw [ite_eq_left (by omega : 0+2 < N)] at g
  have eq : (result d (initial K) (ready d N x n)).2 = LucasSweep.input e d N x n 2 := g.2.2
  rw [h,eq,LucasStop.erase_input]

/-- 高位共同取 D，根的高位全零。每个输入的模数均为奇数且满足判号器的范围。 -/
theorem reachable (e : Full K) (hh : B.len ≤ N) (hN : 2 < N)
    {D L : ℕ} (hd : 1 ≤ D) (hl : (2^K)^B.len = 2*L)
    (hr : 4*((2^K)^B.len*(D+1)) ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*((2^K)^B.len*D)) :
    ∃ f : Fin ((2^K)^B.len) × Fin L → ℕ × ℕ,
      (∀ i, Odd (f i).2 ∧ (f i).1 < 2*(f i).2 ∧ 4*(f i).2 ≤ (2^K)^N ∧
        (2^K)^N ≤ 4*2^K*(f i).2 ∧
        (ready d N (f i).1 (f i).2).drop B.len = ready d (N-B.len) 0 D) ∧
      Function.Injective (fun i => state B d (ready d N (f i).1 (f i).2)) := by
  let C := (2^K)^B.len
  let f : Fin C × Fin L → ℕ × ℕ := fun i => (i.1.val,C*D+(2*i.2.val+1))
  have hc : 0 < C := by unfold C; positivity
  have hcd : C ≤ C*D := Nat.le_mul_of_pos_right _ hd
  change C = 2*L at hl
  change 4*(C*(D+1)) ≤ _ at hr
  rw [Nat.mul_add,mul_one] at hr
  change _ ≤ 4*2^K*(C*D) at hu
  have bounds (i : Fin C × Fin L) :
      Odd (f i).2 ∧ (f i).1 < 2*(f i).2 ∧ 4*(f i).2 ≤ (2^K)^N ∧
      (2^K)^N ≤ 4*2^K*(f i).2 ∧
      (ready d N (f i).1 (f i).2).drop B.len = ready d (N-B.len) 0 D := by
    have ha := i.1.isLt
    have hb : 2*i.2.val+1 < C := by omega
    dsimp only [f]
    refine ⟨⟨L*D+i.2.val,by linarith only [congrArg (· * D) hl]⟩,by omega,by omega,hu.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
    rw [LucasCut.dropReady,Nat.div_eq_of_lt ha, Nat.add_comm (C*D),Nat.add_mul_div_left _ _ hc,
      Nat.div_eq_of_lt hb,zero_add]
  refine ⟨f,bounds,?_⟩
  intro i j he
  obtain ⟨_,hi,ri,_,si⟩ := bounds i
  obtain ⟨_,hj,rj,_,sj⟩ := bounds j
  have h := first B d e hh hN (by omega : 0 < (f i).2) ri hi
  dsimp only at he
  rw [he,si,← sj,first B d e hh hN (by omega) rj hj] at h
  obtain ⟨a,b⟩ := recover d (by omega) (by omega) (by omega) (by omega) h
  dsimp only [f] at a b
  exact Prod.ext (Fin.ext a.symm) (Fin.ext (by omega))

/-- 对任何实现该接口的控制器，驻留 H 列至少要有 2KH-1 位。
    可选 N = H+u+1，使这族模数位长固定在 K(H+u)。 -/
theorem minimum [Fintype B.Payload] (hk : 5 ≤ K) (hh : 0 < B.len) (u : ℕ) (hu : 0 < u) :
    2^(2*K*B.len-1) ≤ Fintype.card B.Payload := by
  let L := 2^(K*B.len-1)
  let D := 2^(K*u-1)
  have half (i : ℕ) (hi : 0 < i) : (2^K)^i = 2*2^(K*i-1) := by
    have hi' : 1 ≤ K*i := Nat.mul_pos (by omega) hi
    rw [← pow_mul,← pow_succ',Nat.sub_add_cancel hi']
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hD : (2^K)^u = 2*D := half u hu
  have hL : (2^K)^B.len = 2*L := half B.len hh
  have hk' : 4 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ K)
  have hr : 4*((2^K)^B.len*(D+1)) ≤ (2^K)^(B.len+u+1) := by
    rw [pow_succ,pow_add,hD]
    calc
      _ ≤ (2^K)^B.len*(2*D)*4 := by
        linarith only [Nat.mul_le_mul_left ((2^K)^B.len) hd]
      _ ≤ _ := Nat.mul_le_mul_left _ hk'
  have hw : (2^K)^(B.len+u+1) ≤ 4*2^K*((2^K)^B.len*D) := by
    rw [pow_succ,pow_add,hD]
    linarith only [Nat.zero_le ((2^K)^B.len*D*2^K)]
  obtain ⟨e⟩ := MulDigit.codec_exists K
  obtain ⟨d⟩ := LucasSweep.codec_exists K
  obtain ⟨f,_,hf⟩ := reachable B d e (by omega) (by omega) hd hL hr hw
  have h := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_mul] at h
  unfold L at h
  rw [← pow_add] at h
  have hpos : 0 < K*B.len := Nat.mul_pos (by omega) hh
  rw [show 2*K*B.len-1 = K*B.len + (K*B.len-1) by rw [mul_assoc];omega]
  exact h

end BitRace.EF.Criterion.LucasReach
