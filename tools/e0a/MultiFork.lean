import MultiGuard

/-! 固定窗口内，从一个含打包种子和模数的三轨帧开始，生成两份差值积并执行末乘。 -/
namespace BitRace.OrbitEnd.Multi.Fork
open EF.Criterion Replay Sweep Feed LucasSweep
open LucasTrie (Seed seed)

variable {K N n z k : ℕ} (d : Codec K) (A B : List Row)
abbrev Place (K N : ℕ) := LucasFork.Place K N (Stream.State K)

def output (f : ℕ → ℕ → ℕ) (s : Seed K N) : Seed K N :=
  seed K N (f s.2.val s.1.val) s.2.val

noncomputable def table (N : ℕ) : Place K N → Cmd (Place K N) :=
  LucasFork.code d (output fun n z => first n z A B) (output fun n z => second n z B)
    (Stream.initial K none) (fun s => LucasFocus.inject LucasFork.jump (Stream.machine d s))

def bill (K N : ℕ) := LucasFork.price K N + Stream.time K N

theorem outputEq (f : ℕ → ℕ → ℕ) (hz : z<(2^K)^N) (hn : n<(2^K)^N) :
    output f (seed K N z n) = seed K N (f n z) n := by
  rw [output,show (seed K N z n).2.val = n from Nat.mod_eq_of_lt hn,
    show (seed K N z n).1.val = z from Nat.mod_eq_of_lt hz]

theorem run (u a b : Bits) (hn : 0<N) (ho : Odd n) (hr : 4*n≤(2^K)^N) (hz : z<(2^K)^N) :
    Runs (table d A B N) (LucasFork.entry d) u (stack (ready d N z n) a) b
      (timed (bill K N) (.halt (verdict n z A B))) := by
  have pos := ho.pos
  have h : n<(2^K)^N := by omega
  obtain ⟨l,r⟩ := fits (A:=A) (B:=B) (z:=z) pos
  rw [bill,timed_add,stack,← LucasTrie.frameSeed d hz h]
  apply LucasFork.run
  apply LucasFork.embedded
  rw [outputEq _ hz h,outputEq _ hz h,LucasTrie.frameSeed d (l.trans h) h,
    LucasTrie.frameSeed d (r.trans h) h,←hitEq pos]
  exact Stream.halt d u a b (s:=none) ⟨rfl,rfl⟩ hn ho hr (by omega) (by omega)

theorem finite (N : ℕ) :
    ∃ k, ∃ j : Replay.Addr (Place K N) ≃ Fin (k+1), j (active (LucasFork.entry d))=0 :=
  Replay.addresses (S:=Place K N) (LucasFork.entry d)

theorem compiled (j : Replay.Addr (Place K N) ≃ Fin (k+1)) (u a b c : Bits)
    (hn : 0<N) (ho : Odd n) (hr : 4*n≤(2^K)^N) (hz : z<(2^K)^N) :
    let t := bill K N+2
    let eval := fun m => loop (compile j (table d A B N) false) false m
      (j (active (LucasFork.entry d))) u c (stack (ready d N z n) a) b []
    eval t=some (verdict n z A B && c.isEmpty,[]) ∧ eval (t-1)=none ∧
    ((verdict n z A B && c.isEmpty)=true → n.Prime) := by
  have h := ver j (run d A B u a b hn ho hr hz) c
  exact ⟨(h _).trans (ite_eq_left le_rfl),(h _).trans (ite_eq_right (by omega)),
    fun y => enough (Bool.and_eq_true_iff.mp y).1⟩

theorem success (j : Replay.Addr (Place K N) ≃ Fin (k+1)) (u a b : Bits)
    (hn : 0<N) (ho : Odd n) (hr : 4*n≤(2^K)^N) (space : n^2≤(2^K)^N)
    (hp : n.Prime) (ok : ∀ r ∈ A++B, Valid n r)
    (big : 1 < mass (A++B)) (price : score n (mass (A++B))=true) :
    (n-1)^2 < 2*(good n (keys (A++B))).card ∧ ∀ v ∈ good n (keys (A++B)),
      loop (compile j (table d A B N) false) false (bill K N+2)
        (j (active (LucasFork.entry d))) u []
        (stack (ready d N (v.1+n*v.2) n) a) b [] = some (true,[]) := by
  refine ⟨dense hp ok,?_⟩
  rintro ⟨g,h⟩ m
  obtain ⟨x,y⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp m).1
  have hg : g<n := (Finset.mem_Ico.mp x).2
  have hh : h<n := (Finset.mem_Ico.mp y).2
  have hz : g+n*h < (2^K)^N := by
    have l := Nat.mul_le_mul_left n hh
    rw [Nat.mul_succ] at l
    rw [sq] at space
    omega
  have ans := (compiled d A B j u a b [] hn ho hr hz).1
  rw [issuePass hp ok big price m] at ans
  exact ans

theorem prices : bill 16 3+2=2416 ∧ bill 16384 9+2=17695480 ∧
    bill 16384 10+2=21627804 := by decide +kernel

end BitRace.OrbitEnd.Multi.Fork
