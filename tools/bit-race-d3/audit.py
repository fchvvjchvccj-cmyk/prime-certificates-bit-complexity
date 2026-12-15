"""核对冻结原文、ABCD 总装、竞速归约和导入声明的公理依赖。"""
from pathlib import Path
import hashlib
import re
import sys

# 以原题文字的 SHA-256 为基准，避免复验依赖私人目录或在线题库。
mod = "Conjectures.PrimeCertificates.FasterUniformBitRace"
base = Path("lean", *mod.split("."))
single = "Conjectures.PrimeCertificates.UniformPairResearch"
out = Path(sys.argv[1])


def frozen_statement():
    entry = base.with_suffix(".lean").read_text(encoding="utf-8")
    statement = entry.split("def Frozen : Prop := ", 1)[1].split("\n\n", 1)[0]
    assert hashlib.sha256(statement.encode()).hexdigest() == (
        "01f9a26256f47eaf7baeaef7304c4e01922138144592c61bee430e7f4802fc37"
    )
    return statement


def prepare():
    statement = frozen_statement()
    # 独立核对冻结局部定义、全部非竞速条件与完整结论。
    defs = statement.split("    ∃ (k h", 1)[0]
    types, run = defs.split("    let run :=", 1)
    loop = run.split("      let loop := ", 1)[1].split("      loop 0 ", 1)[0]
    correct = statement.split("      ∀ b ≥ b₀,", 1)[0].rstrip()
    assert correct.endswith("∧")
    for name in ("path", "bill", "miller", "G"):
        correct = correct.replace("let " + name + " :=", "let _" + name + " :=")
    body = f"""import BitRace.BatchRace
import BitRace.CompressionBarrier
import BitRace.Replay.Composite.CountPlan
import BitRace.PrefixRace
import BitRace.Replay.Composite.GapPlan
import BitRace.EF.Criterion
import BitRace.Replay.Composite.SquareBudget
import BitRace.ShortRace
import BitRace.Replay.Composite.PrefixTrace
import BitRace.Replay.Composite.PrefixBudget
import BitRace.Replay.Composite.OddWord
import BitRace.Replay.Composite.Prefix
import BitRace.Replay.Composite.Repunit

open BitRace BitRace.D3

theorem frozenDefs : ({defs}    Bits = BitRace.Bits ∧ Code = BitRace.Code ∧
    run = BitRace.run ∧ edges = CM.edges ∧ path = CM.path ∧ bill = CM.bill ∧
    budget = OneBit.budget ∧ miller = D3.miller ∧ miller = BitRace.miller ∧
    weight = OneBit.weight) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem frozenLoop : ({types}    ∀ (k : ℕ) (P : Code k) (coins : Bool) (t : ℕ),
      let loop := {loop}      loop = BitRace.loop P coins t) := by
  intros
  rfl

theorem frozenCorrect : ({correct[:-1]}) := by
  obtain ⟨k, gen, ver, u, _, hc, _⟩ := fixed_correct
  exact ⟨k, k, gen, ver, 65, OneBit.Z, OneBit.out, fun n _ => u n + 1, OneBit.ans,
    fun n => Machines.verifyTime (u n), hc 65 le_rfl⟩

theorem frozenMiller : ∀ b : ℕ, 65 ≤ b →
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧ b ^ 2 < BitRace.miller p :=
  fun b hb => BitRace.exists_miller_gt_sq b (by omega)

theorem frozenUse (h : FastDecider) : ({statement}) :=
  Integration.frozen_of_fastDecider h

theorem frozenMinima : ({statement}) ↔ ∃ (M : Machines) (b₀ : ℕ),
    65 ≤ b₀ ∧ GeneratorCorrect M ∧ VerifierCorrect M ∧ ∀ b ≥ b₀,
      (∀ p : ℕ, p.Prime → p.size = b → M.G p < (CM.U b : ℚ)) ∧
      (∀ n c, Nat.size n = b → List.length c ≤ BitRace.budget b → M.v n c < CM.V b) :=
  Integration.frozen_iff_minima

theorem frozenJobs : ({statement}) ↔
    ∃ P : EF.Candidate, EF.VerifierJob P ∧ EF.GeneratorJob P :=
  EF.frozen_iff_jobs

theorem frozenParts : ({statement}) ↔ ∃ (P : EF.Candidate) (B : Replay.Bounds),
    EF.VerifierJob P ∧ Replay.Balanced B ∧ Replay.F1 P B ∧ Replay.F2 P B ∧ Replay.F3 P B :=
  Replay.frozen_iff_parts

theorem checkedReplay {{S : Type}} {{k : ℕ}} (P : Replay.Plan S)
    (e : Replay.Addr S ≃ Fin (k+1)) (entry : e (Replay.active P.start) = 0)
    (valid : Replay.Valid P.tree) :
    GeneratorCorrect (P.machine e) ∧ VerifierCorrect (P.machine e) ∧
      (EF.VerifierJob (P.candidate e entry valid) ↔
        Replay.PrimeRejections (P.machine e) ∧ Replay.Nonprimes (P.machine e)) :=
  ⟨P.generatorCorrect e entry valid, P.verifierCorrect e entry valid,
    Replay.verifier_iff_E23 P e entry valid⟩

theorem checkedTiming {{S : Type}} {{k : ℕ}} (P : Replay.Plan S)
    (e : Replay.Addr S ≃ Fin (k+1)) :
    (∀ n, ∀ z ∈ (P.machine e).Z n, ∀ d : Bits,
        (P.machine e).v n (z ++ d) = (P.tree n).time z + 1) ∧
    (∀ n, ∀ z ∈ (P.machine e).Z n, ∀ c : Bits, c <+: z → c ≠ z →
        (P.machine e).v n c ≤ (P.tree n).time z) :=
  Replay.replay_timing P e

theorem frozenOdd {{S : Type}} [Fintype S] (P : Replay.OddPlan S) {{m : ℕ}} (hm : 65 ≤ m)
    (safe : ∀ n : ℕ, n % 2 = 1 → ∀ z, (P.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ (n.size < m → z.length ≤ BitRace.budget n.size))
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m → n.Prime → ∃ z, (P.tree n).accept z = true)
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ BitRace.budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size)
    (profit : ∀ p : ℕ, p % 2 = 1 → m ≤ p.size → p.Prime →
      1 < Replay.Tree.credit (CM.U p.size) (P.tree p)) : ({statement}) :=
  P.frozen hm safe small reject profit

theorem unrestrictedReplay {{S : Type}} {{k : ℕ}} (P : Replay.Plan S)
    (e : Replay.Addr S ≃ Fin (k+1)) (entry : e (Replay.active P.start) = 0)
    (valid : Replay.Valid P.tree) :
    EF.VerifierJob (P.candidate e entry valid) ↔
      Replay.AllPrimeRejections (P.machine e) ∧ Replay.AllNonprimes (P.machine e) :=
  Replay.verifier_iff_all_E23 P e entry valid

theorem checkedFallback {{S : Type}} {{k h : ℕ}} (D : Replay.Fallback.Scheme S)
    (e : Replay.Fallback.Label S ≃ Fin (k+1)) (v : Replay.Addr S ≃ Fin (h+1))
    (hg : e (Replay.Fallback.enter none D.q) = 0) (hv : v (Replay.active D.q) = 0)
    (e2 : Replay.PrimeRejections (D.plan.machine v)) :
    GeneratorCorrect (D.pair e v) ∧ VerifierCorrect (D.pair e v) ∧
    (EF.VerifierJob (D.candidate e v hg hv) ↔ EF.VerifierJob (D.plan.candidate v hv D.valid)) ∧
    (EF.GeneratorJob (D.candidate e v hg hv) ↔ D.Room) :=
  ⟨D.generator e v hg, D.verifier e v hv, D.verifier_unchanged e v hg hv,
    D.generator_iff_room e v hg hv e2⟩

theorem frozenFallback {{S : Type}} [Fintype S] (D : Replay.Fallback.Fork S)
    (frame : D.Framed) {{m C : ℕ}}
    (ver : ∀ n : ℕ, m ≤ n.size → D.A n + max (D.L n) (D.R n) + 3 < CM.V n.size)
    (short : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
       D.L p ≤ p.size + C ∨ D.R p ≤ p.size + C) : ({statement}) :=
  D.frozen_of_one_linear_test frame ver short

theorem sameVerifierExample :
    ∃ D R : EF.Candidate,
      HEq D.M.ver R.M.ver ∧ D.M.v = R.M.v ∧ D.M.ans = R.M.ans ∧
      (∀ p : ℕ, p.Prime → Replay.successMass D.M p = 1 ∧
        Replay.failureWork D.M p = 0 ∧ Replay.successMass R.M p = 1 / 2 ∧
        R.M.G p = 2 * (D.M.G p + 1)) ∧
      (Replay.PrimeRejections D.M → EF.GeneratorJob D) := by
  obtain ⟨D, R, u, _, v, t, a, cost, _, win⟩ := Replay.Fallback.Tagged.unconditional_pair
  refine ⟨D, R, v, t, a, fun p hp => ?_, win⟩
  obtain ⟨mass, fail, half, fast, slow, _⟩ := cost p hp
  refine ⟨mass, fail, half, ?_⟩
  rw [fast, slow]
  push_cast
  ring

theorem frozenConstant : ({statement}) ↔
    ∃ (P : EF.Candidate) (m C : ℕ), ∀ b ≥ m,
      (∀ p : ℕ, p.Prime → p.size = b → P.M.G p ≤ (CM.U b : ℚ) + C) ∧
      (∀ (n : ℕ) (w : Bits), n.size = b → w.length ≤ BitRace.budget b →
        P.M.v n w ≤ CM.V b + C) :=
  StackSaving.frozen_iff_constant

theorem frozenGeneratorSlack : ({statement}) ↔
    ∃ (P : EF.Candidate) (C : ℕ), EF.VerifierJob P ∧ StackSaving.WeakF P.M C :=
  StackSaving.frozen_iff_weak_F

theorem frozenTeam (P : EF.Candidate) {{T : ℕ → Replay.Tree}} {{a b c : ℕ}}
    (replay : Handoff.Replays P.M T) (e2 : Handoff.E2 P.M a)
    (e3 : Handoff.E3 P.M b) (hf : StackSaving.WeakF P.M c) : ({statement}) :=
  Handoff.frozen_of_E2_E3_F P replay e2 e3 hf

theorem frozenTwoTests {{S : Type}} [Fintype S] (D : Replay.Fallback.Fork S)
    (frame : D.Framed) {{m a b C : ℕ}}
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size →
      D.A p + max (D.L p) (D.R p) + 3 ≤ CM.V p.size + a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size →
      D.A n + max (D.L n) (D.R n) + 3 ≤ CM.V n.size + b)
    (cheap : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
      min (D.L p) (D.R p) ≤ 2 * p.size + C) : ({statement}) :=
  Handoff.TwoTests.frozen_of_short D frame e2 e3 cheap

theorem checkedStackSaving (P : EF.Candidate) (d : ℕ) :
    ∃ D : EF.Candidate, HEq P.M.ver D.M.ver ∧ P.M.v = D.M.v ∧
      P.M.Z = D.M.Z ∧ P.M.out = D.M.out ∧
      (∀ n, ∀ z ∈ P.M.Z n, D.M.g n z ≤ P.M.g n z) ∧
      D.M.k + 1 = 10^d * (P.M.k+1) ∧
      ∀ p : ℕ, p.Prime → max 3 (10^(d-1) * (P.M.k+1) + 1) ≤ p.size →
        D.M.G p + d ≤ P.M.G p := by
  obtain ⟨D, keep, le, states, speed⟩ := StackSaving.save_bounded P d
  exact ⟨D, keep.verifier, keep.clock, keep.leaves, keep.outputs, le, states, speed⟩

theorem checkedEnvelope (b : ℕ) :
    2 * b^2 + 15*b + 27*(b-4).size ≤ 3 * CM.U b + 9314 ∧
    2 * b^2 + 9*b + 18*(b-4).size ≤ 3 * CM.V b + 8876 :=
  CM.envelope_le b

theorem checkedBuffer {{S : Type}} {{k h : ℕ}} (P : Replay.Plan S)
    (g : Replay.Deferred.Label S 1 ≃ Fin (k+1)) (v : Replay.Addr S ≃ Fin (h+1))
    (valid : Replay.Valid P.tree) {{p : ℕ}} (hp : p.Prime) :
    (Replay.Deferred.pair P g v).G p + (1 - (P.tree p).mass) / (P.tree p).mass =
      (P.machine v).G p :=
  Replay.Deferred.one_bit_gain P v g valid hp

theorem frozenVerifierCases : ({statement}) ↔
    ∃ P : EF.Candidate, EF.AcceptedJob P ∧ EF.PrimeRejectJob P ∧
      EF.NonprimeJob P ∧ EF.GeneratorJob P :=
  EF.frozen_iff_verifier_cases

theorem order_frozen {{S : Type}} [Fintype S] (B : WordScan.Backend S)
    {{a c m : ℕ}} (hm : 1024 + 2*a ≤ m)
    (sound : ∀ n : ℕ, ∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime)
    (small : ∀ p : ℕ, p.Prime → p.size < m →
      ∃ z : Bits, z.length = WordScan.width p.size ∧ B.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Coverage p) : ({statement}) :=
  B.frozen hm sound small e2 e3 cover

theorem order_rate {{k p q u : ℕ}} {{T : Replay.Tree}} (hk : 2 ≤ k) (hi : k ≤ 6)
    (hp : p.Prime) (hb : 256 ≤ p.size)
    (src : EF.Criterion.OddCredit.Source k p q u)
    (route : OrderSample.SingleRoute T k p q u) :
    2 * (p.size : ℚ) * (1 - T.mass) < 1 :=
  (OrderSample.short_spec hp (by omega)
    (OrderSample.single_packet hk (OrderSample.small_k hk hi hb) hp hb src route)).2

theorem order_cost {{S : Type}} (B : WordScan.Backend S)
    (n : ℕ) (z : Bits) (hz : z.length = WordScan.width n.size) :
    (B.tree n).time z + 1 = 2*n.size + 2*WordScan.width n.size + B.work n z + 4 ∧
    (B.tree n).cost z = 2*n.size + 3*WordScan.width n.size + B.work n z + 3 :=
  B.clocks n z hz

theorem order_verifier {{S : Type}} {{k : ℕ}} (P : Replay.Plan S)
    (e : Replay.Addr S ≃ Fin (k+1)) (entry : e (Replay.active P.start) = 0)
    (valid : Replay.Valid P.tree) :
    let C := P.candidate e entry valid
    EF.VerifierJob C ↔ EF.PrimeRejectJob C ∧ EF.NonprimeJob C :=
  OrderSample.E23_partner P e entry valid

theorem universalWord {{n : ℕ}} (large : 2048 ≤ n.size) :
    n.Prime ↔ ∃ x ∈ Finset.Ico (2 ^ WordScan.width n.size) (2 * 2^WordScan.width n.size),
      EF.Criterion.LargeOrder.test n x = true :=
  ShortOrder.prime_iff_short large

theorem universalRate {{S : Type}} (B : WordScan.Backend S) {{p : ℕ}} (hp : p.Prime)
    (hb : 2048 ≤ p.size) (hit : ShortOrder.Hits B p) :
    2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1 :=
  ShortOrder.rate B hp hb hit

theorem uniformPayment {{S : Type}} (B : WordScan.Backend S) {{a m : ℕ}} (hm : 2048+2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (hit : ∀ p : ℕ, p.Prime → m ≤ p.size → ShortOrder.Hits B p) :
    ∀ b ≥ m, Replay.GenerateAll B.tree b :=
  ShortOrder.F_from_E2 B hm e2 hit

theorem uniformFrozen {{S : Type}} [Fintype S] (B : WordScan.Backend S) {{a c m : ℕ}}
    (hm : 2048 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime))
    (spec : ∀ n : ℕ, m ≤ n.size → ShortOrder.Implements B n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : ({statement}) :=
  ShortOrder.frozen B hm small spec e2 e3

theorem noDiscSound {{n x u : ℕ}} {{l : List ℕ}} (pr : ∀ q ∈ l, Nat.Prime q)
    (yes : ShortOrder.projected n x u l = true) : n.Prime :=
  ShortOrder.projected_sound pr yes

theorem sharedBase {{n : ℕ}} (large : 131072 ≤ n.size) :
    n.Prime ↔ ∃ x ∈ Finset.Ico (2^WordScan.width n.size) (2*2^WordScan.width n.size),
      ∀ u l, ShortOrder.Split n u l → u ≤ 2^(n.size/256) →
        ShortOrder.projected n x u l = true :=
  ShortOrder.prime_iff_ready large

theorem splitFailures {{p : ℕ}} (hp : p.Prime) (hb : 131072 ≤ p.size)
    {{A : Finset ℕ}} (small : ∀ x ∈ A, 0 < x ∧ x < 2*2^WordScan.width p.size)
    (fail : ∀ x ∈ A, ¬ShortOrder.Ready p x) : 2*p.size*A.card < 2^WordScan.width p.size :=
  ShortOrder.count_not_ready hp hb small fail

theorem splitPayment {{S : Type}} (B : WordScan.Backend S) {{a m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → ShortOrder.CoversSplit B p) :
    ∀ b ≥ m, Replay.GenerateAll B.tree b :=
  ShortOrder.square_F B hm e2 cover

theorem splitFrozen {{S : Type}} [Fintype S] (B : WordScan.Backend S) {{a c m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ n : ℕ, m ≤ n.size → ShortOrder.SafeSplit B n)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → ShortOrder.CoversSplit B p)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : ({statement}) :=
  ShortOrder.square_frozen B hm small safe cover e2 e3

open ShortOrder.Prefix in
theorem prefixSound {{n x : ℕ}} {{auth : ℕ → Bool}} {{l : List ℕ}}
    (ok : ∀ q, auth q = true → Nat.Prime q) (accept : (test auth n x l).yes = true) :
    n.Prime := sound ok accept

open ShortOrder.Prefix in
theorem prefixBad {{p : ℕ}} (hp : p.Prime) (hb : 131072 ≤ p.size)
    {{A : Finset ℕ}} (small : ∀ x ∈ A, 0 < x ∧ x < 2*2^WordScan.width p.size)
    (bad : ∀ x ∈ A, ∃ auth l, Covers p auth l ∧ (test auth p x l).yes = false) :
    2*p.size*A.card < 2^WordScan.width p.size := all_lists hp hb small bad

open ShortOrder.Prefix in
theorem prefixRequests (auth : ℕ → Bool) (n x : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) :
    let r := scan auth n x l e f c seen
    r.powers.length ≤ l.length + (if seen then 0 else 1) ∧ r.certify.length ≤ l.length :=
  requests auth n x l e f c seen

theorem prefixPayment {{S : Type}} (B : WordScan.Backend S) {{auth : ℕ → Bool}} {{a m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (spec : ∀ p : ℕ, p.Prime → m ≤ p.size → ShortOrder.Prefix.Implements B auth p) :
    ∀ b ≥ m, Replay.GenerateAll B.tree b :=
  ShortOrder.Prefix.pay_F B hm e2 spec

theorem prefixFrozen {{S : Type}} [Fintype S] (B : WordScan.Backend S) {{auth : ℕ → Bool}} {{a c m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (spec : ∀ n : ℕ, m ≤ n.size → ShortOrder.Prefix.Implements B auth n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : ({statement}) :=
  ShortOrder.Prefix.frozen B hm small safe spec e2 e3

theorem markedFrame (z : Bits) :
    (8 * OrderSample.base z + 3).bits.reverse = true :: (z.reverse ++ [false,true,true]) :=
  Marked.bits z

theorem markedRare {{p : ℕ}} (hp : p.Prime) (hb : 131072 ≤ p.size) (s : ZMod p) (hs : s ≠ 0)
    {{D : Finset Bits}} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*s) ≤ 2^ShortOrder.height p.size) :
    2 * p.size * D.card < 2^WordScan.width p.size :=
  Marked.scaled_rare hp hb s hs len bad

theorem markedClocks {{S : Type}} (B : Marked.Core S) (n : ℕ) (z : Bits)
    (hz : z.length = WordScan.width n.size) :
    (B.tree n).time z + 1 = 2*n.size + 2*WordScan.width n.size + B.work n z + 7 ∧
    (B.tree n).cost z = 2*n.size + 3*WordScan.width n.size + B.work n z + 6 :=
  B.clocks n z hz

theorem markedReject {{n a : ℕ}} (hn : 1 < n) (h : orderOf (a : ZMod n) ∣ 12) :
    Marked.screen n a 12 = false :=
  Marked.block_twelve hn h

theorem rawCompare {{p R x t : ℕ}} (hp : p.Prime) (hc : R.Coprime p)
    (px : 0 < x) (hx : x < p) (ht : t < 2*p)
    (out : t ≡ (Marked.MontGuard.decode p R x)^12*x [MOD p]) :
    Marked.keepWord p x t = Marked.screen p (Marked.MontGuard.decode p R x) 12 :=
  Marked.keep_correct hp hc px hx ht out

theorem rawCost {{b K : ℕ}} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    64 * EF.Criterion.Mont.clock K ((b+K+1)/K) (EF.Criterion.Binary.calls 13) ≤ b^2 :=
  Marked.MontGuard.small_share hk hb

theorem rawPayment {{S : Type}} (B : Marked.Core S) {{auth : ℕ → Bool}} {{a m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (h : ∀ p : ℕ, p.Prime → m ≤ p.size → ∃ R, B.Raw auth R p) :
    ∀ b ≥ m, Replay.GenerateAll B.tree b :=
  B.raw_F hm e2 h

theorem markedFrozen {{S : Type}} [Fintype S] (B : Marked.Core S) {{auth : ℕ → Bool}} {{a c m : ℕ}}
    (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (spec : ∀ n : ℕ, m ≤ n.size → B.Implements auth n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : ({statement}) :=
  B.frozen hm small safe spec e2 e3

open Marked.MontGuard in
theorem guardExit {{p g x : ℕ}} (hp : p.Prime) (pos : 0 < x) (lt : x < p) :
    decide (g^12*x ≡ x [MOD p]) = true ↔ orderOf (g : ZMod p) ∣ 12 :=
  exit_iff hp pos lt

open Marked.MontGuard in
theorem guardBudget {{b K : ℕ}} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    64 * ((5*((b+K+1)/K)+6)*((20*K+8)*((b+K+1)/K)+4)) ≤ b^2 := by
  simpa only [total_eq,limbs] using circuit_share hk hb

open Marked.MontGuard EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay in
theorem fullGuard {{K n x y : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    {{go : Bool → S}} {{next : S → Cmd (Board K ⊕ S)}} {{u a b : Bits}} {{tree : Tree}}
    (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (ho : Odd n) (hx : x < n)
    (r : Runs (table e d go next)
      (.inr (go (decide ((decode n ((2^K)^limbs n.size K) x)^12*x ≡ x [MOD n])))) u
      (stack (sheet e d (limbs n.size K) 0 0 n x 0 x) a) b tree) :
    Runs (table e d go next) (beginAt K 0) u
      (stack (sheet e d (limbs n.size K) 0 y n x 0 x) a) b
      (timed (total K (limbs n.size K)) tree) ∧
    64 * total K (limbs n.size K) ≤ n.size^2 :=
  complete_pass hk hb ho hx r

open BitRace.Frame in
theorem rawFrame {{K n x : ℕ}} {{S : Type}}
    {{e : EF.Criterion.MulDigit.Lane K ≃ EF.Criterion.Sweep.Column (EF.Criterion.MulDigit.width K)}}
    {{d : EF.Criterion.Mont.Ext K}} (L : S → Replay.Cmd S) (s : S)
    {{u : Bits}} {{tree : Replay.Tree}} (hk : 0 < K)
    (r : Replay.Runs L s u (EF.Criterion.Sweep.stack
      (ready e d (Marked.MontGuard.limbs n.size K) n x) []) [] tree) :
    Replay.Runs (BitRace.Frame.table e d L s) (reader .sep) u n.bits.reverse x.bits.reverse
      (EF.Criterion.Sweep.timed (BitRace.Frame.cost K n x) tree) :=
  BitRace.Frame.load e d L s hk r

open BitRace.Frame Marked.MontGuard EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
  EF.Criterion.Mont Replay in
theorem preparedGuard {{K n x : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    {{go : Bool → S}} {{next : S → Cmd (Marked.MontGuard.Board K ⊕ S)}} {{u : Bits}} {{tree : Tree}}
    (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (ho : Odd n) (hx : x < n)
    (r : Runs (Marked.MontGuard.table e d go next) (.inr (go (BitRace.Frame.reject K n x))) u
      (stack (ready e d (limbs n.size K) n x) []) [] tree) :
    Runs (BitRace.Frame.table e d (Marked.MontGuard.table e d go next) (beginAt K 0))
      (reader .sep) u n.bits.reverse x.bits.reverse
      (timed (BitRace.Frame.cost K n x + total K (limbs n.size K)) tree) ∧
    64 * BitRace.Frame.full K n x ≤ n.size^2 :=
  BitRace.Frame.through hk hb ho hx r

theorem preparedCost {{K n x : ℕ}} (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hx : x.size ≤ n.size) :
    64 * (2*n.size + 3*WordScan.width n.size + 6 +
      (BitRace.Frame.cost K n x + Marked.MontGuard.total K (Marked.MontGuard.limbs n.size K))) ≤ n.size^2 :=
  BitRace.Frame.all_bound hk hb hx

theorem preparedReject {{K p : ℕ}} {{z : Bits}} (hp : p.Prime) (hb : 2048 ≤ p.size)
    (len : z.length = WordScan.width p.size) :
    BitRace.Frame.reject K p (Marked.base z) = true ↔
      orderOf (Marked.MontGuard.decode p ((2^K)^Marked.MontGuard.limbs p.size K)
        (Marked.base z) : ZMod p) ∣ 12 :=
  BitRace.Frame.rejects_exactly hp hb len

open BitRace.Dispatch in
theorem gateEven {{M n : ℕ}} {{S : Type}} (L : S → Replay.Cmd S) (q : S) {{x b : Bits}}
    (hs : M ≤ n.size) (he : ¬ Odd n) :
    Replay.Runs (BitRace.Dispatch.table M L q) (.inl .boot) x n.bits.reverse b
      (EF.Criterion.Sweep.timed (3*n.size+2) (.halt false)) :=
  BitRace.Dispatch.even L q hs he

open BitRace.Dispatch in
theorem gateSmall {{M n : ℕ}} {{S : Type}} (L : S → Replay.Cmd S) (q : S) {{x b : Bits}}
    (hs : n.size < M) :
    Replay.Runs (BitRace.Dispatch.table M L q) (.inl .boot) x n.bits.reverse b
      (EF.Criterion.Sweep.timed (3*n.size+2) (.halt (decide n.Prime))) :=
  BitRace.Dispatch.small L q hs

open BitRace.Dispatch in
theorem gateLive {{M n : ℕ}} {{S : Type}} (L : S → Replay.Cmd S) (q : S) {{x b : Bits}}
    {{t : Replay.Tree}} (hs : M ≤ n.size) (ho : Odd n) (r : Replay.Runs L q x n.bits.reverse b t) :
    Replay.Runs (BitRace.Dispatch.table M L q) (.inl .boot) x n.bits.reverse b
      (EF.Criterion.Sweep.timed (6*n.size+3) t) :=
  BitRace.Dispatch.live L q hs ho r

theorem gateShare (Q : ℕ) :
    ∃ K : ℕ, 16384 ≤ K ∧ ∀ n x : ℕ, 8*K ≤ n.size → x.size ≤ n.size →
      Q * (BitRace.Frame.full K n x + (6*n.size+3)) ≤ n.size^2 :=
  BitRace.Frame.uniform_share Q

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem gateF {{K M Q c : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K + 2*c ≤ M) (hq : 2 ≤ Q)
    (fits : 236*Q ≤ K) (cover : J.Covers)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p c) :
    ∀ b ≥ M, Replay.GenerateAll (J.core hk (by omega)).tree b :=
  J.generator hk hm hq fits cover e2

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem gateFrozen {{K M Q a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M) (hq : 2 ≤ Q) (fits : 236*Q ≤ K)
    (good : J.Covers) (safe : J.Safe)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Allow Q n c) : ({statement}) :=
  J.frozen hk hm hq fits good safe e2 e3

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem concreteMargin {{M : ℕ}} {{e : Lane 16384 ≃ Column (width 16384)}} {{d : Ext 16384}}
    {{S : Type}} [Fintype S] (J : Job e d M S)
    (hm : 131072 ≤ M) (good : J.Covers) (safe : J.Safe)
    (time : ∀ n z, reached 16384 M n z → 23 * J.steps n z ≤ 15*n.size^2) : ({statement}) :=
  J.block_16384 hm good safe time

open ShortOrder.Prefix in
theorem reusedSound {{n x : ℕ}} {{auth : ℕ → Bool}} {{l : List ℕ}}
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (h : (Reuse.test auth n x l).yes = true) : n.Prime :=
  Reuse.sound safe h

open ShortOrder.Prefix in
theorem reusedDominates {{n x : ℕ}} {{auth : ℕ → Bool}} {{l : List ℕ}}
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (h : (test auth n x l).yes = true) : (Reuse.test auth n x l).yes = true :=
  Reuse.dominates safe h

open ShortOrder.Prefix in
theorem reusedRequests (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) :
    let r := Reuse.test auth n a l
    r.gcd = none ∧ r.certify.Nodup ∧ 2 ∉ r.certify ∧ r.powers.length ≤ l.length+1 := by
  have b := Reuse.test_budget auth n a l
  exact ⟨b.none,b.unique,fun h => (b.fresh _ h).1 rfl,b.maxPow⟩

open ShortOrder.Prefix in
theorem reusedHalf {{n a k : ℕ}} {{l : List ℕ}} {{auth : ℕ → Bool}}
    (hn : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : 2^(k+1) ∣ n-1) (big : Long n (2^(k+1))) (neg : a^((n-1)/2)%n = n-1) :
    Reuse.test auth n a (List.replicate (k+1) 2 ++ l) =
      ⟨true,[(n-1)/2],[],none⟩ :=
  Reuse.half_trace hn ha lt dv big neg

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem reusedFrozen {{K M Q a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S) {{auth : ℕ → Bool}}
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M) (hq : 2 ≤ Q) (fits : 236*Q ≤ K)
    (ok : ∀ q, auth q = true → Nat.Prime q) (impl : ShortOrder.Prefix.Reuse.Implements J auth)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Allow Q n c) : ({statement}) :=
  ShortOrder.Prefix.Reuse.frozen J hk hm hq fits ok impl e2 e3

open ShortOrder.Prefix in
theorem memoAccept {{n a : ℕ}} {{auth save : ℕ → Bool}} {{l : List ℕ}}
    (safe : ∀ q, auth q = true → Nat.Prime q) (ok : (Memo.test save auth n a l).yes = true) :
    (Reuse.test auth n a l).yes = true :=
  Reuse.memo_success safe ok

open ShortOrder.Prefix in
theorem noUnitRequest :
    let r := Reuse.test (fun _ => false) 97 5 [2,2,2,2]
    r.yes = true ∧ ¬ PaidPower 97 5 r.powers :=
  Reuse.witness

open ShortOrder.Prefix.Reuse in
theorem unavoidableSize {{n a : ℕ}} {{auth : ℕ → Bool}} {{l : List ℕ}}
    (hn : 5 ≤ n) (ok : (test auth n a l).yes = true) :
    ∃ d ∈ (test auth n a l).powers, n-1 ≤ d^2 :=
  large_request hn ok

open ShortOrder.Prefix.Reuse in
theorem oneReadWrite {{n m C t : ℕ}} {{r : ShortOrder.Prefix.Report}}
    (hb : 65 ≤ n.size) (hc : C ≤ n.size)
    (large : Large n r) (made : Depth r m) (pay : 2*m*n.size ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t :=
  two_passes hb hc large made pay

open ShortOrder.Prefix.Reuse in
theorem necessaryMass {{b : ℕ}} {{t : Replay.Tree}} (hb : 65 ≤ b) (pay : t.Pays b) :
    (b : ℚ)-30 < 3*(b : ℚ)*((t.leaves.filter fun z => t.cost z < b*(b-2)).sum weight) :=
  cheap_mass hb pay

open ShortOrder.Prefix.Reuse BitRace.Dispatch EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep in
theorem verifierWord {{K M p C : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (good : J.Covers) (hc : C ≤ p.size)
    (e2 : (J.core hk hm).Deadline p C) :
    ∃ z, reached K M p z ∧ J.yes p z = true ∧
      ¬ FullSteps p (ShortOrder.Prefix.Reuse.raw K p z) (J.steps p z) :=
  avoid_one J hk hm hp big good hc e2

open ShortOrder.Prefix.Reuse BitRace.Dispatch EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep in
theorem fastWordMass {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (good : J.Covers)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, (p.size : ℚ)-33 < 3*p.size*(D.sum weight) ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        ¬ FullSteps p (ShortOrder.Prefix.Reuse.raw K p z) (J.steps p z) :=
  escape J hk hm hp big good gen

theorem fixedBill {{K b : ℕ}} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    215*b^2 + 2*K*(28*b) ≤ 2*K*BitRace.Dispatch.fixed K b :=
  BitRace.Dispatch.fixed_lower hk hb

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem meanWork {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∑ z ∈ ((J.core hk hm).tree p).leaves, weight z * J.charged p z <
        (2/3-215/(2*(K:ℚ)))*(p.size:ℚ)^2-20*p.size :=
  J.mean_bound hk hm hp big gen

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem highSavings {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ H : Finset Bits, (∀ z, z ∈ H ↔ z.length = WordScan.width p.size ∧ high K p z) ∧
      (1/3+215/(2*(K:ℚ)))*(p.size:ℚ)^2 + 35/2*p.size + 1 <
        ∑ z ∈ H, weight z * ((p.size:ℚ)*(p.size-2)-J.steps p z) :=
  J.signed_saving hk hm hp big gen

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem fullShare {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, (1/3 + 215/(2*(K:ℚ)))*(p.size:ℚ) + 35/2 < p.size*D.sum weight ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        J.steps p z < p.size*(p.size-2) ∧
        ¬ ShortOrder.Prefix.Reuse.FullSteps p (ShortOrder.Prefix.Reuse.raw K p z) (J.steps p z) :=
  J.strict_escape hk hm hp big good gen

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem partialShare {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, 3/2*(215/(2*(K:ℚ)))*(p.size:ℚ)+55/2 < p.size*D.sum weight ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        3*J.steps p z < 2*p.size*(p.size-2) :=
  J.compressed_escape hk hm hp big good gen

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem verifierCut {{K M n c : ℕ}} {{z : Bits}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hit : reached K M n z)
    (hc : c ≤ n.size) (clock : (J.core hk hm).Deadline n c) :
    3*J.steps n z < 2*n.size*(n.size-2) :=
  J.verifier_cut hk hm hit hc clock

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem exactPerWord {{K M n : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}}
    {{d : Ext K}} (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ n.size) (c : ℕ) :
    (J.core hk hm).Deadline n c ↔ ∀ z, reached K M n z →
      BitRace.Dispatch.fixed K n.size + J.steps n z + 1 ≤ CM.V n.size + c + WordScan.width n.size :=
  J.exact_deadline hk hm big c

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem exactRetry {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}}
    {{d : Ext K}} (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) :
    let t := (J.core hk hm).tree p
    t.Pays p.size ↔
      (BitRace.Dispatch.fixed K p.size : ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
        + (CM.U p.size : ℚ) * (t.bad.sum weight) < CM.U p.size :=
  J.exact_retry hk hm hp big

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem exactPayment {{K M a : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}}
    {{d : Ext K}} (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (cover : J.Covers)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, Replay.GenerateAll (J.core hk (by omega)).tree b :=
  J.from_remaining hk hm cover e2

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem exactFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (cover : J.Covers) (safe : J.Safe)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : ({statement}) :=
  J.from_exact_time hk hm cover safe e2 e3

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem unrestrictedCoverage {{K M a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : J.Safe)
    (gen : ∀ p : ℕ, p.Prime → M ≤ p.size →
      let t := (J.core hk hm).tree p
      (BitRace.Dispatch.fixed K p.size : ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
        + (CM.U p.size : ℚ)*(t.bad.sum weight) < CM.U p.size)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : ({statement}) :=
  J.from_exact_retry hk hm safe gen e2 e3

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem samplingFloor {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    3/2*(215/(2*(K:ℚ))) < ((J.core hk hm).tree p).mass :=
  J.rate_floor hk hm hp big gen

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem countedFrequency {{K M : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (J : Job e d M S) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (r p : ℕ) :
    J.Frequent hk hm r p ↔
      2^WordScan.width p.size ≤ (r+1)*((J.core hk hm).tree p).good.card :=
  J.frequency_iff hk hm r p

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem tenthCoverage {{K M : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : J.Safe)
    (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm 9 p)
    (limits : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Limits p (p.size^2/2) (p.size^2/512))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0) : ({statement}) :=
  J.tenth hk hm safe freq limits e3

open BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem arbitraryRate {{K M r : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hr : 1 ≤ r) (fits : 2832*(r+1) ≤ K) (safe : J.Safe)
    (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm r p)
    (limits : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Limits p (p.size^2/2) (p.size^2/(12*r)))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0) : ({statement}) :=
  J.any_constant hk hm hr fits safe freq limits e3

open ShortOrder.Triples in
theorem signedCoverage {{p : ℕ}} (hp : p.Prime) (hb : 2048 ≤ p.size) {{c : ZMod p}} (hc : c ≠ 0)
    {{D : Finset Bits}} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Miss p (loose p.size) c z) :
    2*p.size*D.card < 2^WordScan.width p.size :=
  uniform_signed hp hb hc len bad

open ShortOrder.Triples in
theorem signedQuarter {{p : ℕ}} (hp : p.Prime) (hb : 131072 ≤ p.size) {{c : ZMod p}} (hc : c ≠ 0)
    {{D : Finset Bits}} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Miss p (p.size/4) c z) :
    2*p.size*D.card < 2^WordScan.width p.size :=
  quarter hp hb hc len bad

open ShortOrder.Triples in
theorem signedLimit {{p r : ℕ}} (hr : 2 ≤ r) (hp : p.Prime) (hb : start r ≤ p.size)
    {{c : ZMod p}} (hc : c ≠ 0) {{D : Finset Bits}}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤
      2^((p.size+1)/2+(p.size/2-p.size/r))) :
    2*p.size*D.card < 2^WordScan.width p.size :=
  near_full hr hp hb hc len bad

open ShortOrder.Triples BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont
  EF.Criterion.Sweep in
theorem signedPayment {{K M a : ℕ}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S) {{auth : ℕ → Bool}}
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (impl : ∀ p : ℕ, p.Prime → M ≤ p.size → Implements J auth (fun b => b/4) p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, Replay.GenerateAll (J.core hk (by omega)).tree b :=
  ShortOrder.Triples.generator J hk hm (fun _ hp hs => rate_quarter hp (by omega)) impl e2

open ShortOrder.Triples BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont
  EF.Criterion.Sweep in
theorem signedFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S) {{auth : ℕ → Bool}}
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (ok : ∀ q, auth q = true → Nat.Prime q)
    (impl : ∀ n : ℕ, M ≤ n.size → Implements J auth (fun b => b/4) n)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : ({statement}) :=
  quarter_frozen J hk hm ok impl e2 e3

open AffineBox in
theorem affineDivisor {{n q x R H : ℕ}} (hn : 0 < n) (ok : Pass n x R H)
    (prime : q.Prime) (dv : q ∣ n) : (H+1)^2 ≤ q :=
  grid_bound prime (ok.1.of_dvd_left dv) (separates hn ok prime dv)

open AffineBox in
theorem affineCertificate {{n R : ℕ}} (hb : 2048 ≤ n.size) (cop : n.Coprime R) :
    n.Prime ↔ ∃ z : Bits, z.length = WordScan.width n.size ∧ sizeTest n (Marked.base z) R = true :=
  prime_iff hb cop

open AffineBox in
theorem affineMiss {{p R : ℕ}} (hp : p.Prime) (hb : 2048 ≤ p.size) (cop : p.Coprime R)
    {{D : Finset Bits}} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, sizeTest p (Marked.base z) R = false) :
    2^(p.size/32)*D.card < 2^WordScan.width p.size :=
  few hp hb cop len bad

open AffineBox in
theorem affineGuard {{p K : ℕ}} (hp : p.Prime) (hb : 2048 ≤ p.size) {{D : Finset Bits}}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Frame.reject K p (Marked.base z) = true) : D.card ≤ 12 :=
  guard_count hp hb len bad

open AffineBox BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem affinePayment {{K M a : ℕ}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (impl : ∀ p : ℕ, p.Prime → M ≤ p.size → Implements J p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, Replay.GenerateAll (J.core hk (by omega)).tree b :=
  AffineBox.generator J hk hm impl e2

open AffineBox BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem affineFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (impl : ∀ n : ℕ, M ≤ n.size → Implements J n)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : ({statement}) :=
  AffineBox.frozen J hk hm impl e2 e3

open AffineBox.Cut in
theorem cutSteps {{n H : ℕ}} (g : ZMod n) (hn : H < n) :
    walk H (2*H.size) n g.val 0 1 = true ↔ Short g H := probe_iff hn

open AffineBox AffineBox.Cut in
theorem cutRejection {{n H x R : ℕ}} (hn : H < n) (stop : reject n x R H = true) :
    test n x R H = false := early hn stop

open AffineBox AffineBox.Cut in
theorem cutCompleteness {{p : ℕ}} (hp : p.Prime) (hb : 2048 ≤ p.size) (x K : ℕ) :
    reject p x (radix K p) (side p.size) = true ↔ sizeTest p x (radix K p) = false :=
  prime_guard hp hb K

open AffineBox AffineBox.Cut in
theorem cutRare {{n R : ℕ}} (hb : 2048 ≤ n.size) (cop : n.Coprime R)
    {{D : Finset Bits}} (len : ∀ z ∈ D, z.length = WordScan.width n.size)
    (bad : ∀ z ∈ D, reject n (Marked.base z) R (side n.size) = true) :
    2^(n.size/32)*D.card < 2^WordScan.width n.size :=
  few_stops hb cop len bad

open AffineBox AffineBox.Cut in
theorem cutInsufficient {{n R : ℕ}} (hb : 2048 ≤ n.size) (cop : n.Coprime R) (comp : ¬ n.Prime) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧
      Separate n (Marked.base z) R (side n.size) ∧
      ¬ Separate n.minFac (Marked.base z) R (side n.size) ∧
      sizeTest n (Marked.base z) R = false :=
  proper_failure hb cop comp

open Octant in
theorem octBalance {{K d : ℕ}} (f : Octant.Target K) (n : ℕ) (hd : 3 ≤ d) {{t : Replay.Tree}}
    (leaf : ∀ z : Bits, z ∈ t.leaves ↔ z.length = d) :
    8*(chosen f n t).sum weight = 1 := eighth f n hd leaf

open Octant Replay in
theorem octFastMiss {{S : Type}} {{L : S → Cmd S}} {{q : S}} {{v a : Bits}}
    (len : v.length = 3) (bad : v ≠ [false,false,false]) :
    price v ≤ 4 ∧ Runs (Octant.table L q) (.inl .enter) [] (true::(v++a)) []
      (TwoTests.ticks (price v) false) := ⟨price_le _,Octant.no len bad⟩

open Octant Replay in
theorem octRestore {{S : Type}} {{L : S → Cmd S}} {{q : S}} {{a : Bits}} {{k : ℕ}} {{ok : Bool}}
    (r : Runs L q [] (true::false::false::false::a) [] (TwoTests.ticks k ok)) :
    Runs (Octant.table L q) (.inl .enter) [] (true::false::false::false::a) []
      (TwoTests.ticks (8+k) ok) := Octant.yes r

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem octDue {{K M : ℕ}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) {{n : ℕ}} (hn : M ≤ n.size) (c : ℕ) :
    (T.job large big).Remaining n c ↔ T.Due n c := T.deadline large big hn c

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem octStrong {{K M : ℕ}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) {{p : ℕ}} (hp : p.Prime) (hb : M ≤ p.size)
    (ratio : T.Risk p 128) (time : T.Limit p (p.size^2/2)) :
    (((T.job large big).core large big).tree p).Pays p.size ∧
      (T.job large big).Remaining p 0 :=
  ⟨T.paid large big hp hb (Or.inl ⟨ratio,time⟩),T.prime_budget large big hb (Or.inl ⟨ratio,time⟩)⟩

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem octPayment {{K M : ℕ}} {{S : Type}}
    {{e : Lane K ≃ Column (width K)}} {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M)
    (valid : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p) :
    ∀ b ≥ M, Replay.GenerateAll ((T.job large big).core large big).tree b := T.generate large big valid

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem octFrozen {{K M : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) {{c : ℕ}}
    (ok : T.Safe) (valid : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : ({statement}) :=
  T.frozen large big ok valid e3

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem octBox {{K M : ℕ}} {{S : Type}} [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) {{c : ℕ}}
    (ok : T.Box) (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : ({statement}) :=
  T.box_frozen large big ok limit e3

open Relations in
theorem relationPrime {{I : Type}} [Fintype I] [DecidableEq I] {{n : ℕ}} {{x : I → ℕ}}
    {{E : I → Link I}} (hn : 1 < n) (valid : Valid n x E)
    {{i : I}} (h : live n (x i)) (det : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) : n.Prime :=
  prime_of_links hn valid h det size

open Relations in
theorem relationProjection {{I J : Type}} [Fintype I] [DecidableEq I] [Fintype J]
    {{n F q : ℕ}} {{x : I → ℕ}} {{E : J → Link I}} {{i : I}}
    (proof : OrderData n F x E i) (prime : q.Prime) (dv : q ∣ n) :
    F ∣ q-1 := congruence proof prime dv

open Relations in
theorem relationBound (F : ℕ) :
    Fintype.card (Relations.Node F) ≤ 5+5*(F.size+1)^2 ∧
    Fintype.card (Relations.Task F.size (request F)) ≤ 6+5*(F.size+1)^2 :=
  Relations.budget F

open Relations in
theorem relationDistinct (F : ℕ) (j : Relations.Task F.size (request F)) :
    let r := network F j
    r.a.val < r.b.val ∧ r.b.val < r.c.val ∧ r.a.val+r.b.val = r.c.val :=
  indices (request_size F) j

open Relations in
theorem relationUnits {{n F : ℕ}} {{x : Diagram F}}
    (rows : Rows n x) (hF : 3 ≤ F) (zero : x (key F 0) = 1) (last : x (key F F) = 1) :
    ∀ i, (x i).Coprime n := propagate rows hF zero last

open Relations in
theorem relationCheck {{n F : ℕ}} {{x : Diagram F}} (ok : batch n F x = true) : n.Prime :=
  batch_prime ok

open Relations in
theorem relationHit {{p K : ℕ}} {{z : Bits}} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (len : z.length = WordScan.width p.size) (hi : Dispatch.high K p z) : Offered K p z :=
  Relations.complete hp hb len hi

open Relations Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem relationRisk {{p K M : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (hp : p.Prime) (hb : 131072 ≤ p.size) (big : M ≤ p.size) (ok : Solves T) :
    T.Risk p (2*p.size) := Relations.risk T hp hb big ok

open Relations Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem relationFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : Solves T)
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : ({statement}) :=
  Relations.frozen T large big ok limit e3

open Relations Relations.Volume in
theorem linkVolume {{I : Type}} [Fintype I] [DecidableEq I] {{E : I → Link I}}
    (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime) (large : 5 < (matrix E).det.natAbs) :
    ((matrix E).det.natAbs:ℝ)^2 ≤ (14/5:ℝ)^Fintype.card I := integer_bound dist pr large

open Relations Relations.Volume in
theorem linkCount {{I : Type}} [Fintype I] [DecidableEq I] {{E : I → Link I}} {{n : ℕ}}
    (hb : 2048 ≤ n.size) (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) : 35*n.size < 52*Fintype.card I+105 :=
  Relations.Volume.labels hb dist pr size

open Relations Relations.Volume in
theorem linkOverflow {{I : Type}} [Fintype I] [DecidableEq I] {{E : I → Link I}} {{n t : ℕ}}
    (hb : 2048 ≤ n.size) (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) (writes : Fintype.card I*n.size ≤ t) :
    CM.U n.size + 2*n.size < t := Relations.Volume.overflow hb dist pr size writes

open Relations Relations.Volume BitRace.Dispatch EF.Criterion.MulDigit EF.Criterion.Mont
  EF.Criterion.Sweep in
theorem linkBudget {{I : Type}} [Fintype I] [DecidableEq I] {{E : I → Link I}}
    {{n K M c : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}} (J : Job e d M S)
    (hb : 2048 ≤ n.size) (add : c ≤ n.size) (dist : Distinct E)
    (pr : (matrix E).det.natAbs.Prime) (size : n < ((matrix E).det.natAbs+1)^2)
    {{z : Bits}} (hit : reached K M n z) (writes : Fintype.card I*n.size ≤ J.steps n z) :
    ¬ J.Remaining n c :=
  Relations.Volume.clock J hb add dist pr size hit writes

open Offset in
theorem offsetSmall {{n H : ℕ}} (g : ZMod n) (low : H^2 ≤ n) (size : n < H^3) :
    ∃ w : Offset.Four, w.Small H ∧ w.Distinct ∧ 0 < w.slope ∧ w.Holds g :=
  of_drift (drift g low size)

open Offset in
theorem offsetTwo {{n : ℕ}} (hb : 2048 ≤ n.size) {{z : Bits}} (len : z.length = WordScan.width n.size) :
    (∃ a b, Offset.Double n (Offset.full n z) (2*Offset.width n.size) a b) ∧
    (∃ a b, Offset.Double n (center n (Marked.base z)) (2*Offset.width n.size) a b) :=
  Offset.both hb len

open Offset in
theorem offsetIndependent {{a b : Four}} {{n y H : ℕ}} (pos : 0 < n)
    (h : Offset.Double n y H a b) (g : ℚ) :
    ¬ (g*a.slope+(a.constant : ℚ) = 0 ∧ g*b.slope+(b.constant : ℚ) = 0) :=
  no_common_lift pos h g

open Offset.Ratio in
theorem offsetTwice {{I : Type}} [Fintype I] [DecidableEq I] {{n r : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Row I}} (hn : 1 < n) (h : Offset.Ratio.Valid n x E) {{i : I}}
    (le : x none ≤ x (some i)) (diff : n.Coprime ((x (some i)-x none)*(x (some i)+x none)))
    (pr : r.Prime) (cert : (mat E).det.natAbs ∣ 2*r) (size : n < (r+1)^2) : n.Prime :=
  doubled hn h le diff pr cert size

open Offset.Moment in
theorem offsetMoment {{F : Type}} [Field F] [Fintype F] {{f : F → ℚ}}
    (mean : ∑ x, f x = 0) (A : Finset F) :
    ∑ c, ∑ x, sample f A c x ^ 2 = A.card * (Fintype.card F * mass f) := total mean A

theorem offsetRectangle {{F : Type}} [Field F] [Fintype F] [DecidableEq F]
    {{A B : Finset F}} {{y : F}} (D : ℕ) (hy : y ≠ 0) (cover : Fintype.card F < A.card * B.card)
    (rows : ∀ i ∈ A, ∀ j ∈ B, (j+i)^D = y^D) :
    ∀ u : F, u ≠ 0 → u^D = 1 :=
  Offset.Moment.trivial D hy cover rows

open Offset in
theorem offsetCriterion {{n : ℕ}} (hb : 2048 ≤ n.size) {{z : Bits}}
    (len : z.length = WordScan.width n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧ Offset.Window n (Offset.full n z) (Offset.width n.size) ∧
      Offset.Flat n (Offset.full n z) (Offset.width n.size) := Offset.criterion hb len

open Offset in
theorem offsetCheck {{I : Type}} [Fintype I] [DecidableEq I]
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{n y k : ℕ}}
    (pass : Offset.Check n y k x E = true) : n.Prime := Offset.checked pass

open Offset in
theorem offsetCount {{I : Type}} [Fintype I] {{x : Option I → ℕ}} {{y k : ℕ}}
    (cover : Offset.Covers x y k) : 2*k ≤ Fintype.card I + 1 :=
  label_lower cover

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem offsetFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (T : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : Offset.Certified T)
    (ready : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : ({statement}) :=
  Offset.frozen T large big ok ready e3

open ShortSeeds in
theorem seedMissing {{T s J t : ℕ}} (hT : 2 ≤ T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (ht : t ≤ T*J)
    {{D : Finset ℕ}} (sub : D ⊆ Finset.range T)
    (bad : ∀ i ∈ D, ¬ ShortSeeds.Smooth T (t+1+i)) : 2*s*D.card ≤ (s-1)*T :=
  smooth_count hT span ht sub bad

open ShortSeeds in
theorem seedFill {{M T s J D : ℕ}} [NeZero M] {{g : ZMod M}} (hs : 1 ≤ s)
    (hT : 2 ≤ T) (enough : s^2 < T) (span : (3*(J+1))^(2*s) ≤ T^(s-1))
    (cover : s^2*M < T^2*J) (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) :
    ∀ u : (ZMod M)ˣ, ShortSeeds.member g u :=
  ShortSeeds.fill hs hT enough span cover pos eq seed

open ShortSeeds in
theorem seedSound {{n T J s : ℕ}} (hn : 1 < n) (ns : n.sqrt^2 ≠ n) (hs : 1 ≤ s)
    (hT : 2 ≤ T) (enough : s^2 < T) (span : (3*(J+1))^(2*s) ≤ T^(s-1))
    (room : s^2*n < T^3*J) (ok : Rich n T) : n.Prime :=
  ShortSeeds.prime hn ns hs hT enough span room ok

open ShortSeeds in
theorem seedExact {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧ Rich n (2^((2*(n.size+2*n.size.size+3))/7+1)) :=
  ShortSeeds.criterion hb

open ShortSeeds in
theorem seedPivot {{I : Type}} [DecidableEq I] [Fintype I] {{G : Type}} [CommGroup G]
    {{x : I → G}} {{A : Matrix I I ℤ}} {{i : I}} {{v : I → ℤ}}
    (rows : ∀ j, Relations.eval x (A j) = 1) (good : Pivot A i v) (k : I) :
    x k ∈ Subgroup.zpowers (Relations.eval x v) := lifts rows good k

open ShortSeeds in
theorem seedNoLogs {{I : Type}} [Fintype I] [DecidableEq I] {{n : ℕ}} {{x : Option I → ℕ}}
    {{E : I → Offset.Ratio.Row I}} {{i : I}} {{v : I → ℤ}} (hb : 2048 ≤ n.size)
    (ok : ShortSeeds.test n (ShortSeeds.limit n.size) x E i v = true) : n.Prime :=
  ShortSeeds.verified hb ok

open ShortSeeds in
theorem seedTable {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : ShortSeeds.Table.Label n (ShortSeeds.limit n.size) l,
      ShortSeeds.Table.check n (ShortSeeds.limit n.size) l x = true :=
  ShortSeeds.Table.complete hb

open ShortSeeds in
theorem seedNodes (n T : ℕ) (l : ℕ → ℕ) :
    Fintype.card (ShortSeeds.Table.Node n T l) ≤ 5 + (T+1)*((n.size+1)*5) ∧
    Fintype.card (Relations.Task n.size (ShortSeeds.Table.wants n T l)) ≤ 6 + (T+1)*((n.size+1)*5) :=
  ShortSeeds.Table.cost n T l

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem seedFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.frozen B large big ok time e3

open ShortSeeds ShortSeeds.Fiber in
theorem seedFiber {{M D : ℕ}} [NeZero M] {{g : ZMod M}} (prev : Earlier g)
    (pos : 0 < D) (eq : g^D = 1) (u : (ZMod M)ˣ) (δ z : ZMod M) (nz : δ ≠ 0) :
    ∑ c, color g u (z+c*δ) = 0 := ShortSeeds.Fiber.cancel prev pos eq u δ z nz

open ShortSeeds ShortSeeds.Fiber in
theorem seedLong {{M T s U D : ℕ}} [NeZero M] {{g : ZMod M}}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (enough : s^2 < T)
    (span : (3*(2*U+1))^(2*s) ≤ T^(s-1)) (cover : s^2*M < (T*U)^2)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) :
    ∀ u : (ZMod M)ˣ, ShortSeeds.member g u :=
  fill_small hs hT enough span pos M (NeZero.pos _) cover eq seed

open ShortSeeds ShortSeeds.Fiber in
theorem seedSemiprime {{n p q T : ℕ}} (eq : n = p*q) (gt : 1 < p)
    (pr : q.Prime) (size : T^2 < q) (hT : 0 < T) (ok : Rich n T) :
    T^14 ≤ 2^153*(p-1)^8 := unequal eq gt pr size hT ok

open ShortSeeds ShortSeeds.Fiber in
theorem seedNinths {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧
      Rich n (2^(2*((n.size+2)/3+n.size.size+5)/3+1)) :=
  ShortSeeds.Fiber.criterion hb

open ShortSeeds ShortSeeds.Fiber in
theorem seedShrink {{b : ℕ}} (hb : 2048 ≤ b) :
    cutoff b < ShortSeeds.limit b := smaller hb

open ShortSeeds ShortSeeds.Fiber in
theorem seedReducedCheck {{I : Type}} [Fintype I] [DecidableEq I] {{n : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{i : I}} {{v : I → ℤ}} (hb : 2048 ≤ n.size)
    (ok : ShortSeeds.test n (cutoff n.size) x E i v = true) : n.Prime :=
  ShortSeeds.Fiber.verified hb ok

open ShortSeeds ShortSeeds.Fiber in
theorem seedReducedTable {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : ShortSeeds.Table.Label n (cutoff n.size) l,
      ShortSeeds.Table.check n (cutoff n.size) l x = true :=
  ShortSeeds.Fiber.table hb

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem fiberFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Fiber.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Fiber.frozen B large big ok time e3

open ShortSeeds.Gap in
theorem gapMissing {{n T : ℕ}} (hn : 1 < n) (hT : 0 < T) (unit : ShortSeeds.Seeds n T) :
    T*(n-n.totient) ≤ n*n.size := nonunits hn hT unit

open ShortSeeds.Gap in
theorem gapProducts {{n a k : ℕ}} [NeZero n] {{H : Subgroup (ZMod n)ˣ}}
    (seed : Has H (2^a)) (size : (2^a)^k < n) :
    (EF.Criterion.primesAt a).card.choose k ≤ Nat.card H :=
  ShortSeeds.Gap.count seed size

open ShortSeeds.Gap in
theorem gapSubgroup {{n : ℕ}} (hb : 2048 ≤ n.size)
    (H : Subgroup (ZMod n)ˣ) (seed : Has H (cutoff n.size)) (div : Nat.card H ∣ n-1) :
    n.Prime := prime_of_subgroup hb H seed div

open ShortSeeds.Gap in
theorem gapSize {{b : ℕ}} (hb : 2048 ≤ b) :
    (ShortSeeds.Gap.bits b)^2 < 2*b*(b.size+5) := root_bound hb

open ShortSeeds.Gap in
theorem gapLimit {{b t : ℕ}} (hb : 2048 ≤ b) (bt : 16*t^4 ≤ b) :
    (2^((b-1)/((b/(b.size+5)).sqrt-1)))^t < 2^b := subexponential hb bt

open ShortSeeds.Gap in
theorem gapRich {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ ShortSeeds.Rich n (cutoff n.size) := ShortSeeds.Gap.criterion hb

open ShortSeeds.Gap in
theorem gapDeterminant {{I : Type}} [Fintype I] [DecidableEq I] {{G : Type}} [CommGroup G]
    {{x : I → G}} {{A : Matrix I I ℤ}} (rows : ∀ j, Relations.eval x (A j) = 1) :
    Nat.card (ShortSeeds.Gap.image x) ∣ A.det.natAbs := ShortSeeds.Gap.order rows

open ShortSeeds.Gap in
theorem gapGraph {{n : ℕ}} {{I : Type}} [Fintype I] [DecidableEq I]
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}}
    (hb : 2048 ≤ n.size) (ok : ShortSeeds.Gap.check n (cutoff n.size) x E = true) :
    n.Prime := ShortSeeds.Gap.checked hb ok

open ShortSeeds.Gap in
theorem gapExists {{n : ℕ}} (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : ShortSeeds.Table.Label n (cutoff n.size) l,
      ShortSeeds.Table.check n (cutoff n.size) l x = true :=
  ShortSeeds.Gap.table hb

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem gapFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Gap.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Gap.frozen B large big ok time e3

open ShortSeeds.Fourth in
theorem fourthCriterion {{n F x : ℕ}} (hn : 2 ≤ n) (eq : x^(n-1) ≡ 1 [MOD n])
    (large : n < orderOf (x:ZMod n)^2) (cover : Common n F) (size : n ≤ F^4) :
    n.Prime := ShortSeeds.Fourth.criterion hn eq large cover size

open ShortSeeds.Fourth in
theorem fourthRatios {{n : ℕ}} {{g : ZMod n}} (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (eq : g^(n-1) = 1) (h : Generates g (n.size^2/12)) :
    n < orderOf g ^ 2 := ShortSeeds.Fourth.Scale.high hn hb eq h

open ShortSeeds.Fourth in
theorem fourthLocal {{n F : ℕ}} {{y : Relations.Diagram F}} (ok : localTest n F y = true) :
    ∀ p : ℕ, p.Prime → p ∣ n → F ∣ p-1 := ShortSeeds.Fourth.common ok

open ShortSeeds.Fourth in
theorem fourthJoin {{I : Type}} [Fintype I] [DecidableEq I] {{n F : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{i : I}} {{v : I → ℤ}}
    {{y : Relations.Diagram F}} (hb : 131072 ≤ n.size) (a : localTest n F y = true)
    (b : globalTest n (n.size^2/12) x E i v = true) : n.Prime := by_graph hb a b

open ShortSeeds.Fourth in
theorem fourthPair {{n F : ℕ}} (hb : 131072 ≤ n.size) (le : 3 ≤ F)
    (size : n ≤ F^4) (div : F ∣ n-1) :
    n.Prime ↔ ShortSeeds.Fourth.Pair n F := available hb le size div

open ShortSeeds.Fourth in
theorem fourthRows {{n F : ℕ}} (hb : 131072 ≤ n.size) (lt : F < n) (l : ℕ → ℕ) :
    Fintype.card (Relations.Task F.size (Relations.request F)) +
    Fintype.card (Relations.Task n.size (ShortSeeds.Table.wants n (n.size^2/12) l))
      ≤ n.size^3 := ShortSeeds.Fourth.rows hb lt l

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem fourthFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Fourth.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Fourth.frozen B large big ok time e3

open ShortSeeds.Column in
theorem orderColumn {{I : Type}} [Fintype I] [DecidableEq I] {{G : Type}} [CommGroup G]
    {{x : I → G}} {{A : Matrix I I ℤ}} (rows : ∀ t, Relations.eval x (A t) = 1) (i j k : I) :
    x k ^ A.adjugate j i = x j ^ A.adjugate k i := by
  simpa only [row_value,same_column] using read_column rows i j k

open ShortSeeds.Column in
theorem columnDetection {{I : Type}} [Fintype I] [DecidableEq I] {{n F : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{i j : I}}
    (hb : 131072 ≤ n.size) (ok : ShortSeeds.Column.check n F x E i j = true) :
    n.Prime := ShortSeeds.Column.sound hb ok

open ShortSeeds.Coordinates in
theorem columnUnique {{I : Type}} [Fintype I] [DecidableEq I] {{G : Type}} [CommGroup G]
    {{x : I → G}} {{A : Matrix I I ℤ}} {{c : I → ℕ}} {{j : I}}
    (rows : ∀ t, Relations.eval x (A t) = 1) (nz : A.det ≠ 0)
    (one : c j = 1) (law : Aligned A A.det.natAbs c) (k : I) :
    x j ^ c k = x k := coordinates rows nz one law k

open ShortSeeds.Coordinates in
theorem columnAdditive {{I : Type}} [Fintype I] [DecidableEq I] {{n F : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{c : I → ℕ}} {{j : I}}
    (hb : 131072 ≤ n.size) (ok : ShortSeeds.Coordinates.check n F x E c j = true) :
    n.Prime := ShortSeeds.Coordinates.sound hb ok

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem columnFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Column.Certified B)
    (rates : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Column.frozen B large big ok rates e3

open ShortSeeds.Shared in
theorem sharedRead {{n F t : ℕ}} {{l : ℕ → ℕ}} {{x : Labels n F l}}
    (h : Short n l) (rows : Rows x) (unit : n.Coprime (ShortSeeds.Shared.read x 3))
    (mem : t ∈ Relations.pool n.size (goals n F l)) (pos : 0 < t) :
    (ShortSeeds.Shared.read x 1 : ZMod n)^t = ShortSeeds.Shared.read x t := ShortSeeds.Shared.decode h rows unit mem pos

open ShortSeeds.Shared in
theorem sharedCheck {{n F : ℕ}} {{l : ℕ → ℕ}} {{x : Labels n F l}}
    (hb : 131072 ≤ n.size) (yes : check n F l x = true) : n.Prime := checked hb yes

open ShortSeeds.Shared in
theorem sharedExists {{n F : ℕ}} (hb : 131072 ≤ n.size) (fac : F ∣ n-1) (size : n ≤ F^4) :
    n.Prime ↔ ∃ l, ∃ x : Labels n F l, check n F l x = true := equivalence hb fac size

open ShortSeeds.Shared in
theorem sharedCount {{n F : ℕ}} (hb : 131072 ≤ n.size) (lt : F < n) (l : ℕ → ℕ) :
    n.size.size * Fintype.card (Relations.Task n.size (goals n F l)) ≤ n.size^3 :=
  count_bound hb lt l

open ShortSeeds.Shared in
theorem sharedCost {{n t : ℕ}} (hb : 131072 ≤ n.size) (price : (seeds n).card*n.size ≤ t) :
    CM.U n.size + 2*n.size < t := expensive hb price

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem sharedFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Shared.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Shared.frozen B large big ok time e3

open ShortSeeds.Atoms in
theorem atomOrder {{n H k : ℕ}} {{S : Finset ℕ}} {{g : ZMod n}}
    (hn : 2 ≤ n) (eq : g^(n-1) = 1) (ok : Supports g S)
    (h : Suitable S H) (room : Enough n H k S.card) :
    n < orderOf g ^ 2 := ShortSeeds.Atoms.high hn eq ok h room

open ShortSeeds.Atoms in
theorem atomQuota {{n H N k : ℕ}} (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (hh : H = EF.Criterion.Smooth.cutoff n.size) (hk : k = EF.Criterion.Smooth.slots n H)
    (sel : quota n.size k ≤ N) : Enough n H k N := sufficient hn hb hh hk sel

open ShortSeeds.Atoms in
theorem atomGraph {{I : Type}} [Fintype I] [DecidableEq I] {{S : Finset ℕ}} {{H k n F : ℕ}}
    {{x : Option I → ℕ}} {{E : I → Offset.Ratio.Row I}} {{i j : I}} {{link : Links I}}
    (yes : ShortSeeds.Atoms.check n F H k x E i j S link = true) :
    n.Prime := ShortSeeds.Atoms.checked yes

open ShortSeeds.Atoms in
theorem atomAdaptive {{n F H k : ℕ}} (P : ShortSeeds.Atoms.Plan) (yes : P.accepts n F H k) :
    n.Prime := P.sound yes

open ShortSeeds.Atoms in
theorem atomPlan {{n F H k : ℕ}} (hp : n.Prime) (hb : 131072 ≤ n.size)
    (fac : F ∣ n-1) (size : n ≤ F^4)
    (hh : H = EF.Criterion.Smooth.cutoff n.size) (hk : k = EF.Criterion.Smooth.slots n H) :
    ∃ P : ShortSeeds.Atoms.Plan, P.accepts n F H k ∧ P.atoms.card = quota n.size k ∧
      P.nodes.card ≤ 6+(F.primeFactors.card+quota n.size k+1)*((n.size+1)*5) :=
  ShortSeeds.Atoms.plan hp hb fac size hh hk

open Octant EF.Criterion.MulDigit EF.Criterion.Sweep in
theorem atomFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{hk : 6 ≤ K}} {{f : Octant.Target K}} (B : Trial e hk f M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : ShortSeeds.Atoms.Implements B)
    (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : ({statement}) :=
  ShortSeeds.Atoms.frozen B large big ok time e3

open ShortSeeds.Atoms ShortSeeds.Atoms.Thin in
theorem sparsePaths {{I : Type}} [DecidableEq I] {{S : Finset ℕ}} {{V : Finset I}} {{x : I → ℕ}}
    {{H n t : ℕ}} (e : Ends I) (h : Suitable S H) (pos : 0 < H) (link : e.Linked x n S)
    (units : ∀ i ∈ V, (x i).Coprime n) (inside : e.Inside S V)
    (room : H^(2*t+1) < n) (fit : V.card < 2^t) : S.card ≤ 2*V.card :=
  e.sparse h pos link units inside room fit

open ShortSeeds.Atoms ShortSeeds.Atoms.Thin in
theorem sparseResidues {{n H : ℕ}} {{S : Finset ℕ}} {{I : Type}} {{x : Option I → ℕ}} {{l : Links I}}
    (hb : 131072 ≤ n.size) (hh : H ≤ n.size^2/12)
    (h : Suitable S H) (link : Access n x S l) (units : ∀ j, (x j).Coprime n) :
    S.card ≤ 2*(used (residues n x l) S).card := ShortSeeds.Atoms.Thin.pairs hb hh h link units

theorem briefLive {{p : ℕ}} (hp : p.Prime) (hb : 2048 ≤ p.size) (K : ℕ) :
    ∃ z : Bits, z.length = 1 ∧ Frame.reject K p (Marked.base z) = false :=
  Brief.one_live hp hb K

theorem briefCost :
    Focus.Sample.width 0 (2^17) = 1 ∧ Focus.Sample.width 1 (2^17) = 343 ∧
      Focus.Sample.generated 0 16384 (2^17) = 158328379 ∧
      Focus.Sample.generated 1 16384 (2^17) = 158329747 := Brief.tiny_words

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem briefOne {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (ok : Brief.All T p) (cap : Brief.Cap T p (16*p.size^2/25)) :
    ((Sample.plan T hk hm (Brief.fits hk hm)).tree p).Pays p.size :=
  Brief.generator T hk hm hp big ok cap

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem briefFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ ShortSeeds.Atoms.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  Brief.using_atoms T hk hm solve limit e3

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem briefGrid {{C K M r a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{d : Ext K}} {{hk : r+3 ≤ K}} {{f : Focus.Pattern K r}}
    (T : Engine e d (Focus.set hk f) M (Sample.width C) S)
    (hc : C ≤ 3) (pos : 0 < C) (hr : r ≤ 18)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (safe : T.Safe)
    (ok : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Complete T p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee C) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee C) n c) : ({statement}) :=
  Brief.grid_frozen T hc pos hr large big safe ok e2 e3

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem briefTenth {{C K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}}
    {{d : Ext K}} {{F : Rewrite K}} (T : Engine e d F M (Sample.width C) S)
    (hc : C ≤ 32) (lo : 0 < C) (need : F.need ≤ 18)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size →
      1 ≤ 10*((Sample.plan T hk hm (Sample.fits hc lo (by omega) need)).tree p).mass)
    (price : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Fraction.Charge T p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee C) n c) : ({statement}) :=
  Brief.Fraction.frozen hc lo need hk hm safe rate price e3

open ClassBox in
theorem classRoom {{a j n : ℕ}} (ha : 11 ≤ a) (hj : j < 14) (hn : n < radix a ^ 64) :
    Fintype.card (Slots n) < Fintype.card (Box a j) := more ha hj hn

open ClassBox in
theorem classTickets {{a n : ℕ}} (ha : 11 ≤ a) (pos : 0 < n) (hn : n < radix a ^ 64) (r : ℕ) :
    ∃ P, SetUp n r a P := assemble ha pos hn r

open ClassBox in
theorem classSmall {{n a F r p x : ℕ}} {{P : Bundle}} (ok : SetUp n r a P) (hn : n < radix a ^ 64)
    (big : radix a^18 ≤ F) (data : F*r+1 = n) (shape : F*x+1 = p)
    (dv : p ∣ n) (sq : p^2 ≤ n) (pos : 0 < x) :
    (roster P).card ≤ 224 ∧ x ∈ roster P :=
  ⟨ok.quota,ok.cover hn big data shape dv sq pos⟩

open ClassBox in
theorem classSample {{P : Polynomial ℤ}} {{l b : ℕ}} (nz : P ≠ 0)
    (deg : P.natDegree ≤ 16) (le : l ≤ b) : ∃ S, Fence P l b S :=
  enclose nz deg le

open ClassBox in
theorem classHit {{P : Polynomial ℤ}} {{l b x : ℕ}} {{S : Finset ℕ}}
    (pass : Fence P l b S) (deg : P.natDegree ≤ 16)
    (lo : l ≤ x) (hi : x ≤ b) (root : P.IsRoot (x:ℤ)) : x ∈ S :=
  pass.hit deg lo hi root

open ClassBox in
theorem classPrime {{n F a : ℕ}} {{D : Sheet}} (two : 2 ≤ n) (hn : n < radix a ^ 64)
    (localDiv : ShortSeeds.Fourth.Common n F) (pass : D.Checked n F a) :
    n.Prime ∧ (∑ i, (D.sample i).card) ≤ 1932 :=
  ⟨Sheet.sound two hn localDiv pass,Sheet.samples pass⟩

open ClassBox in
theorem classSize {{n : ℕ}} (hb : 131072 ≤ n.size) :
    space (stride n) + 2*n.size ≤ 735*n.size := linear hb

open ClassBox in
theorem classEligible {{n F : ℕ}} (hp : n.Prime) (hb : 704 ≤ n.size)
    (big : radix (stride n)^18 ≤ F) (div : F ∣ n-1) :
    ∃ (v : Relations.Diagram F) (D : Sheet), Passed n F v D := ClassBox.complete hp hb big div

theorem classIff {{n : ℕ}} (hb : 704 ≤ n.size) : n.Prime ↔ ClassBox.Found n :=
  ClassBox.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem classFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ ClassBox.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  ClassBox.frozen T hk hm solve limit e3

open DigitClass in
theorem digitApprox {{F D A : ℕ}} (digit : D < F) (pos : 0 < A) :
    Near F D A (obtainPair F D A).1 (obtainPair F D A).2 := computes digit pos

open DigitClass in
theorem digitCarry {{F D E x y k B s : ℕ}} {{t : ℤ}} (rep : Digits F D E x y k)
    (room : Room F E B) (h : Near F D (2*B) s t) (pos : 0 < k) :
    lift F E s t x k = 0 ∨ lift F E s t x k = F := branch rep room h pos

open DigitClass in
theorem digitCases {{F D E x y k B s : ℕ}} {{t : ℤ}} (rep : Digits F D E x y k)
    (room : Room F E B) (h : Near F D (2*B) s t) :
    (x ≤ D ∧ (quad D E).IsRoot (x:ℤ)) ∨
    (x < B ∧ ((cube F D E s t 0).IsRoot (x:ℤ) ∨
      (cube F D E s t F).IsRoot (x:ℤ))) := cases_three rep room h

open DigitClass in
theorem digitSmall {{F : ℕ}} {{W : ListData}} (pos : 0 < F) (active : 0 < W.s) :
    (options F W).card ≤ 8 := eight pos active

open DigitClass in
theorem digitPrime {{n F : ℕ}} {{W : ListData}} (h : Check n F W)
    (two : 2 ≤ n) (localDiv : ShortSeeds.Fourth.Common n F) :
    n.Prime ∧ W.flat.card+W.left.card+W.right.card ≤ 21 := ⟨h.prime two localDiv,h.points⟩

open DigitClass in
theorem digitSized {{n F : ℕ}} (two : 2 ≤ n) (div : F ∣ n-1) (big : sizeGate n ≤ F) :
    ∃ D E B, Form n F D E ∧ Room F E B := DigitClass.layout two div big

open DigitClass in
theorem digitEligible {{n F : ℕ}} (hp : n.Prime) (hb : 65 ≤ n.size)
    (big : sizeGate n ≤ F) (div : F ∣ n-1) :
    ∃ (v : Relations.Diagram F) (W : ListData), Passed n F v W := DigitClass.complete hp hb big div

theorem digitIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ DigitClass.Found n :=
  DigitClass.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem digitFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ DigitClass.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  DigitClass.frozen T hk hm solve limit e3

open DigitClass.Lifting.Poly3 in
theorem liftJump {{f : DigitClass.Lifting.Poly3}} {{m x : ℤ}} {{p : Point}}
    (h : Good f x m p) (root : f.atX x = 0) :
    Good f x (m^2) (f.jump m p) := h.next root

open DigitClass.Lifting.Poly3 in
theorem liftExact {{f : DigitClass.Lifting.Poly3}} {{p : Point}} {{y q b t : ℕ}}
    (h : Good f (y:ℤ) (q:ℤ) p) (root : f.atX (y:ℤ) = 0)
    (big : (b:ℤ) < modulus q t) (le : y ≤ b) : f.terminal q t p = y :=
  recover h root big le

open DigitClass.Lifting.Poly3 in
theorem liftSafe {{f : DigitClass.Lifting.Poly3}} {{n F b : ℕ}} (ok : f.Fast n F b)
    (reg : f.Regular) (y : ℕ) : f.Try n F b y := ok.passes.test reg y

open DigitClass.Lifting.Poly3 in
theorem liftSmallPrime {{d : ℤ}} (h : d ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q.size = bits d ∧ ¬ (q:ℤ) ∣ d := prime_modulus h

open DigitClass.Lifting.Poly3 in
theorem liftShort {{f : DigitClass.Lifting.Poly3}} {{q : ℕ}}
    (hp : q.Prime) (clean : ¬ (q:ℤ) ∣ f.disc) : (f.hits q).card ≤ 3 := short_list hp clean

open DigitClass.Lifting.Poly3 in
theorem liftWidths {{q b t : ℕ}} (h : Level q b t) (hq : 2 ≤ q) :
    widthSum q t ≤ 8*b.size+q.size := h.amount hq

open DigitClass.Lifting.Poly3 in
theorem liftCheap {{q : ℕ}} (f : DigitClass.Lifting.Poly3) (n F b : ℕ)
    (hq : 2 ≤ q) (low : q.size ≤ bits f.disc) (none : f.hits q = ∅) :
    Fast f n F b := fast_empty f n F b hq low none

theorem liftPrime {{n F : ℕ}} (h : DigitClass.Lifting.Check n F) (two : 2 ≤ n)
    (localDiv : ShortSeeds.Fourth.Common n F) : n.Prime :=
  h.prime two localDiv

theorem liftEligible {{n F : ℕ}} (hp : n.Prime) (hb : 65 ≤ n.size)
    (big : DigitClass.sizeGate n ≤ F) (div : F ∣ n-1) :
    ∃ v : Relations.Diagram F, DigitClass.Lifting.Passed n F v :=
  DigitClass.Lifting.complete hp hb big div

theorem liftIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ DigitClass.Lifting.Found n :=
  DigitClass.Lifting.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem liftFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ DigitClass.Lifting.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  DigitClass.Lifting.frozen T hk hm solve limit e3

open Polynomial LocalNorm in
theorem normSpread {{K : Type}} [Field K] {{h : ℕ}} (f : ℤ[X]) {{z : K}} (hz : IsPrimitiveRoot z h) :
    LocalNorm.reduce K (equation h f) =
      ∏ x ∈ primitiveRoots h K, (X - C ((LocalNorm.reduce K f).eval x)) := spread f hz

open LocalNorm in
theorem normOrder {{n h p : ℕ}} {{f : Polynomial ℤ}} (hp : p.Prime) (dv : p ∣ n)
    (pass : Pass n h f) : h ∣ p-1 := local_order hp dv pass

open LocalNorm in
theorem normShort {{p h : ℕ}} (hp : p.Prime) (positive : 0 < h) (div : h ∣ p-1) :
    ∃ a b : ℤ, a.natAbs ≤ p.sqrt ∧ b.natAbs ≤ p.sqrt ∧ Pass p h (affine a b) :=
  affine_exists hp positive div

open LocalNorm in
theorem normTogether {{n : ℕ}} {{S : Finset ℕ}} {{f : ℕ → Polynomial ℤ}} (h : Family n S f) :
    ShortSeeds.Fourth.Common n (S.lcm id) := h.uniform

open LocalNorm in
theorem normEligible {{n : ℕ}} {{S : Finset ℕ}} (hp : n.Prime) (pos : ∀ h ∈ S, 0 < h)
    (div : S.lcm id ∣ n-1) (big : DigitClass.sizeGate n ≤ S.lcm id) :
    ∃ f, LocalNorm.Check n S f := LocalNorm.complete hp pos div big

theorem normIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ LocalNorm.Found n :=
  LocalNorm.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem normFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ LocalNorm.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  LocalNorm.frozen T hk hm solve limit e3

open Polynomial LocalNorm LocalNorm.Short in
theorem tinyVanish {{p k H : ℕ}} [Fact p.Prime] (r : ZMod p)
    (pos : 0 < k) (room : p < H^k) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree < k ∧ Height f (H-1) ∧
      (LocalNorm.reduce (ZMod p) f).eval r = 0 := vanishes r pos room

open Polynomial LocalNorm LocalNorm.Short in
theorem tinyFromAny {{p h H k : ℕ}} [Fact p.Prime] {{f : ℤ[X]}} (pos : 0 < h) (cop : h.Coprime p)
    {{z : ZMod p}} (root : IsPrimitiveRoot z h) (nz : f ≠ 0) (deg : f.natDegree < k)
    (cap : k ≤ h.totient) (height : Height f H) (hit : (LocalNorm.reduce (ZMod p) f).eval z = 0) :
    ∃ w : ℤ[X], Pass p h w ∧ w.natDegree ≤ 2*h ∧
      Height w ((k+h.totient)*H+h+2) := LocalNorm.Short.uniform pos cop root nz deg cap height hit

open LocalNorm.Short in
theorem tinyMass {{h : ℕ}} (hp : 0 < h) : mass (screen h) ≤ h := cost hp

open Polynomial LocalNorm.Short in
theorem tinyNecessary {{n h : ℕ}} {{f : ℤ[X]}} (ok : LocalNorm.Pass n h f)
    (nz : f ≠ 0) (deg : f.natDegree < h.totient) : n ≤ (mass f)^h.totient :=
  needed ok nz deg

open Polynomial LocalNorm.Short in
theorem tinyPossible {{p h : ℕ}} (pr : p.Prime) (pos : 0 < h) (div : h ∣ p-1) :
    ∃ w : ℤ[X], LocalNorm.Pass p h w ∧ LocalNorm.Short.Small p h w :=
  LocalNorm.Short.available pr pos div

open LocalNorm.Short in
theorem tinyBound {{n h : ℕ}} {{S : Finset ℕ}} {{f : ℕ → Polynomial ℤ}}
    (ok : LocalNorm.Short.Checked n S f) (mem : h ∈ S) :
    (f h).natDegree ≤ 2*h ∧
      ∀ i, ((f h).coeff i).natAbs.size ≤ LocalNorm.Short.block n h + h.size + 2 :=
  LocalNorm.Short.bounded ok mem

theorem tinyAll {{n : ℕ}} {{S : Finset ℕ}} (hp : n.Prime) (pos : ∀ h ∈ S, 0 < h)
    (div : S.lcm id ∣ n-1) (big : DigitClass.sizeGate n ≤ S.lcm id) :
    ∃ f, LocalNorm.Short.Checked n S f := LocalNorm.Short.complete hp pos div big

theorem tinyIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ LocalNorm.Short.Found n :=
  LocalNorm.Short.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem tinyFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ LocalNorm.Short.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  LocalNorm.Short.frozen T hk hm solve limit e3

open Polynomial LocalNorm.Halve in
theorem foldExact (k : ℕ) (f : ℤ[X]) :
    LocalNorm.Halve.run k f =
      ((LocalNorm.equation (LocalNorm.Halve.order k) f).coeff 0,
       (LocalNorm.equation (LocalNorm.Halve.order k) f).coeff 1) :=
  LocalNorm.Halve.correct k f

open LocalNorm.Halve in
theorem foldForce {{n k : ℕ}} {{f : Polynomial ℤ}} (ok : Good n k f) :
    ShortSeeds.Fourth.Common n (LocalNorm.Halve.order k) := LocalNorm.Halve.force ok

open LocalNorm.Halve in
theorem foldAt {{k i : ℕ}} (f : Polynomial ℤ) (le : i ≤ k) :
    Fits (k-i) (2^i*(LocalNorm.Short.mass f+1).size)
      (stage k (init k f) i) := (entry k f).stage_bound le

open LocalNorm.Halve in
theorem foldCost (k b : ℕ) :
    (∑ i ∈ Finset.range (k+1), payload k b i) ≤ (k+1)*(2*2^k*(b+1)) :=
  total_bits k b

open LocalNorm.Halve in
theorem foldSwap (n h : ℕ) (f : Polynomial ℤ) :
    LocalNorm.Halve.Test n h f ↔ LocalNorm.Pass n h f := test_iff n h f

theorem foldIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ LocalNorm.Halve.Found n :=
  LocalNorm.Halve.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem foldFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ LocalNorm.Halve.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  LocalNorm.Halve.frozen T hk hm solve limit e3

open Polynomial PowerClass in
theorem orbitLocal {{n h p : ℕ}} {{P : (ZMod n)[X]}} (ok : Pass n h P)
    (prime : p.Prime) (dv : p ∣ n) : ∃ i < period n h, p ≡ n^i [MOD h] :=
  ok.constrain prime dv

open Polynomial PowerClass in
theorem orbitPrime {{n h : ℕ}} (prime : n.Prime) (pos : 1 < h) (cop : n.Coprime h) :
    ∃ P, Pass n h P := PowerClass.available prime pos cop

open Polynomial PowerClass in
theorem orbitRotate (n h : ℕ) (P : (ZMod n)[X]) :
    Pass n h P ↔ 1 < h ∧ n.Coprime h ∧ P.Monic ∧ P.natDegree = period n h ∧
    P ∣ cyclotomic h (ZMod n) ∧ P ∣ PowerClass.rotate n h P :=
  PowerClass.permuted n h P

open PowerClass in
theorem orbitMerge {{n h k m : ℕ}} {{L : Fin m → TestPair n}}
    (left : Restricts n h) (right : Restricts n k) (fit : PowerClass.Fits h k L) :
    Restricts n (Nat.lcm h k) := PowerClass.combine left right fit

open PowerClass in
theorem orbitSound {{n : ℕ}} {{R : PowerClass.Plan n}} (h : PowerClass.Checked n R) :
    n.Prime := exact_plan h

open PowerClass in
theorem orbitPlus {{n : ℕ}} (hp : n.Prime) :
    ∃ P : Polynomial (ZMod n), PowerClass.Checked n (.leaf (n+1) (some P)) ∧
      P.natDegree = 2 := PowerClass.plus hp

open PowerClass in
theorem orbitSmall {{n : ℕ}} (hp : n.Prime) (hb : 65 ≤ n.size) :
    ∃ R : PowerClass.Plan n, PowerClass.Checked n R ∧
      PowerClass.limit (PowerClass.threshold n ^ 2) R ∧ PowerClass.count R ≤ PowerClass.threshold n ^ 2 :=
  PowerClass.supply hp hb

theorem orbitBound {{n : ℕ}} (hb : 65 ≤ n.size) :
    PowerClass.threshold n ≤ max (2^32) (32*n.size) := PowerClass.linear hb

theorem orbitIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ PowerClass.Found n :=
  PowerClass.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem orbitFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ PowerClass.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  PowerClass.frozen T hk hm solve limit e3

open Centred in
theorem centreDigits {{n L p B : ℕ}} {{N D E x : ℤ}} (fm : Form n N L D E B)
    (pr : p.Prime) (dv : p ∣ n) (sq : p^2 ≤ n) (sign : |1+(L:ℤ)*x| = p) :
    ∃ y k, Centred.Split L D E x y k :=
  Centred.extract fm pr dv sq sign

open Centred in
theorem centreTight {{F D E N k x y : ℤ}} {{B n : ℕ}} (s : Centred.Split F D E x y k)
    (fm : Form n N F D E B) (nz : k ≠ 0) : |x| < B ∧ |k| < B := s.tight fm nz

open Centred in
theorem centreCases {{F D E x y k N s t : ℤ}} {{B n : ℕ}} (rep : Centred.Split F D E x y k)
    (fm : Form n N F D E B) (a : Centred.Near F D B s t) (nz : k ≠ 0) :
    Centred.diff F E s t x k = 0 ∨ Centred.diff F E s t x k = F := Centred.two rep fm a nz

open Centred in
theorem centreLift {{y u x : ℤ}} (f : DigitClass.Lifting.Poly3) (F : ℕ)
    (e : u*y+(u-1)=F*x) :
    (Centred.transform f F u).atX y = (F:ℤ)^3*f.atX x := Centred.transformed f F e

open Centred in
theorem centrePrime {{N D E : ℤ}} {{B n L : ℕ}} (two : 2 ≤ n) (fm : Form n N L D E B)
    (sg : Signs n L) (good : Work n L D E B) : n.Prime := Centred.prime two fm sg good

open Centred in
theorem centreMultiply {{n : ℕ}} {{T : PowerClass.Plan n}} (hp : n.Prime) (hb : 65 ≤ n.size)
    (valid : T.Valid) (sg : Compatible n T.base) (big : Centred.threshold n ≤ T.base) :
    ∃ N D E B, Centred.Valid n T N D E B := Centred.on_plan hp hb valid sg big

theorem centreIff {{n : ℕ}} (hb : 65 ≤ n.size) : n.Prime ↔ Centred.Found n :=
  Centred.exactness hb

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem centreFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ Centred.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  Centred.frozen T hk hm solve limit e3

open PowerClass PowerClass.Scalar in
theorem valueRestrict {{n h t c : ℕ}} (ok : PowerClass.Scalar.Accept n h t c) :
    Restricts n h := PowerClass.Scalar.constrain ok

open PowerClass.Scalar in
theorem valueSep {{K : Type}} [Field K] {{n h : ℕ}} {{z : K}}
    (pos : 1 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h) :
    (PowerClass.Scalar.bad K n h).card ≤ h^3 := PowerClass.Scalar.bound pos cop hz

open PowerClass.Scalar in
theorem valueAll {{K : Type}} [Field K] [IsAlgClosed K] {{p : ℕ}} [Fact p.Prime] [CharP K p] :
    (allBad K p).card ≤ (PowerClass.threshold p)^8 := size_bound

open PowerClass.Scalar in
theorem valueReady {{K : Type}} [Field K] [IsAlgClosed K] {{p t : ℕ}} [Fact p.Prime] [CharP K p]
    (good : (t:K) ∉ allBad K p) : Ready p t := PowerClass.Scalar.ready good

open PowerClass.Scalar in
theorem valueExists {{p t : ℕ}} (hp : p.Prime) (big : 65 ≤ p.size) (ok : Ready p t) :
    PowerClass.Scalar.Found p t := found hp big ok

theorem valueSafe {{n t : ℕ}} (ok : PowerClass.Scalar.Found n t) : n.Prime :=
  PowerClass.Scalar.sound ok

open PowerClass.Scalar in
theorem valueLoss {{p M K : ℕ}} {{D : Finset Bits}} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Focus.Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Ready p (Marked.base z))) :
    D.card ≤ PowerClass.threshold p^8+1 := loss hp hb hi len no

theorem valuePaid {{p : ℕ}} (hb : 131072 ≤ p.size) :
    2*p.size*(PowerClass.threshold p ^ 8 + 1) < 2 ^ Focus.Sample.width 1 p.size :=
  PowerClass.Scalar.allowance hb

open PowerClass.Scalar Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem valueFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → PowerClass.Scalar.Found n (Marked.base z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size →
      ∀ z, Active K M p z → Ready p (Marked.base z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : ({statement}) :=
  PowerClass.Scalar.frozen T hk hm reliable service e2 e3

open Polynomial PowerClass.Scalar in
theorem quotientExists {{n h : ℕ}} (pos : 0 < h) (cop : n.Coprime h) (t : ℕ) :
    ∃ Q : ℤ[X], Resolvent n h t Q := exists_resolvent pos cop t

open Polynomial PowerClass.Scalar in
theorem quotientUnique {{n h t : ℕ}} {{P Q : ℤ[X]}} (pos : 0 < h) (cop : n.Coprime h)
    (hp : Resolvent n h t P) (hq : Resolvent n h t Q) : P = Q := same_poly pos cop hp hq

open Polynomial PowerClass.Scalar in
theorem quotientDegree {{n h t : ℕ}} {{Q : ℤ[X]}} (pos : 0 < h) (cop : n.Coprime h)
    (ok : Resolvent n h t Q) : Q.natDegree = h.totient / PowerClass.period n h :=
  exact_degree pos cop ok

open PowerClass.Scalar in
theorem quotientCyclic {{h : ℕ}} (n t j : ℕ) (pos : 0 < h) :
    sweep n h t (folded n h t j) (PowerClass.period n h) = folded n h t (j+1) :=
  next_row n t j pos

open Polynomial PowerClass.Scalar in
theorem quotientCost {{n h t : ℕ}} {{Q : ℤ[X]}} (ok : Resolvent n h t Q) :
    Q.natDegree*PowerClass.period n h = h.totient ∧
    Q.natDegree*PowerClass.period n h*h ≤ h^2 := PowerClass.Scalar.counts ok

open Polynomial PowerClass.Scalar in
theorem quotientWeights {{n h t : ℕ}} {{Q : ℤ[X]}} (pos : 0 < h) (cop : n.Coprime h)
    (ok : Resolvent n h t Q) (j : ℕ) :
    Q.reverse.coeff (j+1)*((PowerClass.period n h:ℤ)*((j:ℤ)+1)) =
      -∑ i ∈ Finset.range (j+1), Q.reverse.coeff (j-i)*moment n h t (i+1) :=
  weighted pos cop ok j

open Polynomial PowerClass.Scalar in
theorem quotientTable {{n h t : ℕ}} {{Q : ℤ[X]}} {{a : ℕ → ZMod n}}
    (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q)
    (table : Table n h t Q.natDegree a) :
    PowerClass.Scalar.recover Q.natDegree a = Q.map (Int.castRingHom (ZMod n)) :=
  recovered pos cop ok table

theorem quotientSafe {{n h t c : ℕ}} (hit : PowerClass.Scalar.Test n h t c) :
    PowerClass.Scalar.Accept n h t c := hit.passes

theorem quotientPrime {{n h t c : ℕ}} (hp : n.Prime) (low : h < n)
    (hit : PowerClass.Scalar.Accept n h t c) : PowerClass.Scalar.Test n h t c :=
  PowerClass.Scalar.from_prime hp low hit

open PowerClass.Scalar PowerClass.Scalar.Triangular in
theorem quotientReady {{n t : ℕ}} (hp : n.Prime) (hb : 131072 ≤ n.size)
    (ok : Ready n t) : Triangular.Found n t := Triangular.available hp hb ok

open PowerClass.Scalar PowerClass.Scalar.Triangular in
theorem quotientLoss {{p K M : ℕ}} {{D : Finset Bits}} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Focus.Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Ready p (Triangular.seed K p z))) :
    D.card ≤ PowerClass.threshold p^8+1 := scaled_loss hp hb hi len no

open PowerClass.Scalar Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem quotientFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ Triangular.Found n (Triangular.seed K n z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : ({statement}) :=
  Triangular.solve T hk hm answer e2 e3

open Polynomial PowerClass.Scalar.Transfer in
theorem transferFilter (Q : ℤ[X]) (c : ℕ) :
    (divided Q c).eval (c:ℤ) = Q.derivative.eval (c:ℤ) := at_self Q c

open Polynomial PowerClass.Scalar PowerClass.Scalar.Transfer in
theorem transferTrace {{p h t c : ℕ}} {{K : Type}} [Field K] [CharP K p] {{Q : ℤ[X]}}
    {{z : K}} (tag : Target p h t c z) (q : Resolvent p h t Q)
    (pass : Simple p c Q) (hi : 0 < h) (cop : p.Coprime h)
    (G : ℤ[X]) (w : K) (constant : ∀ x ∈ walk p h z, (LocalNorm.reduce K G).eval x = w) :
    (sumAt h (Transfer.weight p h t c Q * G) : K) = (Transfer.divisor p h c Q:K)*w :=
  weighted_trace tag q pass hi cop G w constant

open Polynomial PowerClass.Scalar PowerClass.Scalar.Transfer in
theorem transferSingle {{p h t c v a s : ℕ}} {{Q : ℤ[X]}} {{K : Type}} [Field K] [IsAlgClosed K]
    [Fact p.Prime] [CharP K p] (source : Accept p h t c) (q : Resolvent p h t Q)
    (small : h < p) (hi : 1 < v) (dv : v ∣ h) (ca : a.Coprime v)
    (escape : (s:K) ∉ PowerClass.Scalar.bad K p v) :
    PowerClass.Scalar.Test p v s (reuse p h t c Q v a s) :=
  transport source q small hi dv ca escape

open Polynomial PowerClass.Scalar PowerClass.Scalar.Transfer in
theorem transferEvery {{p h t c v s r : ℕ}} {{Q : ℤ[X]}} (hp : p.Prime)
    (source : Accept p h t c) (q : Resolvent p h t Q) (small : h < p)
    (dv : v ∣ h) (target : Accept p v s r) :
    ∃ a < v, a.Coprime v ∧ reuse p h t c Q v a s = r :=
  obtain_all hp source q small dv target

open Polynomial PowerClass.Scalar PowerClass.Scalar.Transfer in
theorem transferBack {{p h t c : ℕ}} {{Q : ℤ[X]}} (hp : p.Prime)
    (source : Accept p h t c) (q : Resolvent p h t Q) (small : h < p) :
    reuse p h t c Q h 1 t = c := equals_source hp source q small

open Polynomial PowerClass.Scalar.Transfer in
theorem transferCache {{h : ℕ}} (pos : 0 < h) (L G : ℤ[X]) :
    dot h (cache h L) G = sumAt h (L*G) := dot_eq pos L G

open PowerClass.Scalar PowerClass.Scalar.Transfer in
theorem transferLoss {{p K M : ℕ}} {{D : Finset Bits}} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Focus.Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Reusable p (Triangular.seed K p z))) :
    D.card ≤ PowerClass.threshold p^8+1 := all_requests hp hb hi len no

open PowerClass.Scalar Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem transferFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → Triangular.Found n (Triangular.seed K n z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size → ∀ z, Active K M p z →
      Transfer.Reusable p (Triangular.seed K p z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : ({statement}) :=
  Transfer.frozen T hk hm reliable service e2 e3

open PowerClass.Sign in
theorem signSound {{n p : ℕ}} {{D : ℤ}} {{w : PowerClass.Sign.Pair}}
    (hp : p.Prime) (dv : p ∣ n) (ok : Verified n D w) :
    IsSquare (D:ZMod p) := PowerClass.Sign.square hp dv ok

open PowerClass.Sign in
theorem signReceipt {{n : ℕ}} {{D : ℤ}} (pr : n.Prime) (good : jacobiSym D n = 1) :
    ∃ w, Verified n D w := receipt pr good

open PowerClass.Sign in
theorem signHalf {{n h u : ℕ}} {{D : ℤ}} {{w : PowerClass.Sign.Pair}} (d : Half n h u D)
    (hn : Odd n) (ok : Verified n D w) : PowerClass.Restricts n h := d.cut hn ok

open PowerClass.Sign in
theorem signAlign {{n p h k i j : ℕ}} {{D E : ℤ}} {{w : PowerClass.Sign.Pair}}
    (hn : Odd n) (hp : p.Prime) (dvd : p ∣ n) (left : Supports h D)
    (right : Supports k E) (neg : jacobiSym D n = -1) (neg' : jacobiSym E n = -1)
    (l : p ≡ n^i [MOD h]) (r : p ≡ n^j [MOD k]) (proof : Verified n (D*E) w) :
    i ≡ j [MOD 2] := same_parity hn hp dvd left right neg neg' l r proof

open PowerClass PowerClass.Sign in
theorem signPrime {{h n : ℕ}} (pr : h.Prime) (ho : Odd h) (hp : n.Prime) (odd : Odd n)
    (cop : n.Coprime h) (size : h.totient = 2*period n h) (t : ℕ) :
    ∃ u < 2*h, ∃ w, Sign.Graph.Valid n t (.half h u (Sign.signed h) w) :=
  Sign.Graph.half_exists pr ho hp odd cop size t

open PowerClass PowerClass.Sign in
theorem signBridge {{h k n : ℕ}} (qh : h.Prime) (rk : k.Prime) (o : Odd h) (r : Odd k)
    (hp : n.Prime) (odd : Odd n) (l : n.Coprime h) (s : n.Coprime k)
    (f : period n h = h.totient) (g : period n k = k.totient)
    (overlap : Nat.gcd (period n h) (period n k) ∣ 2) (t : ℕ) :
    ∃ w, Sign.Graph.Valid n t (.join (.full h) (.full k) (some ⟨Sign.signed h,Sign.signed k,w⟩)) :=
  Sign.Graph.two_full qh rk o r hp odd l s f g overlap t

theorem signOk {{n t : ℕ}} (ok : PowerClass.Sign.Found n t) : n.Prime :=
  PowerClass.Sign.sound ok

open PowerClass.Scalar in
theorem signSupply {{n t : ℕ}} (hp : n.Prime) (hb : 131072 ≤ n.size)
    (ok : Ready n t) : PowerClass.Sign.Found n t := PowerClass.Sign.supply hp hb ok

open PowerClass.Scalar Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem signFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ PowerClass.Sign.Found n (Triangular.seed K n z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : ({statement}) :=
  PowerClass.Sign.solve T hk hm answer e2 e3

open PowerClass.Sign in
theorem basisNorm {{n m : ℕ}} {{S : Stock m}} {{R : Recipe m}} {{D : ℤ}}
    (valid : Paid n S) (ok : Claims n S R D) : LocalSquare n D := ok.gives valid

open PowerClass.Sign in
theorem basisAnchor {{n : ℕ}} {{a b c : ℤ}} (l : LocalSquare n (a*b)) (r : LocalSquare n (a*c))
    (unit : n.Coprime a.natAbs) : LocalSquare n (b*c) := PowerClass.Sign.shared l r unit

open PowerClass.Sign in
theorem basisIndependent {{n h r : ℕ}} {{A : Rows r}} (v : A.Valid n h) (odd : Odd n) :
    Function.Injective (Rows.code v) := v.separate odd

open PowerClass.Sign in
theorem basisComplete {{n h r : ℕ}} {{A : Rows r}} (v : A.Valid n h) (odd : Odd n) :
    Function.Surjective (Rows.code v) := v.full odd

open PowerClass.Sign in
theorem basisForce {{n h r m : ℕ}} {{A : Rows r}} {{S : Stock m}} (v : A.Valid n h)
    (odd : Odd n) (paid : Paid n S) (plans : Fin r → Recipe m)
    (ok : ∀ i, Claims n S (plans i) (A.d i)) : PowerClass.Restricts n h :=
  v.stock odd paid plans ok

open PowerClass.Sign in
theorem basisPrime {{n h r : ℕ}} {{A : Rows r}} (hp : n.Prime) (odd : Odd n)
    (v : A.Valid n h) (done' : End n h) (t : ℕ) : Bank.Found n t :=
  Bank.one_table hp odd v done' t

theorem basisSafe {{n t : ℕ}} (hit : PowerClass.Sign.Bank.Found n t) : n.Prime :=
  PowerClass.Sign.Bank.sound hit

open PowerClass.Scalar in
theorem basisSupply {{n t : ℕ}} (hp : n.Prime) (hb : 131072 ≤ n.size)
    (ok : Ready n t) : PowerClass.Sign.Bank.Found n t := PowerClass.Sign.Bank.supply hp hb ok

open PowerClass.Scalar Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem basisFrozen {{K M a c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ PowerClass.Sign.Bank.Found n (Triangular.seed K n z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : ({statement}) :=
  PowerClass.Sign.Bank.solve T hk hm answer e2 e3

open PowerClass PowerClass.Lower in
theorem powerSmall {{n h e a : ℕ}} (v : Covers n h e) (pos : 0 < e) (big : 32 ≤ a)
    (fit : a*e < h.size) : 2^a < 6*a*(period n h + h.size) :=
  PowerClass.Lower.count v pos big fit

open PowerClass.Lower in
theorem powerSubgroup {{n h e : ℕ}} (hi : 1 < h) (cop : n.Coprime h)
    (div : PowerClass.Lower.index n h ∣ e) : Covers n h e := basic hi cop div

open PowerClass.Lower PowerClass.Sign in
theorem powerGraph {{n m t e : ℕ}} {{S : Stock m}} {{G : Network m}} (v : G.Valid n t S)
    (lim : Limited n e G) (odd : Odd n) (even : 2 ∣ e) : Covers n G.base e :=
  network v lim odd even

open PowerClass PowerClass.Lower PowerClass.Sign in
theorem powerBoth {{n m t e : ℕ}} {{S : Stock m}} {{G : Network m}} (v : G.Valid n t S)
    (lim : Limited n e G) (odd : Odd n) (pos : 0 < e) (even : 2 ∣ e) (job : End n G.base)
    (hb : 131072 ≤ n.size) (small : 20*n.size.size*e ≤ n.size) :
    n < G.base^2 ∧ Clean n G.base ∧ CM.U n.size+2*n.size < period n G.base ∧
      CM.V n.size+2*n.size < period n G.base :=
  barrier odd v lim pos even job hb small

set_option exponentiation.threshold 32748 in
open PowerClass PowerClass.Lower PowerClass.Sign in
theorem powerExact {{n m t : ℕ}} {{S : Stock m}} {{G : Network m}} (v : G.Valid n t S)
    (lim : Limited n 2 G) (odd : Odd n) (job : End n G.base) (hb : 131072 ≤ n.size) :
    2^32748 < period n G.base := PowerClass.Lower.boundary odd v lim job hb

open PowerClass PowerClass.Lower PowerClass.Sign in
theorem powerMax {{n m t e : ℕ}} {{S : Stock m}} {{G : Network m}} (v : G.Valid n t S)
    (lim : Limited n e G) (odd : Odd n) (pos : 0 < e) (even : 2 ∣ e) (job : End n G.base)
    (hb : n.size = 131072) (cap : e ≤ 364) :
    CM.V n.size+2*n.size < period n G.base := PowerClass.Lower.gate odd v lim pos even job hb cap

open PowerClass.Lower in
theorem powerRetry {{n : ℕ}} (odd : Odd n) (hb : 131072 ≤ n.size) (T : Replay.Tree)
    (paid : T.Pays n.size) : ∃ z ∈ T.good, ¬ Visit n (T.cost z) := escape odd hb T paid

open PowerClass.Lower Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem powerClock {{K M c n : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hb : 131072 ≤ n.size) (small : c ≤ n.size) (z : Bits)
    (hit : PowerClass.Scalar.Active K M n z) (visit : Visit n (T.steps n z)) :
    ¬ T.Due (Sample.fee 1) n c := PowerClass.Lower.no_due T hb small z hit visit

open PowerClass.Shift Polynomial in
theorem shiftBan {{n h p a : ℕ}} {{A : Finset ℕ}} {{f : (ZMod n)[X]}} (v : Valid n h A f)
    (hp : p.Prime) (dv : p ∣ n) (ha : a ∈ A) (i j : ℕ) : ¬ p^i ≡ a*n^j [MOD h] :=
  v.ban hp dv ha i j

open PowerClass.Shift Polynomial in
theorem shiftSound {{n h : ℕ}} {{A : Finset ℕ}} {{f : (ZMod n)[X]}} (v : Valid n h A f)
    (b : Blocks n h A) : PowerClass.Restricts n h := v.sound b

open PowerClass.Shift in
theorem shiftPrime {{n h : ℕ}} {{A : Finset ℕ}} (hp : n.Prime) (hi : 1 < h)
    (cp : n.Coprime h) (away : Outside n h A) : ∃ f, Valid n h A f :=
  PowerClass.Shift.supply hp hi cp away

open PowerClass.Shift in
theorem shiftOrder {{n h : ℕ}} (hp : n.Prime) (ph : h.Prime) (cp : n.Coprime h) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧
      A.card ≤ (PowerClass.Lower.index n h).primeFactors.card ∧
      ∀ a ∈ A, a < h ∧ a.Coprime h := prime_mod hp ph cp

open PowerClass.Shift in
theorem shiftOnce {{n h q r : ℕ}} (hp : n.Prime) (ph : h.Prime) (cp : n.Coprime h)
    (pq : q.Prime) (idx : PowerClass.Lower.index n h=q^r) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧ A.card ≤ 1 :=
  only_one hp ph cp pq idx

theorem shiftComplete {{n t : ℕ}} (hb : 65 ≤ n.size) : PowerClass.Shift.Found n t ↔ n.Prime :=
  PowerClass.Shift.exactness hb

open PowerClass.Shift Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem shiftMass {{K M p : ℕ}} {{S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (ans : Answer T) (hp : p.Prime) (big : M ≤ p.size) :
    (1:ℚ)/2 ≤ ((Sample.plan T hk hm (Brief.fits hk hm)).tree p).mass :=
  fixed_rate T hk hm ans hp big

open PowerClass.Shift Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem shiftFrozen {{K M c : ℕ}} {{S : Type}} [Fintype S] {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (ans : Answer T)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : ({statement}) :=
  PowerClass.Shift.solve T hk hm ans e2 e3

open PowerClass.Shift.Short in
theorem coeffHalf {{n h r : ℕ}} [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    (pos : 0 < r) (idx : PowerClass.Lower.index n h = 2^r) :
    Slim cp ((n.size+1)/2) 1 := PowerClass.Shift.Short.half hp cp pos idx

open PowerClass.Shift.Short in
theorem coeffBound {{n h : ℕ}} [Fact h.Prime] (hp : n.Prime)
    (cp : n.Coprime h) (big : 3 ≤ n.size) :
    Slim cp ((2*n.size+2)/3) (PowerClass.Lower.index n h).primeFactors.card :=
  general hp cp big

open PowerClass.Shift.Short in
theorem coeffCount {{n h : ℕ}} [Fact h.Prime] (cp : n.Coprime h) :
    Nat.card (Classes cp) = PowerClass.Lower.index n h :=
  PowerClass.Shift.Short.size cp

open PowerClass.Shift.Short in
theorem coeffGap (G : Type) [CommGroup G] [Finite G] [IsCyclic G] :
    ∃ D T : Finset G, Hits D ∧ Apart D T ∧ D.card ≤ (Nat.card G).primeFactors.card ∧
      3*T.card ≤ 2*Nat.card G := third G

open PowerClass.Shift.Short PowerClass.Shift in
theorem coeffDecode {{n h b L : ℕ}} [Fact h.Prime] (cp : n.Coprime h) (v : Slim cp b L) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧ A.card ≤ L := Slim.open_packet cp v

open PowerClass.Shift.Short in
theorem coeffTrust {{n h b L : ℕ}} [Fact h.Prime] (cp : n.Coprime h) (v : Slim cp b L) :
    PowerClass.Restricts n h := by
  obtain ⟨_,_,blocks,yes,_⟩ := Slim.open_packet cp v
  exact yes.sound blocks

open PowerClass.Shift.Packed in
theorem packedWrap {{h B : ℕ}} [NeZero h] (pos : 0 < B) (x y : ZMod h → ℕ) :
    pack B x * pack B y ≡ pack B (cyc x y) [MOD B^h-1] :=
  multiply pos x y

open PowerClass.Shift.Packed in
theorem packedRecover {{h L B : ℕ}} [NeZero h] (x y : ZMod h → ℕ)
    (a : ∀ i, x i ≤ L) (b : ∀ i, y i ≤ L) (big : h*L^2+1 < B) (j : ZMod h) :
    slot B (pack B x * pack B y % (B^h-1)) j.val = cyc x y j := recover x y a b big j

open PowerClass.Shift.Packed Polynomial in
theorem packedRing {{n h : ℕ}} [NeZero h] [Nontrivial (ZMod n)] (x y : ZMod h → ZMod n) :
    X^h-1 ∣ pol x*pol y ↔ ∀ i, cyc x y i=0 := PowerClass.Shift.Packed.check x y

open PowerClass.Shift.Packed in
theorem packedSafe {{n h U B : ℕ}} [NeZero h] [Nontrivial (ZMod n)]
    {{A : Finset ℕ}} {{x : ZMod h → ℕ}}
    (v : Checked n h U B A x) (b : PowerClass.Shift.Blocks n h A) : PowerClass.Restricts n h :=
  v.sound b

open PowerClass.Shift.Packed in
theorem packedSupply {{n h : ℕ}} [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    (large : 3 ≤ n.size) :
    let b := (2*n.size+2)/3
    ∃ A x, PowerClass.Shift.Blocks n h A ∧ Checked n h (h*2^b) (2^width h b) A x ∧
      A.card ≤ (PowerClass.Lower.index n h).primeFactors.card := broad hp cp large

open PowerClass.Shift.Packed in
theorem packedLimit {{K j b h : ℕ}} (cost : EF.Criterion.MulDigit.steps K j ≤ b^2+b)
    (hb : 1 ≤ b) (hk : 0 < K) (fit : 2*(b*h) ≤ K*j) : 32*h^2 < K :=
  PowerClass.Shift.Packed.necessary cost hb hk fit

open PowerClass.Shift.Packed in
theorem packedFirst {{h w : ℕ}} (hi : 13 ≤ h) (hw : 131072 < w) :
    CM.V 131072+131072 <
      Focus.Sample.common 0 16384 131072 + EF.Criterion.MulDigit.steps 16384 (columns 16384 h w) :=
  too_wide hi hw

open PowerClass.Shift.Packed EF.Criterion.MulDigit EF.Criterion.Sweep Machines in
theorem packedTrace {{h K : ℕ}} (e : Lane K ≃ Column (EF.Criterion.MulDigit.width K)) [NeZero h]
    (x y : ZMod h → ℕ) (w : ℕ) (hk : 0 < K) (hw : 0 < w)
    (sx : ∀ i, x i < 2^w) (sy : ∀ i, y i < 2^w)
    (z : ℕ) (hz : z < (2^K)^(columns K h w)) (u a b : Bits) :
    let j := columns K h w
    let X := pack (2^w) x
    let Y := pack (2^w) y
    Trace (EF.Criterion.MulDigit.machine e) (decide (X*Y=z)) (EF.Criterion.MulDigit.start K)
      u (stack (rows e j X Y z 0 1) a) b ((16*K+8)*j^2+4*j+1) 0 :=
  PowerClass.Shift.Packed.exact e x y w hk hw sx sy z hz u a b

open PowerClass.Shift.Cyclic EF.Criterion.Sweep in
theorem cyclicCode (K : ℕ) : Nonempty (Cell K ≃ Column (span K)) :=
  PowerClass.Shift.Cyclic.codec K

open PowerClass.Shift.Cyclic in
theorem cyclicRotation {{B N y : ℕ}} (hp : 0 < B) (len : 0 < N) (small : y < B^N) :
    (y/B^(N-1)%B+B*y)%B^N ≡ B*y [MOD B^N-1] :=
  PowerClass.Shift.Cyclic.roll hp len small

open PowerClass.Shift.Cyclic EF.Criterion.Sweep Machines in
theorem cyclicMachine {{K N x y z : ℕ}} (e : Cell K ≃ Column (span K)) (hk : 0<K)
    (len : 2≤N) (xs : x < (2^K)^N) (ys : y < (2^K)^N) (zs : z < (2^K)^N-1)
    (u a b : Bits) :
    let D := (2^K)^N
    Trace (code e) (decide (x*y%(D-1)=z)) (.enter false (boot K)) u
      (stack (strip e N x y (D-1-z) 1) a) b (fee K N) 0 :=
  PowerClass.Shift.Cyclic.check e hk len xs ys zs u a b

open PowerClass.Shift.Cyclic PowerClass.Shift.Packed EF.Criterion.Sweep Machines in
theorem cyclicPacked {{K N h w L z : ℕ}} [NeZero h]
    (e : Cell K ≃ Column (span K)) (hk : 0<K) (len : 2≤N) (align : w*h=K*N)
    (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ L) (sy : ∀ i, y i ≤ L)
    (big : h*L^2+1<2^w) (cap : z<(2^K)^N-1) (u a b : Bits) :
    Trace (code e) (decide (pack (2^w) (cyc x y)=z)) (.enter false (boot K)) u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) ((2^K)^N-1-z) 1) a) b (fee K N) 0 :=
  PowerClass.Shift.Cyclic.wrapped e hk len align x y sx sy big cap u a b

open PowerClass.Shift.Cyclic in
theorem cyclicCost (K N : ℕ) : fee K N = (N+2)*((12*K+8)*N+4)+1 :=
  PowerClass.Shift.Cyclic.price K N

open PowerClass.Shift.Cyclic PowerClass.Shift.Packed in
theorem cyclicGain :
    4*fee 16384 117 < EF.Criterion.MulDigit.steps 16384 (columns 16384 13 131087) ∧
    Focus.Sample.common 0 16384 131072 + fee 16384 234 < CM.V 131072 ∧
    CM.V 131072 < Focus.Sample.common 0 16384 131072 + fee 16384 243 :=
  PowerClass.Shift.Cyclic.savings

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem scoutPrimeCash {{K M p : ℕ}} {{Q S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size) :
    ((D.plan T (Sample.regular 0) hk hm (Brief.fits hk hm)).tree p).Pays p.size ↔
      ((Sample.plan T hk hm (Brief.fits hk hm)).tree p).Pays p.size :=
  D.transfer T hk hm hp big

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem scoutSpent {{Q S : Type}} {{n : ℕ}} {{e : Lane 16384 ≃ Column (width 16384)}} {{d : Ext 16384}}
    (D : Scout e d 131072 Q)
    (T : Engine e d (Brief.keep 16384) 131072 (Sample.width 0) S)
    (b : n.size=131072) (odd : Odd n) (hit : D.kill n=true) (z : Bits) (len : z.length=1) :
    let R := (D.plan T (Sample.regular 0) le_rfl (by decide) (Brief.fits le_rfl (by decide))).tree n
    R.accept z=false ∧ R.time z=10868578 := Scout.short_time D T b odd hit z len

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem scoutMask {{K M m n : ℕ}} [NeZero m] (e : Lane K ≃ Column (width K)) (d : Ext K)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : Scout.FilterSize M m) :
    (Scout.sieve e d m hk hm safe).kill n=false ↔ n.Coprime m :=
  Scout.sieve_iff e d m hk hm safe

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem scoutFactor {{K M m n h : ℕ}} [NeZero m] (e : Lane K ≃ Column (width K)) (d : Ext K)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : Scout.FilterSize M m) (factor : 1<h)
    (small : h ∣ m) (hit : h ∣ n) : (Scout.sieve e d m hk hm safe).kill n=true :=
  Scout.rejects e d m hk hm safe factor small hit

open Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem scoutOneFrozen {{K M c : ℕ}} {{Q S : Type}} [Fintype Q] [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (ans : PowerClass.Shift.Answer T)
    (prime : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (fallback : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → D.kill n=false → T.Due (Sample.fee 0) n c) :
    ({statement}) := D.shift T hk hm ans prime fallback

open PowerClass.Shift.Cyclic.Output in
theorem accNormalize {{D s : ℕ}} (big : 2 ≤ D) (small : s < 2*(D-1)) :
    (s%D+correction D s)%D = s%(D-1) := normalize big small

open PowerClass.Shift.Cyclic.Output in
theorem accBoard (K : ℕ) (S : Type) [Fintype S] :
    Nonempty (Fintype (Board K S)) := PowerClass.Shift.Cyclic.Output.finite K S

open PowerClass.Shift.Cyclic PowerClass.Shift.Cyclic.Output EF.Criterion.Sweep Replay in
theorem accFma {{K N x y t : ℕ}} {{S : Type}} {{u a b : Bits}} {{tree : Tree}}
    (e : Cell K ≃ Column (span K)) {{L : S → Cmd S}} {{s : S}}
    (hk : 0<K) (len : 2≤N) (xs : x < (2^K)^N) (ys : y < (2^K)^N-1) (ts : t < (2^K)^N)
    (next : Runs L s u (stack (strip e N x y ((t+x*y)%((2^K)^N-1)) 1) a) b tree) :
    Runs (PowerClass.Shift.Cyclic.Output.program e L s) (beginAt K) u (stack (strip e N x y t 1) a) b
      (timed (charge K N) tree) :=
  add_product e hk len xs ys ts next

open PowerClass.Shift.Cyclic PowerClass.Shift.Cyclic.Output PowerClass.Shift.Packed EF.Criterion.Sweep Replay in
theorem accOutput {{K N h w L : ℕ}} [NeZero h] {{S : Type}} {{u a b : Bits}} {{tree : Tree}}
    (e : Cell K ≃ Column (span K)) {{P : S → Cmd S}} {{s : S}}
    (hk : 0<K) (len : 2≤N) (align : w*h=K*N)
    (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ L) (sy : ∀ i, y i ≤ L)
    (big : h*L^2+1<2^w)
    (next : Runs P s u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) (pack (2^w) (cyc x y)) 1) a) b tree) :
    Runs (PowerClass.Shift.Cyclic.Output.program e P s) (beginAt K) u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) 0 1) a) b
      (timed (charge K N) tree) := convolve e hk len align x y sx sy big next

open PowerClass.Shift.Cyclic.Output in
theorem accTime (K N : ℕ) : charge K N = (N+3)*((12*K+8)*N+4) := clock K N

open PowerClass.Shift.Packed PowerClass.Shift.Packed.LocalTest in
theorem slotsAnchor {{n h U : ℕ}} [NeZero h] (x y : ZMod h → ℕ)
    (sx : Flat U x) (sy : Flat U y) (cp : n.Coprime h) (j : ZMod h) :
    (∀ i, cyc x y i ≡ cyc x y j [MOD n]) ↔ (∀ i, cyc x y i ≡ h*U^2 [MOD n]) :=
  anchor x y sx sy cp j

open PowerClass.Shift.Packed.LocalTest EF.Criterion.MulDigit in
theorem slotsLow {{n K x y : ℕ}} (A : Digit K) (odd : Odd n) (cap : 2*A.val < 2^K)
    (hx : x ≤ A.val*n) (hy : y ≤ A.val*n) :
    x ≡ y [MOD n] ↔ x+A.val*n=y+(PowerClass.Shift.Packed.LocalTest.first A (digit K x)
      (digit K y) (digit K n)).val*n := exact_iff A odd cap hx hy

open PowerClass.Shift.Packed.LocalTest PowerClass.Shift.Cyclic Replay
    EF.Criterion.Sweep EF.Criterion.MulDigit in
theorem slotsClock {{K N x y n : ℕ}} {{S : Type}} {{u a b : Bits}} {{tree : Tree}}
    (e : Cell K ≃ Column (span K)) (A : Digit K)
    {{P : S → Cmd S}} (go : Bool → S) (odd : Odd n)
    (cap : 2*A.val < 2^K) (left : x ≤ A.val*n) (right : y ≤ A.val*n)
    (many : 0 < N) (hx : x < (2^K)^N) (hy : y < (2^K)^N) (hn : n < (2^K)^N)
    (later : Runs P (go (decide (x%n=y%n))) u (stack (strip e N x y n 1) a) b tree) :
    Runs (observer e A go P) (.inl (.enter false (PowerClass.Shift.Packed.LocalTest.start K))) u
      (stack (strip e N x y n 1) a) b (timed (price K N) tree) :=
  compare_slots e A go odd cap left right many hx hy hn later

open PowerClass.Shift PowerClass.Shift.Packed PowerClass.Shift.Packed.LocalTest Polynomial in
theorem slotsRing {{n h a : ℕ}} [NeZero h] [Nontrivial (ZMod n)] (odd : Odd n)
    (cp : n.Coprime h) (x : ZMod h → ℕ) (sx : Flat (offset h n) x)
    (unit : a.Coprime h) (j : ZMod h) :
    let f := pol (centred n (offset h n) x)
    let c := cyc x (x ∘ rotate unit)
    X^h-1 ∣ f*perm h a f ↔ ∀ i, c i ≡ c j [MOD n] :=
  criterion odd cp x sx unit j

open PowerClass.Shift.Cyclic PowerClass.Shift.Packed PowerClass.Shift.Packed.LocalTest
    PowerClass.Shift Polynomial EF.Criterion.Sweep EF.Criterion.MulDigit in
theorem slotsAll {{n h a K N : ℕ}} [NeZero h] [Nontrivial (ZMod n)]
    (e : Cell K ≃ Column (span K)) (A : Digit K)
    (odd : Odd n) (cp : n.Coprime h) (size : A.val=8*h^3) (fits : 2*A.val < 2^K)
    (pos : 0 < N) (space : A.val*n < (2^K)^N)
    (x : ZMod h → ℕ) (sx : Flat (offset h n) x) (unit : a.Coprime h)
    (j : ZMod h) :
    let f := pol (centred n (offset h n) x)
    let c := cyc x (x ∘ rotate unit)
    X^h-1 ∣ f*perm h a f ↔
      ∀ i, i ≠ j → done' ((strip e N (c i) (c j) n 1).foldl (read e A)
        (PowerClass.Shift.Packed.LocalTest.start K))=true :=
  PowerClass.Shift.Packed.LocalTest.full e A odd cp size fits pos space x sx unit j

open Replay.Composite.Ternary in
theorem trSafe {{n : ℕ}} (bad : detects n) : ¬ n.Prime := safe bad

open Replay.Composite.Ternary in
theorem trExact (g : ℕ) : detects (raw [g,g]) ↔ ¬ ∃ a : ℕ, g+1=3^a := exact_failed g

open Replay.Composite.Ternary in
theorem trNew {{k : ℕ}} (pos : 0 < k) : detects (Changing.number k) :=
  Changing.caught pos

open Replay.Composite.Ternary in
theorem trOld (k : ℕ) : detects (triple k) := fixed_gaps k

open Replay.Composite.Ternary in
theorem trSmall : Changing.number 0=73 ∧ ¬ detects 73 := ⟨Changing.edge.1,edge_bypass⟩

open Replay Replay.Composite.Ternary in
theorem trInstall {{S : Type}} (J : Tail S) :
    ∃ P : OddPlan (Front S), Aligned J P := install J

open Replay Replay.Composite.Ternary in
theorem trMiss {{S : Type}} {{n : ℕ}} {{J : Tail S}} {{P : OddPlan (Front S)}} (ok : Aligned J P)
    (hn : Odd n) (big : 1<n) (ordinary : ¬ near n) :
    ∀ z : Bits, (P.plan.tree n).accept z=(J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + 2*n.size + 1 :=
  Replay.Composite.Ternary.skip ok hn big ordinary

open Replay Replay.Composite.Ternary in
theorem trFuel {{S : Type}} {{n k : ℕ}} {{J : Tail S}} {{P : OddPlan (Front S)}} (ok : Aligned J P)
    (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : detects n) (e : Addr (Front S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = label n.size j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (label n.size j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (label n.size j+2) = none :=
  frozen_hit ok hn large hit e entry

open Replay.Composite.Ternary in
theorem trCap {{b j : ℕ}} (hb : 131072 ≤ b) (hj : j ≤ rounds b) :
    2048*(label b j+3) ≤ b^2 := full_budget hb hj

open Replay Replay.Composite.Ternary in
theorem trPrime {{S : Type}} {{n : ℕ}} {{J : Tail S}} {{P : OddPlan (Front S)}} (ok : Aligned J P)
    (hp : n.Prime) (ho : Odd n) :
    ∃ j, (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (label n.size j+1 : ℕ) :=
  prime_credit ok hp ho

open Replay.Composite.Ternary.Coin in
theorem coinMark (b : Bool) : (Marked.base [b]).bits.reverse=[true,b,false,true,true] :=
  Replay.Composite.Ternary.Coin.bits b

open Replay.Composite.Ternary Replay.Composite.Ternary.Coin in
theorem coinTime {{K b j : ℕ}} (hk : 16384 ≤ K) (hb : 8*K ≤ b) (hi : j ≤ rounds b) :
    2*allowance K b j + cap b < CM.V b :=
  Replay.Composite.Ternary.Coin.budget hk hb hi

open Replay.Composite.Ternary Replay.Composite.Ternary.Coin in
theorem coinEven {{n : ℕ}} (hit : detects n) : Odd n.size := odd_hit hit

open Replay.Composite.Ternary Replay.Composite.Ternary.Coin in
theorem coinActual : detects (raw [65535,65535]) ∧ (raw [65535,65535]).size=131073 ∧
    label 131073 2+3=4456466 := reachable

open Replay Replay.Composite.Ternary Replay.Composite.Ternary.Coin Focus
    EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem coinProfit {{K M p : ℕ}} {{Q S : Type}} {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    {{D : Scout e d M Q}} {{T : Engine e d (Brief.keep K) M (Sample.width 0) S}}
    {{hk : 16384 ≤ K}} {{hm : 8*K ≤ M}}
    {{P : OddPlan (Front (Place K M Q S))}}
    (h : Aligned (backend D T hk hm) P) (hp : p.Prime) (big : M ≤ p.size)
    (svc : Brief.All T p) (lim : Brief.Cap T p (cap p.size)) : (P.plan.tree p).Pays p.size :=
  Replay.Composite.Ternary.Coin.paid h hp big svc lim

open Replay.Composite.Ternary.Coin Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem coinFrozen {{K M : ℕ}} {{Q S : Type}} [Fintype Q] [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (ans : PowerClass.Shift.Answer T)
    (lim : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (cap p.size))
    (bad : Fallback D T) : ({statement}) :=
  Replay.Composite.Ternary.Coin.solve D T hk hm ans lim bad

open PowerClass.Degree Polynomial in
theorem degreeUniform {{p h : ℕ}} [Fact p.Prime] (cop : p.Coprime h) {{P : (ZMod p)[X]}}
    (div : P ∣ cyclotomic h (ZMod p)) : PowerClass.period p h ∣ P.natDegree := divisor cop div

open PowerClass.Degree Polynomial in
theorem degreeForce {{n h : ℕ}} [NeZero h] [IsCyclic (ZMod h)ˣ] (hi : 1<h)
    (cp : n.Coprime h) {{P : (ZMod n)[X]}} (mon : P.Monic) (div : P ∣ cyclotomic h (ZMod n))
    (stop : Nat.gcd P.natDegree h.totient ∣ PowerClass.period n h) : PowerClass.Restricts n h :=
  local_degree hi cp mon div stop

open PowerClass.Degree in
theorem degreePool {{n h m : ℕ}} [NeZero h] [IsCyclic (ZMod h)ˣ] {{v : Fin m → Piece n}}
    (hi : 1<h) (cp : n.Coprime h) (ok : Collection n h m v) : PowerClass.Restricts n h :=
  Collection.sound hi cp ok

open PowerClass.Degree in
theorem degreeMiddle {{n h : ℕ}} (hp : n.Prime) (cp : n.Coprime h) (hi : 1<h)
    (two : 2 ≤ PowerClass.Lower.index n h) :
    ∃ F : Piece n, F.Pass h ∧ 0 < F.left.natDegree ∧
      F.left.natDegree ≤ F.right.natDegree ∧
      F.right.natDegree ≤ F.left.natDegree + 4*PowerClass.period n h := middle hp cp hi two

open PowerClass.Degree PowerClass.Shift.Packed Polynomial in
theorem degreePacked {{h n : ℕ}} [NeZero n] [Fact h.Prime] [Nontrivial (ZMod n)]
    {{P Q : (ZMod n)[X]}} (low : P.natDegree+Q.natDegree < h) :
    P*Q=cyclotomic h (ZMod n) ↔ ∀ i, cyc (digits h P) (digits h Q) i ≡ 1 [MOD n] :=
  by_product low

open PowerClass.Degree Polynomial in
theorem degreeZero {{n h : ℕ}} [Fact n.Prime] (W : (ZMod n)[X])
    (stop : Nat.gcd (gcd (cyclotomic h (ZMod n)) W).natDegree h.totient ∣ PowerClass.period n h) :
    ∃ F : Piece n, F.Pass h ∧ F.left=gcd (cyclotomic h (ZMod n)) W := zero_test W stop

theorem degreeCorrect {{n t : ℕ}} (large : 65 ≤ n.size) :
    PowerClass.Degree.Found n t ↔ n.Prime := PowerClass.Degree.exactness large

open Replay.Composite.Ternary.Coin Focus EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem degreeFrozen {{K M : ℕ}} {{Q S : Type}} [Fintype Q] [Fintype S]
    {{e : Lane K ≃ Column (width K)}} {{d : Ext K}}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (ans : ∀ n z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ PowerClass.Degree.Found n (PowerClass.Scalar.Triangular.seed K n z)))
    (lim : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (cap p.size))
    (bad : Fallback D T) : ({statement}) := PowerClass.Degree.solve D T hk hm ans lim bad

open PowerClass.Degree.Projective Polynomial in
theorem projScale {{p : ℕ}} [Fact p.Prime] {{P : (ZMod p)[X]}}
    (mon : P.Monic) (pos : 0<P.natDegree) :
    ∃ a : ZMod p, IsUnit a ∧ Short (bits p P.natDegree) (C a*P) :=
  PowerClass.Degree.Projective.scale mon pos

open PowerClass.Degree.Projective in
theorem projGain (k n : ℕ) : bits n k = n.size-n.size/(k+1) := saving k

open PowerClass.Degree.Projective PowerClass.Shift.Packed Polynomial in
theorem projConstant {{n h A B : ℕ}} [Fact h.Prime] [Nontrivial (ZMod n)]
    {{x y : ZMod h → ℕ}} {{P Q : (ZMod n)[X]}}
    (p : Represents P A x) (q : Represents Q B y)
    (total : P.natDegree+Q.natDegree=h.totient) (j : ZMod h) :
    P*Q=C (P.leadingCoeff*Q.leadingCoeff)*cyclotomic h (ZMod n) ↔
      ∀ i, cyc x y i ≡ cyc x y j [MOD n] :=
  PowerClass.Degree.Projective.criterion p q total j

open PowerClass.Degree.Projective PowerClass.Shift.Packed in
theorem projRestrict {{n h A B : ℕ}} [Fact h.Prime] [Nontrivial (ZMod n)]
    {{x y : ZMod h → ℕ}} {{F : PowerClass.Degree.Piece n}}
    (cp : n.Coprime h) (p : Represents F.left A x) (q : Represents F.right B y)
    (total : F.left.natDegree+F.right.natDegree=h.totient)
    (lu : IsUnit F.left.leadingCoeff) (ru : IsUnit F.right.leadingCoeff)
    (cut : Nat.gcd F.left.natDegree h.totient ∣ PowerClass.period n h)
    (j : ZMod h) (accept : ∀ i, cyc x y i ≡ cyc x y j [MOD n]) : PowerClass.Restricts n h :=
  conclude cp p q total lu ru cut j accept

open PowerClass.Degree.Projective PowerClass.Shift.Packed in
theorem projAll {{n h k : ℕ}} [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    (pos : 0 < k) (lt : k < PowerClass.Lower.index n h) (cop : k.Coprime (PowerClass.Lower.index n h)) :
    ∃ (F : PowerClass.Degree.Piece n) (x y : ZMod h → ℕ), Pass h F ∧
      F.left.natDegree=k*PowerClass.period n h ∧ F.left.natDegree+F.right.natDegree=h.totient ∧
      Represents F.left (2^bits n F.left.natDegree) x ∧
      Represents F.right (2^bits n F.right.natDegree) y ∧
      ∀ i, cyc x y i ≡ cyc x y 0 [MOD n] := selected hp cp pos lt cop

open PowerClass.Degree.Projective PowerClass.Shift.Packed in
theorem projPacked {{h a b w : ℕ}} [NeZero h] (x y : ZMod h → ℕ)
    (sx : ∀ i, x i ≤ 2*2^a) (sy : ∀ i, y i ≤ 2*2^b)
    (wide : size h a b ≤ w) :
    pack (2^w) x*pack (2^w) y % ((2^w)^h-1) = pack (2^w) (cyc x y) :=
  PowerClass.Degree.Projective.exact x y sx sy wide

open PowerClass.Degree.Projective.Cancel in
theorem cancelAll {{n x y : ℕ}} (odd : Odd n) (K L : ℕ)
    (left : x < y+(2^K)^L*n) (right : y < x+(2^K)^L*n) :
    x ≡ y [MOD n] ↔ value K n y x L=y ∨ value K n y x L=y+n :=
  criterion odd K L left right

open PowerClass.Degree.Projective.Cancel in
theorem cancelExpansion {{n : ℕ}} (odd : Odd n) (K y x i : ℕ) :
    ∃ a < (2^K)^i, (2^K)^i*value K n y x i+y=x+(2^K)^i*y+a*n :=
  expansion odd K y x i

open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
    PowerClass.Shift.Cyclic PowerClass.Degree.Projective.Cancel in
theorem cancelRun {{K N x y n L : ℕ}} {{S : Type}} {{a b u : Bits}} {{tree : Tree}}
    (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (go : Bool → S) {{P : S → Cmd S}} (hk : 0<K)
    (odd : Odd n) (xs : x < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (budget : L≤N) (steps : 0 < L)
    (xnear : x < y+(2^K)^L*n) (ynear : y < x+(2^K)^L*n)
    (r : Runs P (go (decide (x%n=y%n))) u (stack (strip s N (value K n y x L) y n 0) a) b tree) :
    Runs (PowerClass.Degree.Projective.Cancel.machine e s go P) (.inl (.enter false (Mont.initial K))) u
      (stack (strip s N x y n (2^(N-L))) a) b (timed (bill K N L) tree) :=
  PowerClass.Degree.Projective.Cancel.compare e s go hk odd xs space ns budget steps xnear ynear r

open PowerClass.Degree.Projective.Cancel EF.Criterion.Sweep PowerClass.Shift.Cyclic in
theorem cancelTime (K N L : ℕ) :
    bill K N L = L*cost (span K) N + cost (span K) N := flag_price K N L

open PowerClass.Degree.Projective.Cancel in
theorem cancelPlace {{K N b w : ℕ}} (hk : 0<K) (fit : w ≤ K*N) (small : b < w) :
    0 < N-b/K ∧ N-b/K ≤ N ∧ w ≤ K*(N-b/K)+b := place hk fit small

open PowerClass.Parallel EF.Criterion EF.Criterion.Sweep in
theorem batchProjection {{h K : ℕ}} {{Q : Type}} (e : Code h K)
    (s : PowerClass.Shift.Cyclic.Cell K ≃ Column (PowerClass.Shift.Cyclic.span K))
    (g : Bool → Rule Q (PowerClass.Shift.Cyclic.span K)) (j : ZMod h)
    (q : ZMod h → Q) (cs : Sheet h K) :
    let r := both (batch e s g) q cs
    let t := both g (q j) (cs.map (view e s j))
    r.1 j=t.1 ∧ r.2.map (view e s j)=t.2 :=
  projection e s g j q cs

open PowerClass.Parallel in
theorem batchState {{h K : ℕ}} [NeZero h] {{S : Type}} [Fintype S] :
    Nonempty (Fintype (PowerClass.Parallel.State h K S)) := finiteState

open PowerClass.Parallel EF.Criterion EF.Criterion.Sweep Replay PowerClass.Shift.Packed
    PowerClass.Shift.Cyclic in
theorem batchRun {{K h N n A B w : ℕ}} [NeZero h] {{S : Type}}
    {{a b u : Bits}} {{tree : Tree}} (e : Code h K) (s : Cell K ≃ Column (span K))
    (d : MulDigit.Lane K ≃ Column (MulDigit.width K))
    (go : Bool → S) {{P : S → Cmd S}} (hk : 0<K)
    (f g : ZMod h → ℕ) (j : ZMod h) (odd : Odd n)
    (sx : ∀ i, f i ≤ 2*2^A) (sy : ∀ i, g i ≤ 2*2^B)
    (lim : PowerClass.Degree.Projective.size h A B ≤ w) (high : n.size < w)
    (fit : w ≤ K*N) (small : A+2 ≤ K*(n.size/K))
    (r : ∀ out, View e s out N (rest K n (cyc f g j) (N-n.size/K) (cyc f g)) (cyc f g j) n 0 →
      Runs P (go (agree n (cyc f g) (cyc f g j))) u (stack out a) b tree) :
    Runs (PowerClass.Parallel.machine e s d j go P) (.inl (.enter false (init h K))) u
      (stack (rows e N f g (fun _ => 0) n 1 (2^(N-n.size/K))) a) b
      (timed (price h K N (N+2)) tree) :=
  PowerClass.Parallel.projective e s d go hk f g j odd sx sy lim high fit small r

open PowerClass PowerClass.Parallel PowerClass.Shift.Packed PowerClass.Degree.Projective in
theorem batchSound {{n h A B : ℕ}} [Fact h.Prime] [Nontrivial (ZMod n)]
    {{F : Degree.Piece n}} {{f g : ZMod h → ℕ}} (cp : n.Coprime h)
    (p : Represents F.left A f) (q : Represents F.right B g)
    (total : F.left.natDegree+F.right.natDegree=h.totient)
    (lu : IsUnit F.left.leadingCoeff) (ru : IsUnit F.right.leadingCoeff)
    (cut : Nat.gcd F.left.natDegree h.totient ∣ period n h)
    (j : ZMod h) (yes : agree n (cyc f g) (cyc f g j)=true) : Restricts n h :=
  PowerClass.Parallel.accepted (F:=F) cp p q total lu ru cut j yes

open PowerClass.Parallel in
theorem batchClock {{h K N R : ℕ}} (lt : R<N) :
    price h K N (R+1)+price h K N (N-R+1)=price h K N (N+2) :=
  PowerClass.Parallel.clock lt

#print axioms batchProjection
#print axioms batchState
#print axioms batchRun
#print axioms batchSound
#print axioms batchClock
#print axioms cancelAll
#print axioms cancelExpansion
#print axioms cancelRun
#print axioms cancelTime
#print axioms cancelPlace
#print axioms projScale
#print axioms projGain
#print axioms projConstant
#print axioms projRestrict
#print axioms projAll
#print axioms projPacked
#print axioms degreeUniform
#print axioms degreeForce
#print axioms degreePool
#print axioms degreeMiddle
#print axioms degreePacked
#print axioms degreeZero
#print axioms degreeCorrect
#print axioms degreeFrozen
#print axioms coinMark
#print axioms coinTime
#print axioms coinEven
#print axioms coinActual
#print axioms coinProfit
#print axioms coinFrozen
#print axioms trSafe
#print axioms trExact
#print axioms trNew
#print axioms trOld
#print axioms trSmall
#print axioms trInstall
#print axioms trMiss
#print axioms trFuel
#print axioms trCap
#print axioms trPrime
#print axioms slotsAnchor
#print axioms slotsLow
#print axioms slotsClock
#print axioms slotsRing
#print axioms slotsAll
#print axioms accNormalize
#print axioms accBoard
#print axioms accFma
#print axioms accOutput
#print axioms accTime
#print axioms scoutPrimeCash
#print axioms scoutSpent
#print axioms scoutMask
#print axioms scoutFactor
#print axioms scoutOneFrozen
#print axioms cyclicCode
#print axioms cyclicRotation
#print axioms cyclicMachine
#print axioms cyclicPacked
#print axioms cyclicCost
#print axioms cyclicGain
#print axioms packedWrap
#print axioms packedRecover
#print axioms packedRing
#print axioms packedSafe
#print axioms packedSupply
#print axioms packedLimit
#print axioms packedFirst
#print axioms packedTrace
#print axioms coeffHalf
#print axioms coeffBound
#print axioms coeffCount
#print axioms coeffGap
#print axioms coeffDecode
#print axioms coeffTrust
#print axioms shiftBan
#print axioms shiftSound
#print axioms shiftPrime
#print axioms shiftOrder
#print axioms shiftOnce
#print axioms shiftComplete
#print axioms shiftMass
#print axioms shiftFrozen
#print axioms powerSmall
#print axioms powerSubgroup
#print axioms powerGraph
#print axioms powerBoth
#print axioms powerExact
#print axioms powerMax
#print axioms powerRetry
#print axioms powerClock
#print axioms basisNorm
#print axioms basisAnchor
#print axioms basisIndependent
#print axioms basisComplete
#print axioms basisForce
#print axioms basisPrime
#print axioms basisSafe
#print axioms basisSupply
#print axioms basisFrozen
#print axioms signSound
#print axioms signReceipt
#print axioms signHalf
#print axioms signAlign
#print axioms signPrime
#print axioms signBridge
#print axioms signOk
#print axioms signSupply
#print axioms signFrozen
#print axioms transferFilter
#print axioms transferTrace
#print axioms transferSingle
#print axioms transferEvery
#print axioms transferBack
#print axioms transferCache
#print axioms transferLoss
#print axioms transferFrozen
#print axioms quotientExists
#print axioms quotientUnique
#print axioms quotientDegree
#print axioms quotientCyclic
#print axioms quotientCost
#print axioms quotientWeights
#print axioms quotientTable
#print axioms quotientSafe
#print axioms quotientPrime
#print axioms quotientReady
#print axioms quotientLoss
#print axioms quotientFrozen
#print axioms valueRestrict
#print axioms valueSep
#print axioms valueAll
#print axioms valueReady
#print axioms valueExists
#print axioms valueSafe
#print axioms valueLoss
#print axioms valuePaid
#print axioms valueFrozen
#print axioms centreDigits
#print axioms centreTight
#print axioms centreCases
#print axioms centreLift
#print axioms centrePrime
#print axioms centreMultiply
#print axioms centreIff
#print axioms centreFrozen
#print axioms orbitLocal
#print axioms orbitPrime
#print axioms orbitRotate
#print axioms orbitMerge
#print axioms orbitSound
#print axioms orbitPlus
#print axioms orbitSmall
#print axioms orbitBound
#print axioms orbitIff
#print axioms orbitFrozen
#print axioms foldExact
#print axioms foldForce
#print axioms foldAt
#print axioms foldCost
#print axioms foldSwap
#print axioms foldIff
#print axioms foldFrozen
#print axioms tinyVanish
#print axioms tinyFromAny
#print axioms tinyMass
#print axioms tinyNecessary
#print axioms tinyPossible
#print axioms tinyBound
#print axioms tinyAll
#print axioms tinyIff
#print axioms tinyFrozen
#print axioms normSpread
#print axioms normOrder
#print axioms normShort
#print axioms normTogether
#print axioms normEligible
#print axioms normIff
#print axioms normFrozen
#print axioms liftJump
#print axioms liftExact
#print axioms liftSafe
#print axioms liftSmallPrime
#print axioms liftShort
#print axioms liftWidths
#print axioms liftCheap
#print axioms liftPrime
#print axioms liftEligible
#print axioms liftIff
#print axioms liftFrozen
#print axioms digitApprox
#print axioms digitCarry
#print axioms digitCases
#print axioms digitSmall
#print axioms digitPrime
#print axioms digitSized
#print axioms digitEligible
#print axioms digitIff
#print axioms digitFrozen
#print axioms classRoom
#print axioms classTickets
#print axioms classSmall
#print axioms classSample
#print axioms classHit
#print axioms classPrime
#print axioms classSize
#print axioms classEligible
#print axioms classIff
#print axioms classFrozen
#print axioms sparsePaths
#print axioms sparseResidues
#print axioms briefLive
#print axioms briefCost
#print axioms briefOne
#print axioms briefFrozen
#print axioms briefGrid
#print axioms briefTenth
#print axioms atomOrder
#print axioms atomQuota
#print axioms atomGraph
#print axioms atomAdaptive
#print axioms atomPlan
#print axioms atomFrozen
#print axioms sharedRead
#print axioms sharedCheck
#print axioms sharedExists
#print axioms sharedCount
#print axioms sharedCost
#print axioms sharedFrozen
#print axioms orderColumn
#print axioms columnDetection
#print axioms columnUnique
#print axioms columnAdditive
#print axioms columnFrozen
#print axioms fourthCriterion
#print axioms fourthRatios
#print axioms fourthLocal
#print axioms fourthJoin
#print axioms fourthPair
#print axioms fourthRows
#print axioms fourthFrozen
#print axioms gapMissing
#print axioms gapProducts
#print axioms gapSubgroup
#print axioms gapSize
#print axioms gapLimit
#print axioms gapRich
#print axioms gapDeterminant
#print axioms gapGraph
#print axioms gapExists
#print axioms gapFrozen
#print axioms seedFiber
#print axioms seedLong
#print axioms seedSemiprime
#print axioms seedNinths
#print axioms seedShrink
#print axioms seedReducedCheck
#print axioms seedReducedTable
#print axioms fiberFrozen
#print axioms seedMissing
#print axioms seedFill
#print axioms seedSound
#print axioms seedExact
#print axioms seedPivot
#print axioms seedNoLogs
#print axioms seedTable
#print axioms seedNodes
#print axioms seedFrozen
#print axioms offsetSmall
#print axioms offsetTwo
#print axioms offsetIndependent
#print axioms offsetTwice
#print axioms offsetMoment
#print axioms offsetRectangle
#print axioms offsetCriterion
#print axioms offsetCheck
#print axioms offsetCount
#print axioms offsetFrozen
#print axioms linkVolume
#print axioms linkCount
#print axioms linkOverflow
#print axioms linkBudget
#print axioms relationPrime
#print axioms relationProjection
#print axioms relationBound
#print axioms relationDistinct
#print axioms relationUnits
#print axioms relationCheck
#print axioms relationHit
#print axioms relationRisk
#print axioms relationFrozen
#print axioms octBalance
#print axioms octFastMiss
#print axioms octRestore
#print axioms octDue
#print axioms octStrong
#print axioms octPayment
#print axioms octFrozen
#print axioms octBox
#print axioms cutSteps
#print axioms cutRejection
#print axioms cutCompleteness
#print axioms cutRare
#print axioms cutInsufficient
#print axioms affineDivisor
#print axioms affineCertificate
#print axioms affineMiss
#print axioms affineGuard
#print axioms affinePayment
#print axioms affineFrozen
#print axioms signedCoverage
#print axioms signedQuarter
#print axioms signedLimit
#print axioms signedPayment
#print axioms signedFrozen
#print axioms samplingFloor
#print axioms countedFrequency
#print axioms tenthCoverage
#print axioms arbitraryRate
#print axioms exactPerWord
#print axioms exactRetry
#print axioms exactPayment
#print axioms exactFrozen
#print axioms unrestrictedCoverage
#print axioms fixedBill
#print axioms meanWork
#print axioms highSavings
#print axioms fullShare
#print axioms partialShare
#print axioms verifierCut
#print axioms memoAccept
#print axioms noUnitRequest
#print axioms unavoidableSize
#print axioms oneReadWrite
#print axioms necessaryMass
#print axioms verifierWord
#print axioms fastWordMass
#print axioms reusedSound
#print axioms reusedDominates
#print axioms reusedRequests
#print axioms reusedHalf
#print axioms reusedFrozen
#print axioms gateEven
#print axioms gateSmall
#print axioms gateLive
#print axioms gateShare
#print axioms gateF
#print axioms gateFrozen
#print axioms concreteMargin
#print axioms rawFrame
#print axioms preparedGuard
#print axioms preparedCost
#print axioms preparedReject
#print axioms guardExit
#print axioms guardBudget
#print axioms fullGuard
#print axioms markedFrame
#print axioms markedRare
#print axioms markedClocks
#print axioms markedReject
#print axioms rawCompare
#print axioms rawCost
#print axioms rawPayment
#print axioms markedFrozen
#print axioms prefixSound
#print axioms prefixBad
#print axioms prefixRequests
#print axioms prefixPayment
#print axioms prefixFrozen
#print axioms noDiscSound
#print axioms sharedBase
#print axioms splitFailures
#print axioms splitPayment
#print axioms splitFrozen
#print axioms universalWord
#print axioms universalRate
#print axioms uniformPayment
#print axioms uniformFrozen
#print axioms order_frozen
#print axioms order_rate
#print axioms order_cost
#print axioms order_verifier
#print axioms frozenVerifierCases
#print axioms frozenDefs
#print axioms frozenLoop
#print axioms frozenCorrect
#print axioms frozenMiller
#print axioms frozenUse
#print axioms frozenMinima
#print axioms frozenJobs
#print axioms frozenParts
#print axioms checkedReplay
#print axioms checkedTiming
#print axioms frozenOdd
#print axioms unrestrictedReplay
#print axioms checkedFallback
#print axioms frozenFallback
#print axioms sameVerifierExample
#print axioms frozenConstant
#print axioms frozenGeneratorSlack
#print axioms frozenTeam
#print axioms frozenTwoTests
#print axioms checkedStackSaving
#print axioms checkedEnvelope
#print axioms checkedBuffer

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`{mod}).isPrefixOf m || (`{single}).isPrefixOf m || (`BitRace).isPrefixOf m || m == `tools.e3.Zero ||
        m.toString.startsWith "Race" then
      logInfo m!"模块 {{m}}"
      for n in data.constNames do
        let deps ← collectAxioms n
        logInfo m!"声明 {{n}} {{toString deps.toList}}"
"""
    (out / "Audit.lean").write_text(body, encoding="utf-8")


def check(log):
    names = {".".join(p.relative_to("lean").with_suffix("").parts) for p in base.rglob("*.lean")}
    names.update({mod, "BitRace", "tools.e3.Zero"})
    names.update(p.stem for p in Path("lean").glob("Race*.lean"))
    names.update(single + "." + m for m in ("SharedPowers", "SelectModulus", "BalancedOrbit", "SingleCriterion"))
    names.update(".".join(p.with_suffix("").parts) for p in Path("BitRace").rglob("*.lean"))
    lines = Path(log).read_text(encoding="utf-8-sig").splitlines()
    assert {line[3:] for line in lines if line.startswith("模块 ")} == names
    uses = set()
    checks = set()
    decls = set()
    for line in lines:
        if line.startswith("模块 "):
            continue
        if line.startswith("声明 "):
            decls.add(line.split()[1])
        else:
            assert line.startswith("'"), line
            checks.add(line.split("'")[1])
            if line.endswith("does not depend on any axioms"):
                continue
        match = re.search(r"\[([^\]]*)\]$", line)
        assert match, line
        if match[1]:
            uses.update(match[1].split(", "))
    assert checks == {"batchProjection", "batchState", "batchRun", "batchSound", "batchClock",
                      "cancelAll", "cancelExpansion", "cancelRun", "cancelTime", "cancelPlace",
                      "projScale", "projGain", "projConstant", "projRestrict", "projAll", "projPacked",
                      "degreeUniform", "degreeForce", "degreePool", "degreeMiddle", "degreePacked", "degreeZero", "degreeCorrect", "degreeFrozen",
                      "coinMark", "coinTime", "coinEven", "coinActual", "coinProfit", "coinFrozen",
                      "trSafe", "trExact", "trNew", "trOld", "trSmall", "trInstall", "trMiss", "trFuel", "trCap", "trPrime",
                      "slotsAnchor", "slotsLow", "slotsClock", "slotsRing", "slotsAll",
                      "accNormalize", "accBoard", "accFma", "accOutput", "accTime",
                      "scoutPrimeCash", "scoutSpent", "scoutMask", "scoutFactor", "scoutOneFrozen",
                      "cyclicCode", "cyclicRotation", "cyclicMachine", "cyclicPacked", "cyclicCost", "cyclicGain",
                      "packedWrap", "packedRecover", "packedRing", "packedSafe", "packedSupply", "packedLimit", "packedFirst", "packedTrace",
                      "coeffHalf", "coeffBound", "coeffCount", "coeffGap", "coeffDecode", "coeffTrust",
                      "shiftBan", "shiftSound", "shiftPrime", "shiftOrder", "shiftOnce", "shiftComplete", "shiftMass", "shiftFrozen",
                      "powerSmall", "powerSubgroup", "powerGraph", "powerBoth", "powerExact", "powerMax", "powerRetry", "powerClock",
                      "basisNorm", "basisAnchor", "basisIndependent", "basisComplete", "basisForce", "basisPrime", "basisSafe", "basisSupply", "basisFrozen",
                      "signSound", "signReceipt", "signHalf", "signAlign", "signPrime", "signBridge", "signOk", "signSupply", "signFrozen",
                      "transferFilter", "transferTrace", "transferSingle", "transferEvery", "transferBack", "transferCache", "transferLoss", "transferFrozen",
                      "quotientExists", "quotientUnique", "quotientDegree", "quotientCyclic", "quotientCost", "quotientWeights", "quotientTable", "quotientSafe", "quotientPrime", "quotientReady", "quotientLoss", "quotientFrozen",
                      "valueRestrict", "valueSep", "valueAll", "valueReady", "valueExists", "valueSafe", "valueLoss", "valuePaid", "valueFrozen",
                      "centreDigits", "centreTight", "centreCases", "centreLift", "centrePrime", "centreMultiply", "centreIff", "centreFrozen",
                      "orbitLocal", "orbitPrime", "orbitRotate", "orbitMerge", "orbitSound", "orbitPlus", "orbitSmall", "orbitBound", "orbitIff", "orbitFrozen",
                      "foldExact", "foldForce", "foldAt", "foldCost", "foldSwap", "foldIff", "foldFrozen",
                      "tinyVanish", "tinyFromAny", "tinyMass", "tinyNecessary", "tinyPossible", "tinyBound", "tinyAll", "tinyIff", "tinyFrozen",
                      "normSpread", "normOrder", "normShort", "normTogether", "normEligible", "normIff", "normFrozen",
                      "liftJump", "liftExact", "liftSafe", "liftSmallPrime", "liftShort", "liftWidths", "liftCheap", "liftPrime", "liftEligible", "liftIff", "liftFrozen",
                      "digitApprox", "digitCarry", "digitCases", "digitSmall", "digitPrime", "digitSized", "digitEligible", "digitIff", "digitFrozen",
                      "classRoom", "classTickets", "classSmall", "classSample", "classHit", "classPrime", "classSize", "classEligible", "classIff", "classFrozen",
                      "sparsePaths", "sparseResidues", "briefLive", "briefCost", "briefOne", "briefFrozen", "briefGrid", "briefTenth",
                      "atomOrder", "atomQuota", "atomGraph", "atomAdaptive", "atomPlan", "atomFrozen",
                      "sharedRead", "sharedCheck", "sharedExists", "sharedCount", "sharedCost", "sharedFrozen",
                      "orderColumn", "columnDetection", "columnUnique", "columnAdditive", "columnFrozen",
                      "fourthCriterion", "fourthRatios", "fourthLocal", "fourthJoin", "fourthPair", "fourthRows", "fourthFrozen",
                      "gapMissing", "gapProducts", "gapSubgroup", "gapSize", "gapLimit", "gapRich", "gapDeterminant", "gapGraph", "gapExists", "gapFrozen",
                      "seedFiber", "seedLong", "seedSemiprime", "seedNinths", "seedShrink", "seedReducedCheck", "seedReducedTable", "fiberFrozen",
                      "seedMissing", "seedFill", "seedSound", "seedExact", "seedPivot", "seedNoLogs", "seedTable", "seedNodes", "seedFrozen",
                      "offsetSmall", "offsetTwo", "offsetIndependent", "offsetTwice", "offsetMoment", "offsetRectangle", "offsetCriterion", "offsetCheck", "offsetCount", "offsetFrozen",
                      "linkVolume", "linkCount", "linkOverflow", "linkBudget",
                      "relationPrime", "relationProjection", "relationBound", "relationDistinct", "relationUnits", "relationCheck", "relationHit", "relationRisk", "relationFrozen",
                      "octBalance", "octFastMiss", "octRestore", "octDue", "octStrong", "octPayment", "octFrozen", "octBox",
                      "cutSteps", "cutRejection", "cutCompleteness", "cutRare", "cutInsufficient",
                      "affineDivisor", "affineCertificate", "affineMiss", "affineGuard", "affinePayment", "affineFrozen",
                      "signedCoverage", "signedQuarter", "signedLimit", "signedPayment", "signedFrozen",
                      "samplingFloor", "countedFrequency", "tenthCoverage", "arbitraryRate",
                      "exactPerWord", "exactRetry", "exactPayment", "exactFrozen", "unrestrictedCoverage",
                      "fixedBill", "meanWork", "highSavings", "fullShare", "partialShare", "verifierCut",
                      "memoAccept", "noUnitRequest", "unavoidableSize", "oneReadWrite", "necessaryMass", "verifierWord", "fastWordMass",
                      "reusedSound", "reusedDominates", "reusedRequests", "reusedHalf", "reusedFrozen",
                      "gateEven", "gateSmall", "gateLive", "gateShare", "gateF", "gateFrozen", "concreteMargin",
                      "rawFrame", "preparedGuard", "preparedCost", "preparedReject",
                      "guardExit", "guardBudget", "fullGuard",
                      "markedFrame", "markedRare", "markedClocks", "markedReject", "rawCompare", "rawCost", "rawPayment", "markedFrozen",
                      "prefixSound", "prefixBad", "prefixRequests", "prefixPayment", "prefixFrozen",
                      "noDiscSound", "sharedBase", "splitFailures", "splitPayment", "splitFrozen",
                      "universalWord", "universalRate", "uniformPayment", "uniformFrozen",
                      "order_frozen", "order_rate", "order_cost", "order_verifier",
                      "frozenVerifierCases", "frozenDefs", "frozenLoop", "frozenCorrect", "frozenMiller",
                      "frozenUse", "frozenMinima", "frozenJobs", "frozenParts",
                      "checkedReplay", "checkedTiming", "frozenOdd", "unrestrictedReplay",
                      "checkedFallback", "frozenFallback", "sameVerifierExample",
                      "frozenConstant", "frozenGeneratorSlack", "frozenTeam", "frozenTwoTests",
                      "checkedStackSaving", "checkedEnvelope", "checkedBuffer"}
    assert {"BitRace.EF.verifyAt_iff_short", "BitRace.EF.verifierJob_iff_cases",
            "BitRace.EF.leaf_comparable", "BitRace.EF.verifierJob_iff_leaf_cases",
            "BitRace.EF.frozen_iff_verifier_cases",
            "BitRace.EF.Criterion.must_escape", "BitRace.EF.Criterion.must_escape_replay",
            "BitRace.EF.Criterion.visible_order", "BitRace.EF.Criterion.prime_iff_screen",
            "BitRace.EF.Criterion.OddCredit.source_profit", "BitRace.EF.Criterion.OddCredit.odd_frozen",
            "BitRace.Replay.Composite.cubic_power", "BitRace.Replay.Composite.prefix_power",
            "BitRace.EF.Criterion.MulDigit.compiled_guard", "BitRace.EF.Criterion.MulDigit.first_power",
            "BitRace.EF.Criterion.Late.family", "BitRace.EF.Criterion.Coverage.unbounded",
            "BitRace.EF.Criterion.LargeOrder.frozen", "BitRace.EF.Criterion.LargeOrder.test_iff",
            "BitRace.EF.Criterion.LargeOrder.failure_rate", "BitRace.EF.Criterion.LargeOrder.keep_gcd",
            "BitRace.EF.Criterion.Mont.redc", "BitRace.EF.Criterion.Mont.multiply",
            "BitRace.EF.Criterion.Mont.module_wired", "BitRace.EF.Criterion.Sweep.both_runs",
            "BitRace.EF.Criterion.Sweep.both_attach", "BitRace.EF.Criterion.Sweep.series",
            "BitRace.EF.Criterion.Mont.code_wired", "BitRace.EF.Criterion.Mont.power",
            "BitRace.EF.Criterion.Mont.first_chain", "BitRace.EF.Criterion.Mont.two_chains",
            "BitRace.EF.Criterion.Mont.shared_over", "BitRace.EF.Criterion.Shared.plan_spec",
            "BitRace.EF.Criterion.Shared.solve_spec", "BitRace.EF.Criterion.Shared.partial_iff",
            "BitRace.EF.Criterion.LargeOrder.prime_iff_word",
            "BitRace.D3.fixed_correct", "BitRace.D3.cm_of_bounds",
            "BitRace.D3.frozen_of_decider", "BitRace.Integration.fixedPair",
            "BitRace.Integration.frozen_of_bounds", "BitRace.exists_miller_gt_sq",
            "BitRace.millerWitness", "BitRace.Integration.millerWitnessD3",
            "BitRace.Integration.first_times", "BitRace.Integration.fixedPairABCD",
            "BitRace.Integration.frozen_iff_minima", "BitRace.Integration.frozen_of_fastDecider",
            "BitRace.Integration.miller_of_generator", "BitRace.EF.accepted_read_cost",
            "BitRace.EF.generator_io_cost", "BitRace.EF.accepted_length_lt",
            "BitRace.EF.weighted_io_lt", "BitRace.EF.success_mass_floor",
            "BitRace.EF.frozen_of_trace_jobs", "BitRace.EF.frozen_iff_jobs"} <= decls
    required = {"cut_cost", "primeReject_iff_all", "verifier_iff_all_E23",
                "frozen_of_rules", "frozen_of_E23_F123", "frozen_iff_parts",
                "replay_timing", "Tree.rejection_complete", "OddPlan.even_limit",
                "OddPlan.reuse_read", "OddPlan.frozen", "gen_success_lower",
                "replay_work_floor", "universal_mass_floor", "Tree.retry_2048",
                "Tree.credit_exact", "Tree.gap_iff", "frozen_of_half", "single_ranges",
                "TwoTests.Tests.frozen_of_cheap_miss", "example_plan", "no_full_width_generator"}
    required.update("Fallback." + name for name in (
        "Scheme.fuel", "Scheme.probability_one", "Scheme.verifier_unchanged",
        "Scheme.generator_iff_room", "Scheme.generator_iff_shorter", "Scheme.balanced_iff",
        "Scheme.generator_of_slope", "Scheme.all_parts", "Scheme.two_probes",
        "Scheme.boundary_2048", "Scheme.right_only", "Scheme.left_only", "Scheme.both",
        "Fork.resume_same", "Fork.frozen_of_one_linear_test", "Tagged.unconditional_pair"))
    missing = {"BitRace.Replay." + name for name in required} - decls
    assert not missing, missing
    more = {"StackSaving.pump", "StackSaving.no_flat", "StackSaving.post_exact",
            "StackSaving.expected_drop", "StackSaving.save_bounded", "StackSaving.strict_of_weak",
            "StackSaving.Live.extend", "StackSaving.improve_limit", "StackSaving.strict_of_weak_E",
            "StackSaving.frozen_iff_fixed_slack", "StackSaving.frozen_iff_constant",
            "StackSaving.generator_of_weak_parts", "StackSaving.frozen_of_envelopes",
            "Replay.Deferred.simulate", "Replay.Deferred.generatorCorrect",
            "Replay.Deferred.expected_identity", "Replay.Deferred.one_bit_gain",
            "Replay.Deferred.weak_to_strict", "Replay.Deferred.frozen_of_weak",
            "CM.envelope_le", "CM.envelope_eq", "Handoff.same_pair_of_affine",
            "Handoff.primeTime_of_E2", "Handoff.frozen_iff_team", "Handoff.TwoTests.F_from_E2",
            "Handoff.TwoTests.frozen_of_short"}
    more.update({"OrderSample.ratio_bound", "OrderSample.ratio_failure", "OrderSample.short_spec",
                 "OrderSample.single_profit", "OrderSample.route_fits", "OrderSample.odd_F",
                 "OrderSample.frozen", "OrderSample.E23_partner", "OrderSample.E2_shortcut",
                 "OrderSample.write_saving", "OrderSample.no_materialized_pair",
                 "WordScan.load_run", "WordScan.load_time", "WordScan.fits",
                 "WordScan.Backend.served_rare", "WordScan.Backend.rate_to_F",
                 "WordScan.Backend.deadline_iff", "WordScan.Backend.frozen"})
    more.update({"ShortOrder.tau_eighth", "ShortOrder.class_bound", "ShortOrder.miss_square",
                 "ShortOrder.exponent_room", "ShortOrder.uniform_count", "ShortOrder.rate",
                 "ShortOrder.prime_iff_short", "ShortOrder.F_from_E2", "ShortOrder.frozen"})
    more.update({"ShortOrder.order_square", "ShortOrder.tau_thirteen", "ShortOrder.maxDiv_13",
                 "ShortOrder.height_room", "ShortOrder.square_count", "ShortOrder.square_rate",
                 "ShortOrder.square_sound", "ShortOrder.partial_strip", "ShortOrder.projected_sound",
                 "ShortOrder.projected_complete", "ShortOrder.fullSplit", "ShortOrder.ready_of_large",
                 "ShortOrder.count_not_ready", "ShortOrder.prime_iff_ready", "ShortOrder.square_F",
                 "ShortOrder.square_frozen"})
    more.update("ShortOrder.Prefix." + n for n in (
        "long_enough", "force_retained", "retained_sound", "on_drop", "on_keep", "finish_iff",
        "scan_sound", "sound", "scan_complete", "complete", "requests", "seen_no_main",
        "first_drop", "high_hits", "all_lists", "pay_F", "frozen"))
    more.update({"ShortOrder.scaled_class", "ShortOrder.scaled_square", "ShortOrder.scaled_count"})
    more.update("Marked." + n for n in (
        "injective", "bits", "no_power", "no_cube", "square_fits", "no_cube_or_fifth",
        "scaled_rare", "screen_iff", "screen_pass", "block_twelve", "small_block",
        "Core.clocks", "Core.deadline_iff", "Core.rate", "Core.pay_F", "Core.frozen",
        "MontGuard.represented", "MontGuard.output_eq", "MontGuard.blocks", "MontGuard.accurate",
        "MontGuard.fits", "MontGuard.small_share", "MontGuard.run", "keep_correct", "Core.of_raw",
        "Core.raw_F"))
    more.update("Marked.MontGuard." + n for n in (
        "restored", "compare_run", "once", "last_mul", "action_step", "chain", "comparator",
        "finite", "total_eq", "circuit_share", "single_match", "blocks_order", "exit_iff",
        "execute", "complete_pass"))
    more.update("Frame." + n for n in (
        "decode_bits", "blocks", "parts", "shrink", "writer", "copy", "pack", "pack_modulus",
        "shift_walk", "update", "shift_run", "read_full", "read_last", "load_word", "turn",
        "swapped", "reader_ok", "feed_ok", "turn_ok", "resume", "load", "finite", "all_bound",
        "through", "raw_base", "rejects_exactly", "Backend.raw_F"))
    more.update({"Frame.share", "Frame.uniform_share"})
    more.update("Dispatch." + n for n in (
        "step_eq", "parity", "restore", "forward", "live", "stop", "small", "even",
        "scale_ne", "high_reaches", "Job.resume", "Job.at_gate", "Job.packed_run",
        "Job.core", "Job.of_slope", "Job.charge", "Job.no_even_prime", "Job.core_yes",
        "Job.rare", "Job.generator", "Job.frozen", "Job.of_margin", "Job.block_16384"))
    more.update({"ShortOrder.Prefix.Zero.nonzero", "ShortOrder.Prefix.Zero.check_eq",
                 "ShortOrder.Prefix.Zero.final_zero"})
    more.update("ShortOrder.Prefix.Reuse." + n for n in (
        "enlarge", "vanishes", "confirmed", "checked", "scan_sound", "sound", "complete",
        "test_budget", "jump", "twos", "half_trace", "half_prime", "dominates",
        "safe_job", "covers_job", "frozen"))
    more.update("ShortOrder.Prefix.Reuse." + n for n in (
        "memo_success", "no_paid_half", "witness", "half_write", "large_request",
        "from_chain", "from_binary", "Large.depth", "two_passes", "repeated_mont",
        "word_exists", "spent", "expensive_mass", "cheap_mass", "rare_low", "FullSteps.floor",
        "on_path", "verifier_excludes", "avoid_one", "escape"))
    more.update("Dispatch." + n for n in (
        "fixed_lower", "tax_lower", "fraction", "Job.exact_cost", "Job.spent_after",
        "Job.expensive_after", "Job.strict_escape", "Job.mean_bound", "Job.signed_saving",
        "Job.price_cap", "Job.compressed_escape", "Job.fixed_linear", "Job.verifier_cut",
        "Job.width_cut", "Job.compressed_words"))
    more.update("Dispatch.Job." + n for n in (
        "assemble", "verifier_clock", "exact_deadline", "exact_retry", "from_remaining",
        "from_exact_time", "from_exact_retry"))
    more.update("Dispatch.Job." + n for n in (
        "rate_floor", "frequency_iff", "by_frequency", "fixed_share", "assemble_frequency",
        "prime_limit", "tenth", "any_constant"))
    more.add("ShortOrder.tau_power")
    more.update("ShortOrder.Triples." + n for n in (
        "fit", "light_classes", "light_rate", "all_rate", "scaled_words", "room2048",
        "room4096", "room131072", "loose_rate", "room_any", "near_full", "good",
        "low_of_miss", "uniform_signed", "quarter", "rate_quarter", "rate_near", "safe",
        "success", "generator", "frozen", "quarter_frozen"))
    more.update("AffineBox." + n for n in (
        "minus_iff", "plus_iff", "clean_iff", "separates", "grid_bound", "sound", "checked",
        "fits", "small_product", "bound_size", "target_count", "witness", "max_divisors",
        "miss_count", "log_small", "exponent", "few", "rare", "has_certificate", "prime_iff",
        "unit_radix", "guard_count", "safe", "total_count", "success", "generator", "frozen"))
    more.update("AffineBox." + n for n in ("collision", "collision_count", "count_bound"))
    more.update("AffineBox.Cut." + n for n in (
        "flip", "initial", "advance", "beyond", "at_cut", "walk_iff", "probe_iff", "signed",
        "reject_iff", "early", "on_prime", "use_guard", "below", "prime_guard", "few_stops",
        "survives", "proper_failure", "square_sample"))
    more.update("Octant." + n for n in (
        "join", "inj", "marked_low", "view_length", "visible", "first", "resume", "price_le",
        "yes", "no", "prepend_value", "suffix", "exposes", "count", "equal_weight", "eighth",
        "leakage", "trial_bound", "pays", "room_e2", "forward", "fixed_rate"))
    more.update("Octant.Trial." + n for n in (
        "safe", "deadline", "time_prime", "price_bound", "loss", "account_guard", "box_risk",
        "box_safe", "box_hit", "paid", "generate", "prime_budget", "frozen", "box_frozen"))
    more.update("Relations." + n for n in (
        "add", "scale", "sum_rows", "consequence", "linear", "single", "annihilate",
        "order_divides", "forced", "from_basis", "from_link", "reduce", "nontrivial",
        "factor", "prime_of_links", "project", "order_exact", "congruence", "square", "cube",
        "self", "append", "diamond", "parts", "cheap_band", "cheap_levels", "pool_bound",
        "small_mem", "target_mem", "closed", "vertex_val", "vertices", "link_count", "indices",
        "has_step", "derives_two", "derives", "request_bound", "request_size", "budget",
        "main_mem", "sub_mem", "verified", "key_label", "valid_labels", "witness", "zero_mem",
        "split_unit", "descend", "propagate", "expand", "batch_prime", "pack", "batch_witness",
        "sound", "complete", "safe", "risk", "frozen"))
    more.update("Relations.Volume." + n for n in (
        "project_le", "border", "inc", "insert_bound", "positive", "initial", "terminal",
        "divides", "neighbor", "joined", "bound", "length", "exceeds", "dot", "diag_three",
        "off_bound", "det_sq", "near_int", "integer_bound", "labels", "overflow", "clock"))
    more.update("Offset." + n for n in (
        "flip", "find", "drift", "layout", "center_bounds", "directions", "Line.parameters",
        "Line.small", "Line.diff_inj", "Line.choose", "cancel", "four", "of_drift",
        "identity", "scaled", "shifted", "full_bounds", "full_pair", "realize", "both",
        "congruent", "no_common_lift", "Ratio.portion", "Ratio.reduce", "Ratio.distinguish",
        "Ratio.factor", "Ratio.prime_of_ratio", "Ratio.doubled", "large", "pair_of_composite",
        "incompatible", "full_group", "divides", "prime_of_flat", "Ratio.fixed",
        "Ratio.prime_without_factors", "checked", "label_lower", "marked_window", "criterion",
        "safe", "frozen"))
    more.update("Offset.Moment." + n for n in (
        "shift", "cross", "diagonal", "expand", "total", "local_lower", "rectangle", "trivial"))
    more.update("ShortSeeds." + n for n in (
        "binomial", "smooth_count", "generated", "power", "reversible", "invertible",
        "color_cases", "color_one", "invariant", "supported", "mean", "difference", "mix",
        "diag", "total", "smooth_member", "signal", "block_lower", "fill", "consequence",
        "divisor_prime", "recognize", "digits_bounds", "seed_size", "margin", "space", "reach",
        "units_of_rich", "proper_small", "prime", "rich_of_prime", "criterion", "lifts",
        "annihilates", "cyclic", "rich", "packet", "verified", "count", "Table.cost", "Table.sizes",
        "Table.pos_mem", "Table.end_mem", "Table.correct", "Table.index", "Table.exists_table",
        "Table.complete", "found_iff", "safe", "risk", "frozen"))
    more.update("ShortSeeds." + n for n in ("signed", "rows_lower", "cross", "moment"))
    more.update("ShortSeeds.Fiber." + n for n in (
        "step_solution", "match_unit", "permute", "cancel", "concat", "long_signed",
        "long_signal", "long_moment", "saturated", "fill_small", "local_units",
        "range_prod", "table_size", "many", "product_roots", "unequal", "structure_step",
        "prime", "digits", "smaller", "parameters", "criterion", "verified", "table",
        "found_iff", "bridge", "frozen"))
    more.update("ShortSeeds.Gap." + n for n in (
        "nonunits", "enough", "units", "count", "choose_price", "room", "size", "bound",
        "cost", "upper", "prime_of_subgroup", "prime_of_rich", "criterion", "table", "label",
        "index", "order", "root_bound", "subexponential", "contains", "graph", "checked",
        "found_iff", "bridge", "frozen"))
    more.update("ShortSeeds.Fourth." + n for n in (
        "transfer", "triple", "double", "criterion", "product", "includes", "global_order", "high",
        "Scale.digit_control", "Scale.slot_range", "Scale.scale_fit", "Scale.coverage", "Scale.high",
        "common", "local_witness", "global_certificate", "combine", "by_graph", "by_table", "small",
        "available", "rows", "found_iff", "bridge", "frozen"))
    more.update("ShortSeeds.Column." + n for n in (
        "row_value", "same_column", "identity", "read_column", "generates", "survives",
        "full_factor", "project_value", "force", "global_size", "sound", "safe", "frozen"))
    more.update("ShortSeeds.Coordinates." + n for n in (
        "at_basis", "full", "containment", "kernel", "coordinates", "force", "verify", "sound"))
    more.update("ShortSeeds.Shared." + n for n in (
        "count", "bound", "terminal", "projected", "prime_slot", "split", "two", "decode",
        "checked", "uniform", "available", "equivalence", "primes", "small_log", "count_bound",
        "seed_count", "indices_distinct", "expensive", "found_iff", "bridge", "frozen"))
    more.update("ShortSeeds.Atoms." + n for n in (
        "count", "primes", "excludes", "subset_of_equal", "recover", "info", "scale", "unique",
        "mul", "ratio", "clear", "injects", "high", "prime", "sufficient", "available", "chosen",
        "supports", "combined", "checked", "Plan.read", "Plan.support", "Plan.common", "Plan.sound",
        "plan", "exactness", "bridge", "frozen"))
    more.update("ShortSeeds.Atoms.Thin." + n for n in (
        "Ends.prune", "Ends.edges", "root", "fresh", "lengthen", "factors", "move",
        "Ends.no_extra", "Ends.reaches", "Ends.grow", "Ends.sparse", "room", "count", "pairs"))
    more.update("Brief." + n for n in (
        "short_raw", "exit_power", "only_one", "one_live", "ready", "half", "price", "paid",
        "one", "fits", "marks", "budget", "due", "generator", "frozen", "using_atoms",
        "tiny_words", "short_length", "multiplicity", "risk", "grid_frozen", "Fraction.room",
        "Fraction.due", "Fraction.tenth", "Fraction.frozen"))
    more.update("Focus." + n for n in (
        "Engine.Timed.paid_valid", "Engine.Timed.assemble", "Engine.Timed.frozen", "Engine.Timed.rate",
        "Engine.Timed.iff_due", "Engine.Timed.bound", "Sample.observed", "Sample.schedule",
        "Sample.frozen", "Sample.at_boundary", "Sample.boundary_gen", "Sample.saved",
        "Sample.fee_closed", "Sample.rent", "Sample.fits", "Sample.lengths", "Sample.logarithm"))
    more.update("ClassBox." + name for name in (
        "bound", "room", "width_exact", "scale", "span", "more", "pick", "distinct",
        "degree", "small", "available", "offset", "Ticket.vanish", "Ticket.low", "Ticket.root",
        "locate", "window", "assemble", "SetUp.quota", "SetUp.cover", "SetUp.prime", "of_prime",
        "at_step", "drops", "Side.tracks", "Tracks.side", "Steady.tracks", "Steady.out",
        "real_at", "few", "strict", "descends", "total", "on_gap", "enclose", "Fence.hit",
        "swept", "Sheet.sound", "Sheet.make", "Sheet.samples", "Sheet.roots", "Sheet.size",
        "fourth", "first", "large", "coefficient", "position", "closed", "linear",
        "complete", "sound", "exactness", "frozen"))
    more.update("DigitClass." + name for name in (
        "closer", "packet", "near", "State.move", "State.done", "State.paid", "computes",
        "decompose", "factors", "Digits.tight", "exact_lift", "bounds", "branch",
        "quad_deg", "cube_deg", "flat", "cut", "cases_three", "marks_bound", "compact",
        "Band.hit", "counts", "Sweep.no", "Check.prime", "for_prime", "exists_check",
        "Check.points", "short", "eight", "ceiling", "room_of_gate", "layout", "strong",
        "eligible", "complete", "sound", "exactness", "frozen"))
    more.update("DigitClass.Lifting.Poly3." + name for name in (
        "change", "change_slope", "closer", "keep", "Good.next", "Good.climb_all", "power",
        "enough", "recover", "start", "Sift.test", "clear_prime", "identity", "divides",
        "triple", "repeated", "avoid", "prime_modulus", "inverse", "simple", "reduction_live",
        "reduction_degree", "short_list", "base_bound", "single_root", "Flat.test", "Accept.test",
        "prime", "content", "intact", "same", "earliest", "each", "add_width", "Level.amount",
        "Fast.passes", "fast_prime", "fast_empty"))
    more.update("DigitClass.Lifting." + name for name in (
        "quadratic_eval", "cubic_eval", "regular", "discard", "Test.prime", "make", "Check.prime",
        "minimal", "direct", "complete", "sound", "exactness", "frozen"))
    more.update("LocalNorm." + name for name in (
        "line_map", "eval_line", "spread", "at_zero", "simple_at", "alone", "stable",
        "restrict_to", "force_order", "local_order", "common", "affine_value", "lattice",
        "right_pair", "affine_exists", "Family.uniform", "small_family", "sound",
        "complete", "exactness", "frozen"))
    more.update("LocalNorm.Short." + name for name in (
        "get", "inj", "degree", "vanishes", "drop_coeff", "drop_deg", "frac_small", "mass_le",
        "product_bound", "small_rest", "rational_deg", "coprime", "degree_cap", "bezout", "outside",
        "mix_eval", "pick", "mix_height", "mix_degree", "rest_degree", "right_value", "isolate",
        "row_value", "live_zero", "proper_prime", "proper_nonzero", "sum_prod", "cost",
        "screen_degree", "wrap_degree", "wrap_mass", "wrap_eq", "avoid_one", "apart", "triple",
        "low_remainder", "degree_remainder", "agrees", "uniform", "fits", "size", "available",
        "on_circle", "at_origin", "upper", "nonzero", "needed", "bounded", "complete", "sound",
        "exactness", "frozen"))
    more.update("LocalNorm.Halve." + name for name in (
        "times", "two_values", "cyclo", "member", "start", "halves", "joined", "unroll",
        "eval_parts", "at_mod", "reduced", "double", "total_rest", "preserves", "exit",
        "capacity", "point_read", "init_correct", "correct", "iff_pass", "force", "portion",
        "many", "plus", "negative", "minus", "term", "scaled", "shifted", "multiplied",
        "partition", "term_mod", "modulo", "reduce_bound", "times_X", "sq_size", "first_bound",
        "mixed", "step_bound", "entry", "Fits.next", "one_slot", "Fits.each", "Fits.stage_bound",
        "bits_at", "total_bits", "depth_order", "native", "test_iff", "checked_iff", "same",
        "sound", "exactness", "frozen"))
    more.update("PowerClass." + name for name in (
        "unit_period", "live", "primitive", "different", "all_roots", "contained", "stable",
        "Pass.constrain", "reduced_power", "available", "universal", "periodic", "returns",
        "merge_period", "link", "assemble", "Local.sound", "align", "combine", "Plan.sound",
        "exclude", "clear", "exact_plan", "direct", "plus", "distribute", "cover", "attach",
        "family", "low", "linear", "supply", "small", "no_overlap", "cycle", "equivalent",
        "Pass.short", "permuted", "sound", "exactness", "frozen"))
    more.update("Centred." + name for name in (
        "abs_diff", "signed", "extract", "Split.tight", "transformed", "regular", "Filter.block",
        "pass", "approximate", "integral", "close", "two", "zero_root", "branch_root",
        "regular_cubic", "Work.block", "prime", "done", "sign_power", "usable", "from_plan",
        "large", "balance", "room", "sound", "on_plan", "complete", "exactness", "frozen"))
    more.update("PowerClass.Scalar." + name for name in (
        "injective", "length", "step_in", "inside", "here", "shared", "evaluate", "eq_test",
        "decompose", "at_most", "right_count", "cast_one", "fixed", "orbit_zero", "isolate",
        "constrain", "degree", "bound", "holds", "separates", "integer_value", "certify",
        "exists_root", "size_bound", "ready", "Entry.sound", "collect", "align", "combine",
        "Shape.force", "Shape.base_erase", "Shape.change", "sound", "found", "allowance",
        "lose", "loss", "loss_bound", "frozen", "solve"))
    more.update("PowerClass.Scalar." + name for name in (
        "one_class", "single", "product", "quotient_monic", "quotient_degree", "unique_root",
        "rational", "integral", "exists_resolvent", "translated", "Resolvent.translated",
        "first_power", "unit", "term_eq", "unit_eq", "constant", "accept_of_simple",
        "simple_of_accept", "same_poly", "exact_degree", "low_degree", "one_when_full",
        "mapped_form", "Reduced.toAccept", "reduced_of_prime", "reduced_iff", "backwards",
        "partial_sum", "logarithmic", "newton", "back_coeff", "traces", "narrow", "update",
        "moment_value", "count_price", "series", "weighted", "values_exact", "starts",
        "mod_step", "Table.exact", "prime_slots", "recovered", "check_eval", "eval_test",
        "Test.passes", "from_prime", "threshold_small", "before", "get", "spin_small",
        "cycle_eq", "spin_eq", "push_short", "push_eq", "sweep_size", "running", "next_row",
        "counts", "push_value"))
    more.update("PowerClass.Scalar.Triangular." + name for name in (
        "leaf_old", "bridge_old", "sub", "keep", "previous", "sound", "available",
        "inject", "scaled_loss", "good", "frozen", "solve"))
    more.update("PowerClass.Scalar.Transfer." + name for name in (
        "division", "at_self", "cast", "selected", "all", "mapped_traces", "trace_eval",
        "mark", "mask", "weighted_trace", "divisor_unit", "read_eq", "projected",
        "request_value", "transport", "bulk", "same_value", "obtain_all", "equals_source",
        "dot_eq", "cached", "all_requests", "frozen"))
    more.update("PowerClass.Sign." + name for name in (
        "square", "allowed", "make", "reciprocity", "Supports.agree", "not_negative",
        "receipt", "power_sign", "same_parity", "Half.cut", "Half.available",
        "Match.available", "compatible", "merge", "cheap", "order_test", "full_negative",
        "source", "half_test", "both", "Graph.restrict", "Graph.half_exists", "Graph.two_full",
        "sound", "supply", "frozen", "solve"))
    more.update("PowerClass.Sign." + name for name in (
        "LocalSquare.of_norm", "LocalSquare.not_neg", "LocalSquare.mul", "LocalSquare.one",
        "LocalSquare.prod", "LocalSquare.cancel", "Claims.gives", "shared", "Rows.Valid.odds",
        "Rows.Valid.units", "Rows.Valid.observed", "Rows.Valid.read", "Rows.Valid.separate",
        "Rows.Valid.full", "Rows.Valid.restrict", "Rows.Valid.stock", "Rows.Valid.available",
        "Request.agree", "Request.join", "Network.sound", "Bank.sound", "Bank.previous",
        "Bank.one_table", "Bank.supply", "Bank.frozen", "Bank.solve"))
    more.update("PowerClass.Lower." + name for name in (
        "count", "index_eq", "index_pos", "basic", "extend",
        "overlap", "scalar_join", "shape", "centred", "end_large",
        "growth", "large_count", "expensive", "nonnegative", "rows",
        "agree", "connect", "graph", "network", "sign_period",
        "enumeration", "barrier", "signs", "cleanup", "bit_limit",
        "sign_bits", "visit_cost", "no_retry", "no_due", "floor",
        "boundary", "gate", "escape"))
    more.update("PowerClass.Shift." + name for name in (
        "fold", "same", "evaluation", "Valid.point", "Valid.keep", "Valid.zeros",
        "alive", "Valid.ban", "Valid.sound", "narrow", "remainder", "reduce",
        "zero_of_points", "dvd_of_points", "eq_of_points", "picker", "supply",
        "same_cycle", "taps", "unit_orbit", "lift", "shifts", "any_units",
        "prime_mod", "only_one", "Wiring.align", "Wiring.combine", "Wiring.force",
        "Wiring.plug", "Wiring.finish", "Entry.sound", "sound", "collect",
        "ready", "exactness", "all_prime", "fixed_rate", "solve"))
    more.update("PowerClass.Shift.Short." + name for name in (
        "degree", "get", "slot_mul", "vanish", "invariant", "shift",
        "keep", "as_nat", "linear", "meet", "paired", "volume",
        "width", "jump_size", "jump_order", "gap", "auxiliary", "full",
        "third", "two_thirds", "size", "projects", "cover", "Slim.make",
        "binary", "half", "general", "Slim.open_packet"))
    more.update("PowerClass.Shift.Packed." + name for name in (
        "reindex", "wrap", "add", "multiply", "bound", "of_slot",
        "short_pol", "readback", "wrap_mul", "modulo", "quotient", "zero_iff",
        "check", "spread", "permutes", "start", "step", "fits",
        "strict", "drop", "select", "labelled", "small", "unpack",
        "precise", "recover", "correct", "compare", "range_ok", "count_min",
        "exact", "necessary", "step_mono", "border", "too_wide", "no_due",
        "same_mass", "block", "Checked.valid", "Checked.sound", "balance", "max_entry",
        "encoded", "unbiased", "space", "assemble", "packed", "full_power",
        "broad"))
    more.update("PowerClass.Shift.Cyclic." + name for name in (
        "codec", "length_strip", "push_digit", "push_mark", "sum_step", "send_step",
        "cell_spec", "ones_step", "pass", "scanned", "chop", "roll",
        "turn", "positive", "close", "proceed", "price", "collapsed",
        "after_mark", "bounded", "following", "agrees", "end_test", "advance_value",
        "drive", "complement", "check", "wrapped", "first", "savings"))
    more.update("Focus.Scout." + name for name in (
        "first_run", "run_frame", "run_core", "missed", "short", "spared",
        "keeps", "base", "safe", "quality", "due", "book",
        "frozen", "live_time", "stopped", "transfer", "charged", "guarded",
        "shift", "FilterSize.of_small", "FilterSize.merge", "FilterSize.skip", "sieve_iff", "rejects",
        "hit_cost", "short_time"))
    more.update("Focus." + name for name in (
        "Ledger.rare", "Ledger.bound", "Ledger.valid", "Ledger.frozen", "Ledger.transfer", "Ledger.usable",
        "Ledger.assemble", "Sample.Source.book"))
    more.update("Frame.Watch." + name for name in (
        "read_fold", "extract", "combined", "price", "linear", "fixed"))
    more.update("PowerClass.Shift.Cyclic.Output." + name for name in (
        "normalize", "high", "rotated", "carry_step", "cleaned", "joined",
        "resume", "sweep", "zero_mark", "loop", "finite", "clock",
        "add_product", "fit", "convolve", "prices"))
    more.update("PowerClass.Shift.Packed.LocalTest." + name for name in (
        "mass", "fixed", "anchor", "cap", "halfBound", "lift",
        "choice_iff", "unique", "determined", "exact_iff", "line", "one",
        "tail", "verdict", "compare_slots", "low", "criterion", "full",
        "example_cost"))
    more.update("Replay.Composite.Ternary." + name for name in (
        "one", "restriction", "necessary", "split", "short", "tick_eq",
        "thin_size", "reduce_info", "reduce_marks", "block", "traverse", "travel",
        "fields", "header", "erase_reduce", "clean_size", "parse", "leading",
        "binary", "rows_eq", "rep_eq", "low_odd", "exp_le", "unique_raw",
        "exact_odd", "safe", "exact_failed", "count_eq", "small_tag", "carries",
        "verdict", "path_exists", "exact_test", "loop_connected", "continue_loop", "drive",
        "entering", "load_tail", "load", "leaving", "restore_tail", "wrap_finite",
        "wrapped", "room", "expands", "triple_odd", "triple_size", "triple_comp",
        "lift_three", "fixed_gaps", "Changing.large", "Changing.sum", "Changing.growth", "Changing.base_lift",
        "Changing.product", "Changing.once", "Changing.total", "Changing.raw_eq", "Changing.high", "Changing.not_power",
        "Changing.caught", "Changing.edge", "Changing.unbounded", "scale", "large_samples", "measured",
        "keep", "add_bit", "counted", "loaded", "reading", "odd_input",
        "bypass", "route", "install", "finite_front", "accept_ticks", "pass",
        "prime_word", "full_budget", "rejects", "transfer", "prime_credit", "frozen_hit",
        "family", "skip", "moving_family", "fixed_family", "maximum", "edge_bypass"))
    more.update("Replay.Composite.Ternary.Coin." + name for name in (
        "keeps", "bits", "word", "right", "time", "upper",
        "money", "toll", "budget", "profit", "ordinary_price", "length",
        "sound", "win", "cost_prime", "stopped", "paid", "handle",
        "close", "solve", "size_pair", "odd_hit", "reachable"))
    more.update("PowerClass.Degree." + name for name in (
        "divisor", "projection", "force", "local_degree", "portion", "count",
        "any_degree", "valid_index", "balanced", "Piece.sound", "supply", "middle",
        "exact_product", "ones", "read_cyc", "equal", "room", "decode",
        "by_product", "issue", "Collection.sound", "zero_test", "Entry.sound", "sound",
        "all_small", "exactness", "solve"))
    more.update("PowerClass.Degree.Projective." + name for name in (
        "volume", "collide", "shrink", "scale", "scale_monic", "project",
        "sound", "Short.encode", "offset", "flat", "constant", "criterion",
        "conclude", "targets", "rescale", "pair", "saving", "headroom",
        "bound", "fits_packed", "exact", "machine", "data", "price13",
        "selected", "price17"))
    more.update("PowerClass.Degree.Projective.Cancel." + name for name in (
        "digit", "next", "expansion", "fits", "two", "criterion",
        "reduced", "mask", "expanded", "zipped", "flipped", "dual",
        "parallel", "finish", "advance", "each", "final", "connected",
        "enter", "run", "finite", "compare", "range", "distances",
        "place", "charge13", "slots", "flag_price"))
    more.update("PowerClass.Parallel." + name for name in (
        "available", "length", "carry_bound", "split_sum", "read", "mark",
        "mark_in", "arithmetic", "exact_cell", "pass", "update", "unit_step",
        "result", "begin_rows", "finite", "links", "tail", "multiply",
        "read_put", "transformed", "arrangement", "move", "prepare", "small_price",
        "twice", "slot", "each", "swap1", "swap2", "projection",
        "len", "simulation", "mark_end", "count", "joined", "nextRuns",
        "reduceAll", "viewed", "atRest", "verdict", "testAll", "finiteState",
        "clock", "run", "projective", "prices", "accepted"))
    missing_extra = {"BitRace." + n for n in more} - decls
    assert not missing_extra, missing_extra
    assert {"BitRace.Replay.Composite.LastGcd.family",
            "BitRace.Replay.Composite.ShortWord.Prefix.rescued",
            "BitRace.Replay.Composite.Alternating.catches",
            "BitRace.Replay.Composite.ShortWord.together_high",
            "BitRace.Replay.Composite.exact_e3",
            "BitRace.Replay.Composite.Dyadic.no_witness",
            "BitRace.Replay.Composite.Radix.Pre.budget"} <= decls
    joint = {
        "BitRace.ShortOrder.Prefix.Zero.check_eq",
        "BitRace.ShortOrder.Prefix.Shift.shifted",
        "BitRace.ShortOrder.Prefix.Shift.product",
        "BitRace.ShortOrder.Prefix.Shift.boot_complete",
        "BitRace.ShortOrder.Prefix.Shift.Good.duplicate",
        "BitRace.ShortOrder.Prefix.Shift.sound",
        "BitRace.ShortOrder.Prefix.Shift.complete",
        "BitRace.ShortOrder.Triples.mean",
        "BitRace.ShortOrder.Triples.rare_heavy",
        "BitRace.ShortOrder.Triples.Light.cube",
        "BitRace.ShortOrder.tau_tenth",
        "BitRace.EF.Criterion.Single.Select.fixed",
        "BitRace.EF.Criterion.Single.Select.hybrid_iff",
        "BitRace.PlusTrace.Route.all_iff",
        "BitRace.PlusTrace.Route.Backend.frozen",
        "BitRace.Replay.Mirror.mod_table",
        "BitRace.Replay.Mirror.choose_neg",
        "BitRace.Replay.Mirror.exact_branch",
        "BitRace.Replay.Mirror.both_iff",
        "BitRace.Replay.Mirror.both_eq",
        "BitRace.Replay.Mirror.route",
        "BitRace.Replay.Mirror.Monitor.runs",
        "BitRace.Replay.Mirror.dispatch",
        "BitRace.Replay.Mirror.execute",
        "BitRace.Replay.Mirror.Backend.frozen",
        "BitRace.Replay.Mirror.Backend.charge",
        "BitRace.Replay.Mirror.Backend.shortcut",
        "BitRace.Replay.Mirror.Backend.no_E2",
        "BitRace.Replay.Composite.CountGap.swapped",
        "BitRace.Replay.Composite.CountGap.count",
        "BitRace.Replay.Composite.CountGap.recover",
        "BitRace.Replay.Composite.CountGap.sound",
        "BitRace.Replay.Composite.CountGap.catches",
        "BitRace.Replay.Composite.CountGap.scans",
        "BitRace.Replay.Composite.CountGap.pass",
        "BitRace.Replay.Composite.CountGap.automatic",
        "BitRace.Replay.Composite.CountGap.charged",
        "BitRace.Replay.Composite.CountGap.short",
        "BitRace.Replay.Composite.CountGap.safe",
        "BitRace.Replay.Composite.CountGap.clock",
        "BitRace.Replay.Composite.CountGap.reject_all",
        "BitRace.Replay.Composite.CountGap.prime_credit",
        "BitRace.Replay.Composite.CountGap.rescued",
        "BitRace.EF.Criterion.Single.Storage.crosses",
        "BitRace.EF.Criterion.Single.Storage.binary",
        "BitRace.EF.Criterion.Single.Storage.vector",
        "BitRace.EF.Criterion.Single.Storage.neighboring",
        "BitRace.EF.Criterion.Single.Storage.signed_quarter",
        "BitRace.EF.Criterion.Single.Storage.any_signed",
        "BitRace.EF.Criterion.Single.Storage.dictionary",
        "BitRace.EF.Criterion.Single.Storage.local_code",
        "BitRace.ShortOrder.Prefix.sound",
        "BitRace.ShortOrder.Prefix.complete",
        "BitRace.ShortOrder.Prefix.long_request",
        "BitRace.ShortOrder.Prefix.Memo.refines",
        "BitRace.ShortOrder.Prefix.Memo.all_distinct",
        "BitRace.ShortOrder.Prefix.Memo.long_request",
        "BitRace.ShortOrder.Prefix.PaidPower.steps",
        "BitRace.ShortOrder.Prefix.PaidPower.mont",
        "BitRace.ShortOrder.Prefix.PaidPower.write",
        "BitRace.ShortOrder.Prefix.PaidPower.roundtrip",
        "BitRace.ShortOrder.Prefix.rejected_extension",
        "BitRace.ShortOrder.Prefix.no_E2",
        "BitRace.Replay.Composite.GapCheck.sound",
        "BitRace.Replay.Composite.GapCheck.catches",
        "BitRace.Replay.Composite.GapCheck.pass",
        "BitRace.Replay.Composite.GapCheck.automatic",
        "BitRace.Replay.Composite.GapCheck.safe",
        "BitRace.Replay.Composite.GapCheck.clock",
        "BitRace.Replay.Composite.GapCheck.reject",
        "BitRace.Replay.Composite.GapCheck.prime_credit",
        "BitRace.Replay.Composite.GapCheck.rescued",
        "BitRace.EF.Criterion.Single.no_trial",
        "BitRace.EF.Criterion.Single.criterion",
        "BitRace.EF.Criterion.Single.reduced_iff",
        "BitRace.EF.Criterion.Single.Hexagon.meet",
        "BitRace.EF.Criterion.Smooth.other",
        "BitRace.EF.Criterion.Smooth.capacity",
        "BitRace.EF.Criterion.Single.scan_only",
        "BitRace.EF.Criterion.Single.one_row",
        "BitRace.EF.Criterion.Single.permit_iff",
        "BitRace.EF.Criterion.Single.log_cost",
        "BitRace.EF.Criterion.Single.factored_iff",
        "BitRace.EF.Criterion.Single.decidePrime_iff",
        "BitRace.Replay.Composite.SquareTest.clock",
        "BitRace.Replay.Composite.SquareTest.reject",
        "BitRace.Replay.Composite.SquareTest.exact",
        "BitRace.Replay.Composite.SquareTest.prime_credit",
        "BitRace.EF.Criterion.Shared.lift_good",
        "BitRace.EF.Criterion.Shared.climb_good",
        "BitRace.EF.Criterion.Shared.Cluster.checkBatch_spec",
        "BitRace.EF.Criterion.Shared.Cluster.descend_cost",
        "BitRace.EF.Criterion.DivisorBound.tau_bits",
        "BitRace.EF.Criterion.DivisorBound.uniform",
        "BitRace.EF.Criterion.LargeOrder.Slim.failure_rate",
        "BitRace.EF.Criterion.Tuples.rate_words",
        "BitRace.WordScan.Backend.scaled_rate",
        "BitRace.WordScan.Backend.narrow_frozen",
        "BitRace.Handoff.frozen_of_E2_E3_F",
        "BitRace.WordScan.Backend.probe",
        "BitRace.Replay.Composite.Spaced.oct_power",
        "BitRace.Replay.Composite.Spaced.double",
        "BitRace.Replay.Composite.Spaced.even_index",
        "BitRace.Replay.Composite.Spaced.auto_factor",
        "BitRace.Replay.Composite.Spaced.odd_select",
        "BitRace.Replay.Composite.Spaced.odd_miss",
        "BitRace.Replay.Composite.Spaced.odd_image",
        "BitRace.Replay.Composite.Spaced.odd_span",
        "BitRace.Replay.Composite.Spaced.odd_word",
        "BitRace.Replay.Composite.Spaced.bookend_family",
        "BitRace.Replay.Composite.ShortWord.Bookend.parts",
        "BitRace.Replay.Composite.ShortWord.Bookend.unique",
        "BitRace.Replay.Composite.ShortWord.Bookend.split",
        "BitRace.Replay.Composite.ShortWord.Bookend.inject",
        "BitRace.Replay.Composite.ShortWord.Bookend.range",
        "BitRace.Replay.Composite.ShortWord.Bookend.avoids",
        "BitRace.Replay.Composite.Spaced.geom",
        "BitRace.Replay.Composite.Spaced.bounds",
        "BitRace.Replay.Composite.Spaced.size_eq",
        "BitRace.Replay.Composite.Spaced.composite_base",
        "BitRace.Replay.Composite.Spaced.composite",
        "BitRace.Replay.Composite.Spaced.cancel",
        "BitRace.Replay.Composite.Spaced.choose",
        "BitRace.Replay.Composite.Spaced.prime_dvd",
        "BitRace.Replay.Composite.Spaced.base_order",
        "BitRace.Replay.Composite.Spaced.exact_order",
        "BitRace.Replay.Composite.Spaced.width_residue",
        "BitRace.Replay.Composite.Spaced.word",
        "BitRace.Replay.Composite.Spaced.negative_miss",
        "BitRace.Replay.Composite.Spaced.misses",
        "BitRace.Replay.Composite.Spaced.family",
        "BitRace.Replay.Composite.ShortWord.Monotone.lifted",
        "BitRace.Replay.Composite.ShortWord.Monotone.runs",
        "BitRace.Replay.Composite.ShortWord.Monotone.ones_reject",
        "BitRace.Replay.Composite.ShortWord.Monotone.reject",
        "BitRace.Replay.Composite.ShortWord.Monotone.length",
        "BitRace.Replay.Composite.ShortWord.Monotone.top",
        "BitRace.Replay.Composite.ShortWord.Monotone.power",
        "BitRace.Replay.Composite.ShortWord.Monotone.guarded",
        "BitRace.Replay.Composite.ShortWord.Monotone.fast",
        "BitRace.Replay.Composite.ShortWord.Monotone.right_credit",
        "BitRace.Replay.Composite.ShortWord.Monotone.exact_credit",
        "BitRace.Replay.Composite.ShortWord.Monotone.exact_mass",
        "BitRace.Replay.Composite.ShortWord.Monotone.mass_bounds",
        "BitRace.Replay.Composite.ShortWord.Monotone.loss",
        "BitRace.Replay.Composite.ShortWord.Monotone.sharp",
        "BitRace.Replay.Composite.ShortWord.Monotone.credit_cap",
        "BitRace.Replay.Composite.ShortWord.Monotone.priced",
        "BitRace.Replay.Composite.ShortWord.Monotone.transfer",
        "BitRace.Replay.Composite.ShortWord.Monotone.pays",
        "BitRace.Replay.Composite.Spaced.high_ones",
        "BitRace.Replay.Composite.Spaced.near",
        "BitRace.Replay.Composite.Spaced.close",
        "BitRace.Replay.Composite.Spaced.separate",
        "BitRace.Replay.Composite.Spaced.span",
        "BitRace.Replay.Composite.Spaced.pick",
        "BitRace.Replay.Composite.Spaced.six_eq",
        "BitRace.Replay.Composite.Spaced.select",
        "BitRace.Replay.Composite.Spaced.six_power",
        "BitRace.Replay.Composite.Spaced.through",
        "BitRace.Replay.Composite.ShortWord.Monotone.ones_take",
        "BitRace.Replay.Composite.ShortWord.Monotone.live",
        "BitRace.Replay.Composite.ShortWord.Monotone.take",
        "BitRace.Replay.Composite.ShortWord.Monotone.whole",
        "BitRace.Replay.Composite.ShortWord.Monotone.short_ones",
        "BitRace.Replay.Composite.ShortWord.Monotone.short",
    }
    assert not (joint - decls), joint - decls
    assert uses <= {"propext", "Classical.choice", "Quot.sound"}, uses
    print(len(names), len(decls), len(checks), sorted(uses))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复验需要启用 Python 断言")
    if len(sys.argv) == 2:
        prepare()
    else:
        check(sys.argv[2])
