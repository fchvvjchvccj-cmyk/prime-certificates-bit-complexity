"""核对一位双栈机的冻结接口、首次停机和公理依赖。"""
from pathlib import Path
import hashlib
import re
import sys

# 以原题文字的 SHA-256 为基准，避免复验依赖私人目录或在线题库。
mod = "Conjectures.PrimeCertificates.FasterUniformBitRace"
base = Path("lean", *mod.split("."))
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
    names = []
    for stem in ("FirstHalt", "OneBitCorrectness", "OneBitMachines", "ExactSimulation",
                 "SkipElimination", "OneBitPair"):
        path = base / (stem + ".lean")
        ns = {"FirstHalt": "BitRace.", "OneBitCorrectness": "BitRace.OneBit."}
        prefix = ns.get(path.stem, "BitRace.Machines.")
        found = re.findall(
            r"^(?:@\[simp\] )?(?:noncomputable )?(?:abbrev|def|theorem|inductive) ([\w.]+)",
            path.read_text(encoding="utf-8"), re.M)
        names.extend(prefix + name for name in found)
        print(path.stem, len(found))

    head = statement.split("    let edges :=", 1)[0]
    types, run = head.split("    let run :=", 1)
    loop = run.split("      let loop := ", 1)[1].split("      loop 0 ", 1)[0]
    before_race = statement.split("      ∀ b ≥ b₀,", 1)[0].rstrip()
    assert before_race.endswith("∧")
    # 删去竞速子句后仅余四个未用的局部名字，保留定义并标明未用。
    for name in ("path", "bill", "miller", "G"):
        before_race = before_race.replace("let " + name + " :=", "let _" + name + " :=")
    body = f"""import {mod}.OneBitPair

theorem frozenTypes : ({types}    Bits = UniformPair.Bits ∧ Code = UniformPair.Code) :=
  ⟨rfl, rfl⟩

theorem frozenLoop : ({types}    ∀ (k : ℕ) (P : Code k) (coins : Bool) (t : ℕ),
      let loop := {loop}      loop = UniformPair.loop P coins t) := by
  intros
  rfl

theorem frozenRun : ({head}    run = UniformPair.run) := rfl

theorem frozenInterface : ({head}    ∃ (k h : ℕ) (gen : Code k) (ver : Code h)
      (tg : ℕ → ℕ) (tv : ℕ → Bits → ℕ),
      (∀ n, run k gen true n [] (tg n) = some (decide n.Prime, [false])) ∧
      (∀ n c, run h ver false n c (tv n c) =
        some ((if c = [false] then decide n.Prime else false), [])) ∧
      (∀ n c, c ≠ [false] → tv n c ≤ 3)) := BitRace.Machines.one_bit_machines

theorem frozenCorrect : ({before_race[:-1]}) := by
  obtain ⟨k, gen, ver, cost, _, _, _, _, hc, _⟩ := BitRace.Machines.polynomial_correct
  exact ⟨k, k, gen, ver, 65, BitRace.OneBit.Z, BitRace.OneBit.out, fun n _ => cost n + 1,
    BitRace.OneBit.ans, fun n => BitRace.Machines.verifyTime (cost n), hc 65 le_rfl⟩

"""
    names += ["frozenTypes", "frozenLoop", "frozenRun", "frozenInterface", "frozenCorrect"]
    assert len(names) == len(set(names))
    (out / "Audit.lean").write_text(body + "".join("#print axioms " + n + "\n" for n in names))
    (out / "names").write_text("\n".join(names) + "\n")


def check(log):
    names = (out / "names").read_text().splitlines()
    lines = Path(log).read_text().splitlines()
    assert len(lines) == len(names), (len(lines), len(names))
    used = set()
    for line, name in zip(lines, names):
        assert line.startswith("'" + name + "' "), line
        if line.endswith("does not depend on any axioms"):
            continue
        m = re.search(r"depends on axioms: \[(.*)\]$", line)
        assert m, line
        used.update(m.group(1).split(", "))
    assert used <= {"propext", "Classical.choice", "Quot.sound"}, used
    print(len(names), sorted(used))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复验需要启用 Python 断言")
    if len(sys.argv) == 2:
        prepare()
    else:
        check(sys.argv[2])
