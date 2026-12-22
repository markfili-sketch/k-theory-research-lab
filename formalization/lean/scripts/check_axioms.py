"""Check the output of `lake env lean KTheoryLab/AxiomCheck.lean`.

Fails (non-zero exit) if the log is empty, if a declaration in EXPECTED is
missing or duplicated, if an unexpected declaration appears, or if any
declaration depends on an axiom outside ALLOWED (e.g. `sorryAx`).
Format parsed: Lean 4.37.1 `#print axioms` output.

Usage: python3 scripts/check_axioms.py axioms.txt
"""
from pathlib import Path
import re
import sys

EXPECTED = {
    "KTheoryLab.grothendieckEquivIntOfEquivNat",
    "KTheoryLab.grothendieckEquivIntOfEquivNat_gen",
    "KTheoryLab.grothendieckNatEquivInt",
    "KTheoryLab.K0.equivInt",
    "KTheoryLab.K0.equivInt_cls",
    "KTheoryLab.K0.equivInt_regular",
    "KTheoryLab.grProdEquiv",
    "KTheoryLab.grProdEquiv_of",
    "KTheoryLab.V.prodEquiv",
    "KTheoryLab.K0.prodEquiv",
    "KTheoryLab.K0.prodEquiv_cls",
    "KTheoryLab.K0.prodEquiv_regular",
    "KTheoryLab.K0.prodEquiv_fstSummand",
    "KTheoryLab.K0.prodEquiv_sndSummand",
    "KTheoryLab.K0.prodEquivIntInt",
    "KTheoryLab.K0.prodEquivIntInt_regular",
    "KTheoryLab.K0.prodEquivIntInt_fstSummand",
    "KTheoryLab.K0.prodEquivIntInt_sndSummand",
    "KTheoryLab.V.matrixEquiv",
    "KTheoryLab.K0.matrixEquiv",
    "KTheoryLab.K0.matrixEquiv_col",
    "KTheoryLab.K0.matrixEquiv_regular",
    "KTheoryLab.K0.matrixEquiv_column",
    "KTheoryLab.K0.matrixEquivInt_regular",
    "KTheoryLab.K0.matrixEquivInt_column",
    "KTheoryLab.thetaFM2",
    "KTheoryLab.thetaFM2_fstSummand",
    "KTheoryLab.thetaFM2_column",
    "KTheoryLab.thetaFM2_regular",
    "KTheoryLab.regular_eq_FM2",
    "KTheoryLab.K0.baseChange",
    "KTheoryLab.K0.baseChange_cls",
    "KTheoryLab.K0.baseChange_regular",
    "KTheoryLab.K0.cls_pow",
    "KTheoryLab.matTensorEquiv",
    "KTheoryLab.K0.matrixEquiv_baseChange",
    "KTheoryLab.K0.equivIntLocal",
    "KTheoryLab.K0.equivIntLocal_cls",
    "KTheoryLab.K0.equivIntLocal_regular",
    "KTheoryLab.thetaFM2_cone",
    "KTheoryLab.K0.equivIntOfFree",
    "KTheoryLab.K0.equivIntPID",
    "KTheoryLab.K0.equivIntPID_cls",
    "KTheoryLab.K0.equivIntPID_regular",
    "KTheoryLab.K0.equivInt_Z_regular",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(
    r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def check(log: str) -> str:
    if not log.strip():
        raise SystemExit("empty axiom log")
    seen = set()
    for match in PATTERN.finditer(log):
        name, raw = match.groups()
        if name in seen:
            raise SystemExit(f"duplicate declaration: {name}")
        seen.add(name)
        used = set() if raw is None else {s.strip() for s in raw.split(",") if s.strip()}
        extra = used - ALLOWED
        if extra:
            raise SystemExit(f"{name} depends on disallowed axioms: {sorted(extra)}")
    if seen != EXPECTED:
        raise SystemExit(f"unexpected or missing declarations: {sorted(seen ^ EXPECTED)}")
    return f"OK ({len(seen)} declarations, axioms within {sorted(ALLOWED)})"


if __name__ == "__main__":
    print(check(Path(sys.argv[1]).read_text(encoding="utf-8")))
