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
    "KTheoryLab.V.ringEquiv",
    "KTheoryLab.K0.ringEquiv",
    "KTheoryLab.K0.ringEquiv_regular",
    "KTheoryLab.V.piFin",
    "KTheoryLab.grPiNatEquiv",
    "KTheoryLab.exists_complement",
    "KTheoryLab.K0.stable_of_cls_eq",
    "KTheoryLab.K0.equivIntLocalNC",
    "KTheoryLab.K0.equivIntLocalNC_cls",
    "KTheoryLab.K0.equivIntLocalNC_regular",
    "KTheoryLab.K0.semisimple",
    "KTheoryLab.K0.localProduct",
    "KTheoryLab.K0.localProduct_regular",
    "KTheoryLab.K0.localProduct_cone",
    "KTheoryLab.K0.piDivision",
    "KTheoryLab.K0.piDivision_regular",
    "KTheoryLab.K0.map",
    "KTheoryLab.K0.map_cls",
    "KTheoryLab.K0.map_regular",
    "KTheoryLab.K0.map_id",
    "KTheoryLab.K0.map_comp",
    "KTheoryLab.K0.prodEquiv_eq_map",
    "KTheoryLab.K0.map_algebraMap",
    "KTheoryLab.cyclicEquiv",
    "KTheoryLab.K0.quotientPoly",
    "KTheoryLab.K0.cyclicAlgebra",
    "KTheoryLab.K0.cyclicAlgebra_regular",
    "KTheoryLab.K0.cyclicAlgebra_cone",
    "KTheoryLab.numFactors_modular",
    "KTheoryLab.elem_eq_commutator",
    "KTheoryLab.K1.det",
    "KTheoryLab.K1.det_ofUnits",
    "KTheoryLab.K1.equivUnits",
    "KTheoryLab.K1.equivUnits_cls",
    "KTheoryLab.coprimeEquiv",
    "KTheoryLab.picCls_add",
    "KTheoryLab.K0.equivDedekind",
    "KTheoryLab.K0.equivDedekind_ideal",
    "KTheoryLab.K0.equivDedekind_regular",
    "KTheoryLab.K0.equivDedekind_fst",
    "KTheoryLab.invertible_of_mul_eq_span",
    "KTheoryLab.sqrtNegFive_torsion",
    "KTheoryLab.exists_patched",
    "KTheoryLab.free_of_free",
    "KTheoryLab.K0.map_milnor_surjective",
    "KTheoryLab.K0.map_milnor_injective",
    "KTheoryLab.K0.milnorEquiv",
    "KTheoryLab.rimSquare",
    "KTheoryLab.exists_unit_lift",
    "KTheoryLab.K0.map_rim_bijective",
    "KTheoryLab.K0.rim",
    "KTheoryLab.K0.rimClassGroup",
    "KTheoryLab.K0.rimClassGroup_regular",
    "KTheoryLab.V.piFin_apply",
    "KTheoryLab.K0.ringEquiv_eq_map",
    "KTheoryLab.K0.localProduct_apply",
    "KTheoryLab.K0.piDivision_cls",
    "KTheoryLab.K0.semisimpleModel",
    "KTheoryLab.K0.semisimpleModel_apply",
    "KTheoryLab.cyclicEquiv_gen",
    "KTheoryLab.K0.quotientPoly_regular",
    "KTheoryLab.K0.quotientPoly_cone",
    "KTheoryLab.K0.cyclicAlgebra_apply",
    "KTheoryLab.K0.milnorEquiv_apply",
    "KTheoryLab.rimπ_gen",
    "KTheoryLab.K0.rim_apply",
    "KTheoryLab.cycIntEquiv_root",
    "KTheoryLab.stabMat_castLE",
    "KTheoryLab.stabMat_of_row",
    "KTheoryLab.stabMat_of_col",
    "KTheoryLab.K1.map_cls",
    "KTheoryLab.K1.map_id",
    "KTheoryLab.K1.map_comp",
    "KTheoryLab.K1.det_map",
    "KTheoryLab.K1.cls_unip",
    "KTheoryLab.K1.dualEquiv",
    "KTheoryLab.K1.dualEquiv_fst",
    "KTheoryLab.K1.dualEquiv_ofUnits",
    "KTheoryLab.addGroup_fg_of_K1_dual",
    "KTheoryLab.dual_finiteType",
    "KTheoryLab.dual_not_isReduced",
    "KTheoryLab.K1.tangent_injective",
    "KTheoryLab.bass_rank",
    "KTheoryLab.bass_torsion",
    "KTheoryLab.bass_denominators",
    "KTheoryLab.fg_prod_divisible_iff",
    "KTheoryLab.divisible_mem_range",
    "KTheoryLab.K1.map_mk_surjective",
    "KTheoryLab.K1.kerEquiv",
    "KTheoryLab.K1.kerEquiv_apply",
    "KTheoryLab.principalUnits_fg_iff",
    "KTheoryLab.K1.fg_iff_of_isNilpotent",
    "KTheoryLab.K1.fg_iff_nilradical",
    "KTheoryLab.exists_valuations",
    "KTheoryLab.isAlgebraic_of_isIntegralElem",
    "KTheoryLab.exists_specialization",
    "KTheoryLab.UnitsFG.polynomial",
    "KTheoryLab.units_fg_of_isDomain",
    "KTheoryLab.units_fg_of_isReduced",
    "KTheoryLab.units_fg_iff_nilradical",
    "KTheoryLab.K1.fg_iff_SK1_nilradical",
    "KTheoryLab.SK1.equivOfLeJacobson",
    "KTheoryLab.SK1.equivOfLeJacobson_apply",
    "KTheoryLab.K1.fg_iff_SK1_reduced",
    "KTheoryLab.columnReducible_of_euclideanDomain",
    "KTheoryLab.ColumnReducible.of_isLocalization",
    "KTheoryLab.SK1.eq_bot_of_euclideanDomain",
    "KTheoryLab.SK1.eq_bot_of_isLocalization",
    "KTheoryLab.K1.fg_iff_of_reduced_euclidean",
    "KTheoryLab.K1.dual_fg_iff",
    "KTheoryLab.K1.fg_polynomial_zmod",
    "KTheoryLab.K1.fg_zHalf",
    "KTheoryLab.K1.fg_dual_int",
    "KTheoryLab.K1.dualEquiv_snd",
    "KTheoryLab.K1.dualEquiv_symm_apply",
    "KTheoryLab.dlog_mul_fst",
    "KTheoryLab.isDomain_of_isRegularLocalRing",
    "KTheoryLab.isReduced_of_isRegularRing",
    "KTheoryLab.dual_not_isRegularRing",
    "KTheoryLab.eq_one_of_isAlgebraic",
    "KTheoryLab.isDedekindDomain_iff_invertible",
    "KTheoryLab.zHalf_two_divisible",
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
