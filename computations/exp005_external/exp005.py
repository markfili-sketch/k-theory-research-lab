"""EXP-005: recomputation of the repository's examples with independent software.

Question
    Do PARI/GP, GAP (core library, MeatAxe) and optionally the GAP package Wedderga,
    none of which shares code with this repository, reproduce the numbers behind
    THM-004, THM-010, THM-011, THM-012, THM-022, THM-023, EX-001 and EXP-001..004?
    Do class numbers agree with the published table OEIS A000927?

Checks (S = what is compared; every comparison is an exact equality)
    pari-factor     factormod(x^n - 1, p): degrees and multiplicities of the irreducible
                    factors  vs  cyclotomic cosets mod m and p^a, n = p^a m (THM-011b, THM-022)
    pari-sqrt-5     Cl(Q(sqrt(-5))) = Z/2, certified; (2, 1 + sqrt(-5)) not principal, its
                    square principal (EX-001 and the class number that the notes only cite)
    pari-quadratic  quadclassunit  vs  a count of reduced binary quadratic forms written here,
                    all fundamental discriminants -max-disc <= D < 0 (input of THM-010)
    pari-cyclotomic Cl(Z[zeta_p]) by bnfinit, certified by bnfcertify for p <= max-certify
                    (the group in Rim's theorem, THM-023)
    pari-rim        for p <= 29 and primes q = 1 mod p: the class of (q, g - a) in Z[C_p] has the
                    same order as its image in Cl(Z[zeta_p]), by an explicit generator
                    (the isomorphism of THM-023 on sample classes)
    oeis-h-minus    relative class number h^-(p), from Maillet's determinant evaluated by
                    PARI  vs  OEIS A000927, 3 <= p <= 163
    gap-meataxe     composition factors of the regular module F_p[C_n] by the MeatAxe
                    vs  cosets: distinct simple modules, dimensions, multiplicities p^a
    gap-exp001      the idempotents of EXP-001, exported as JSON: rank e, and
                    dim_F of R^k e and E_11 R^k e recomputed by GAP
    gap-FxM2        MeatAxe on F_p x M_2(F_p): simple modules of dimension 1, 2 with
                    multiplicity 1, 2 in the regular module, i.e. theta[A] = (1, 2) (EXP-004)
    gap-SL2         |<e_12(1), e_21(1)>| = |SL_2(p)|  (EXP-003, Q3)
    gap-GLab        |GL_n(q)^ab| = q - 1 for (n, q) != (2, 2) (finite-level form of THM-012;
                    GL_2(2) = S_3 has abelianization of order 2, a control that the
                    hypothesis is needed)
    gap-wedderga    (--wedderga DIR) Wedderburn components of F_p[C_n], p not dividing n

Limits
    Agreement on finitely many cases is evidence, not proof. K_0 itself is computed by none
    of these programs: they recompute the invariants that the theorems turn into K_0.
    PARI's class groups are conditional on GRH unless certified; the output says which are.
    In pari-cyclotomic and pari-sqrt-5 no value computed by this repository is involved
    (the notes claim none except the cited Cl(Z[sqrt(-5)]) = Z/2).

Reproduce (Debian/Ubuntu: apt-get install pari-gp gap-core gap-libs)
    python3 computations/exp005_external/exp005.py
    python3 computations/exp005_external/exp005.py --wedderga /path/to/wedderga
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "exp001_idempotents"))
sys.path.insert(0, str(HERE.parent / "exp002_group_algebras"))

import exp001  # noqa: E402
import exp002  # noqa: E402

# Terms for the primes 3, 5, ..., 163 (the sequence starts with the prime 2).
# Source: OEIS A000927, https://oeis.org/A000927, consulted 2026-12-22. OEIS records two
# misprints in Washington's printed table, at p = 59 and p = 97.
OEIS_A000927 = [
    1, 1, 1, 1, 1, 1, 1, 3, 8, 9, 37, 121, 211, 695, 4889, 41241, 76301, 853513, 3882809,
    11957417, 100146415, 838216959, 13379363737, 411322824001, 3547404378125, 9069094643165,
    63434933542623, 161784800122409, 1612072001362952, 2604529186263992195,
    28496379729272136525, 646901570175200968153, 1753848916484925681747,
    687887859687174720123201, 2333546653547742584439257, 56234327700401832767069245,
    2708534744692077051875131636,
]


def primes_upto(n):
    return [p for p in range(2, n + 1) if exp002.is_prime(p)]


# ------------------------------------------------------------- own side ---

def expected_factors(n, p):
    """Multiset {(d, multiplicity): count} predicted by THM-011b / THM-022."""
    a, m = exp002.p_part(n, p)
    return Counter((d, p ** a) for d in exp002.method_C_cosets(m, p))


def is_fundamental(D):
    def squarefree(x):
        return all(x % (d * d) for d in range(2, isqrt(x) + 1))
    d = -D
    if D % 4 == 1:
        return squarefree(d)
    return D % 4 == 0 and (-(d // 4)) % 4 in (2, 3) and squarefree(d // 4)


def reduced_forms(D):
    """Number of reduced primitive positive definite forms (a, b, c), b^2 - 4ac = D < 0."""
    count = 0
    for a in range(1, isqrt(-D // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0) or gcd(gcd(a, b), c) != 1:
                continue
            count += 1
    return count


# ------------------------------------------------------ external programs ---

def run_tool(cmd, script, suffix):
    """Run a script and return its data lines, 'key|value', as a list of pairs."""
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / f"script{suffix}"
        path.write_text(script)
        r = subprocess.run(cmd + [str(path)], capture_output=True, text=True,
                           stdin=subprocess.DEVNULL, cwd=d)
    lines = [ln.strip() for ln in r.stdout.splitlines()]
    # gp prints "skipping file" after an error, may still reach DONE, and exits with status 0
    if r.returncode != 0 or "DONE" not in lines or "skipping file" in r.stdout + r.stderr:
        raise RuntimeError(f"{cmd[0]} failed (exit {r.returncode}):\n{r.stdout[-800:]}{r.stderr[-800:]}")
    return [tuple(ln.split("|", 1)) for ln in lines if "|" in ln]


def gp(script):
    return run_tool(["gp", "-q", "-f"], script + '\nprint("DONE");\nquit;\n', ".gp")


def gap(script):
    # SetPrintFormattingStatus: no automatic line breaks in long output
    return run_tool(["gap", "-q", "-A", "--quitonbreak"],
                    'SetPrintFormattingStatus("*stdout*", false);;\n' + script
                    + '\nPrint("DONE\\n");\nQUIT;\n', ".g")


def compare(expected, observed):
    """Failures between two dicts; a missing or an unexpected case is a failure."""
    return [(k, expected.get(k, "absent"), observed.get(k, "absent"))
            for k in sorted(expected.keys() | observed.keys(), key=str)
            if expected.get(k) != observed.get(k)]


def counter_of(pairs):
    return Counter(tuple(x) for x in pairs)


# ---------------------------------------------------------------- checks ---

def pari_factor(o):
    exp = {(p, n): expected_factors(n, p) for p in o.primes for n in range(1, o.max_n + 1)}
    out = gp(f"""{{foreach({list(o.primes)}, p, for(n=1, {o.max_n}, F=factormod(x^n-1, p);
      print(p, ",", n, "|", vector(#F~, i, [poldegree(F[i,1]), F[i,2]]))))}}""")
    obs = {tuple(map(int, k.split(","))): counter_of(json.loads(v)) for k, v in out}
    return len(exp), compare(exp, obs), f"primes {o.primes}, n <= {o.max_n}"


def pari_sqrt5(o):
    out = dict(gp("""b=bnfinit(y^2+5,1); print("cyc|", b.cyc); print("certified|", bnfcertify(b));
      P=idealhnf(b,2,1+y); print("norm|", idealnorm(b,P));
      print("P|", bnfisprincipal(b,P,0)~); print("P2|", bnfisprincipal(b,idealpow(b,P,2),0)~);"""))
    exp = {"cyc": "[2]", "certified": "1", "norm": "2", "P": "[1]", "P2": "[0]"}
    return len(exp), compare(exp, out), "Cl = Z/2, unconditional; [P] the generator"


def pari_quadratic(o):
    exp = {D: reduced_forms(D) for D in range(-o.max_disc, 0) if is_fundamental(D)}
    out = gp(f"""{{for(d=1, {o.max_disc}, if(isfundamental(-d),
      print(-d, "|", quadclassunit(-d).no)))}}""")
    obs = {int(k): int(v) for k, v in out}
    ones = sorted((D for D in obs if obs[D] == 1), reverse=True)
    return len(exp), compare(exp, obs), f"|D| <= {o.max_disc}; class number 1 at {ones}"


def pari_cyclotomic(o):
    ps = [p for p in primes_upto(o.max_cyclotomic) if p > 2]
    out = gp(f"""default(parisizemax, "2G");
      {{foreach({ps}, p, b=bnfinit(polcyclo(p),1);
      print(p, "|", [b.no, if(p<={o.max_certify}, bnfcertify(b), 0), b.cyc]))}}""")
    vals = {int(k): json.loads(v) for k, v in out}
    # h = h^- h^+ is a multiple of h^-; equality here means h^+ = 1
    exp = dict(zip([p for p in primes_upto(163) if p > 2], OEIS_A000927))
    fails = compare({p: exp[p] for p in ps}, {p: v[0] for p, v in vals.items()})
    cert = [p for p, v in vals.items() if v[1] == 1]
    if cert != [p for p in ps if p <= o.max_certify]:
        fails.append(("certificates", o.max_certify, cert))
    return len(ps), fails, (f"class groups {({p: v[2] for p, v in vals.items()})}; "
                            f"unconditional for {cert}, the others under GRH")


def pari_rim(o):
    """The isomorphism of THM-023 on sample classes, by an explicit generator.

    For a prime q = 1 mod p and a of order p mod q, I = (q, g - a) is an invertible ideal of
    Z[C_p] of index q and J = (q, zeta - a) is its image in Z[zeta]. Let k be the order of [J],
    from PARI. If the theorem holds, I^k is free, so it has a generator b. PARI gives a generator
    of J^k; it is multiplied by a unit so that its value at zeta = 1 is +-1 mod p, and lifted to
    b in Z[x]/(x^p - 1) with b(1) = +-1. The test on b uses integers only: b lies in I^k
    (b(A) = 0 mod q^k, A the p-th root of 1 that lifts a) and the index of (b), the absolute value
    of the resultant with x^p - 1, is q^k, the index of I^k. Hence (b) = I^k.
    """
    ps = [p for p in primes_upto(o.max_rim) if p > 2]
    out = gp(f"""default(parisizemax, "2G");
      gens(b, p) = {{ my(U=concat([lift(b.tu[2])], lift(b.fu)), seen=vector(p-1), todo, r, v);
        seen[1]=Mod(1, b.pol); todo=List([1]);
        for(i=1, p-1, if(i>#todo, break); r=todo[i];
          for(j=1, #U, v=lift(Mod(r*subst(U[j], y, 1), p));
            if(!seen[v], seen[v]=seen[r]*Mod(U[j], b.pol); listput(todo, v)))); seen }};
      one(b, p, S, q) = {{ my(a, J, c, k, al, v, u, B, A);
        a=lift(znprimroot(q)^((q-1)/p)); J=idealhnf(b, q, y-a); c=bnfisprincipal(b, J)[1];
        k=1; for(i=1, #c, k=lcm(k, b.cyc[i]/gcd(b.cyc[i], c[i])));
        al=lift(nfbasistoalg(b, bnfisprincipal(b, idealpow(b, J, k))[2]));
        v=lift(1/Mod(subst(al, y, 1), p)); u=if(S[v], S[v], S[p-v]);
        if(!u, return([q, k, 0]));
        B=lift(Mod(al, b.pol)*u); v=subst(B, y, 1); v=if((v-1)%p, (-1-v)/p, (1-v)/p);
        B=B+v*polcyclo(p, y); A=Mod(a, q^k)^(q^(k-1));
        [q, k, denominator(content(B))==1 && A^p==1 && subst(B, y, A)==0
               && abs(polresultant(y^p-1, B))==q^k] }};
      {{foreach({ps}, p, b=bnfinit(polcyclo(p, y), 1); S=gens(b, p); L=List(); q=1;
        while(#L<{o.rim_samples}, q+=2*p; if(isprime(q), listput(L, one(b, p, S, q))));
        print(p, "|", Vec(L)))}}""")
    vals = {int(k): json.loads(v) for k, v in out}
    obs = {(p, q): ok for p, rows in vals.items() for q, _, ok in rows}
    orders = {p: sorted({k for _, k, _ in rows}) for p, rows in vals.items()}
    exp = {key: 1 for key in obs}
    fails = compare(exp, obs)
    if list(vals) != ps or len(obs) != len(ps) * o.rim_samples:
        fails.append(("cases", (ps, o.rim_samples), len(obs)))
    return len(exp), fails, f"orders of the sampled classes {orders}"


def oeis_h_minus(o):
    ps = [p for p in primes_upto(163) if p > 2]
    out = gp("""hm(p)={my(g=(p-1)/2); abs(matdet(matrix(g,g,i,j,lift(Mod(i,p)/j))))/p^((p-3)/2)};
      forprime(p=3, 163, print(p, "|", hm(p)));""")
    return len(ps), compare(dict(zip(ps, OEIS_A000927)), {int(k): int(v) for k, v in out}), \
        "3 <= p <= 163, OEIS A000927"


def gap_meataxe(o):
    cases = [(p, n) for p in o.primes for n in range(2, o.max_n_meataxe + 1)]
    exp = {c: expected_factors(c[1], c[0]) for c in cases}
    out = gap(f"""for p in {list(o.primes)} do for n in [2..{o.max_n_meataxe}] do
      g:=PermutationMat(PermList(Concatenation([2..n],[1])), n, GF(p));
      f:=MTX.CollectedFactors(GModuleByMats([g], GF(p)));
      Print(p, ",", n, "|", List(f, x->[MTX.Dimension(x[1]), x[2]]), "\\n"); od; od;""")
    obs = {tuple(map(int, k.split(","))): counter_of(json.loads(v)) for k, v in out}
    return len(exp), compare(exp, obs), f"primes {o.primes}, 2 <= n <= {o.max_n_meataxe}"


def gap_exp001(o):
    fields = [exp001.Rationals(), exp001.PrimeField(2), exp001.PrimeField(3), exp001.PrimeField(7)]
    records, own = exp001.run(o.seed, o.trials, fields)
    exp, body = {}, []
    for r in records:
        exp[r["trial"]] = [1, r["rank_e"], r["dim_P"], r["dim_E11P"]]
        F = "Rationals" if r["field"] == "Q" else f"GF({r['field'][2:]})"
        body.append(f"[{r['trial']},{F},{r['n']},[" + ",".join(
            "[" + ",".join(row) + "]" for row in r["e"]) + "]]")
    out = gap("L:=[" + ",\n".join(body) + """];;
      B:=function(b) if b then return 1; else return 0; fi; end;;
      for r in L do F:=r[2]; n:=r[3]; e:=r[4]*One(F); N:=Length(e);
        span:=[]; corner:=[];
        for a in [1..n] do for b in [1..N] do
          A:=NullMat(n,N,F); A[a][b]:=One(F); M:=A*e;
          Add(span, Concatenation(M));
          u:=NullMat(n,n,F); u[1][1]:=One(F); Add(corner, Concatenation(u*M));
        od; od;
        Print(r[1], "|", [B(e*e=e), RankMat(e), RankMat(span), RankMat(corner)], "\\n"); od;""")
    fails = compare(exp, {int(k): json.loads(v) for k, v in out})
    return len(exp), fails + [("EXP-001", f["trial"], "own failure") for f in own], \
        f"seed {o.seed}, {o.trials} idempotents over Q, F_2, F_3, F_7"


def gap_FxM2(o):
    # generators of A = F x M_2(F) acting on A by multiplication, coordinates (a, m11, m12, m21, m22)
    out = gap(f"""for p in {list(o.primes)} do F:=GF(p); o:=One(F);
      z:=function() return NullMat(5,5,F); end;
      e:=z(); e[1][1]:=o;
      gens:=[e]; for i in [1,2] do for j in [1,2] do
        m:=z(); for k in [1,2] do m[1+2*(j-1)+k][1+2*(i-1)+k]:=o; od; Add(gens,m); od; od;
      f:=MTX.CollectedFactors(GModuleByMats(gens, F));
      Print(p, "|", List(f, x->[MTX.Dimension(x[1]), x[2]]), "\\n"); od;""")
    exp = {p: Counter([(1, 1), (2, 2)]) for p in o.primes}
    return len(exp), compare(exp, {int(k): counter_of(json.loads(v)) for k, v in out}), \
        "simple modules F, F^2 with multiplicities 1, 2"


def gap_SL2(o):
    exp = {p: [p * (p * p - 1)] * 2 for p in primes_upto(o.max_sl2)}
    out = gap(f"""for p in Filtered([2..{o.max_sl2}], IsPrimeInt) do
      G:=Group([[1,1],[0,1]]*One(GF(p)), [[1,0],[1,1]]*One(GF(p)));
      Print(p, "|", [Size(G), Size(SL(2,p))], "\\n"); od;""")
    return len(exp), compare(exp, {int(k): json.loads(v) for k, v in out}), f"p <= {o.max_sl2}"


def gap_GLab(o):
    cases = [(2, q) for q in (2, 3, 4, 5, 7, 8, 9)] + [(3, q) for q in (2, 3, 4, 5)] + [(4, 2), (4, 3)]
    exp = {c: 2 if c == (2, 2) else c[1] - 1 for c in cases}
    out = gap(f"""for c in {[list(c) for c in cases]} do G:=GL(c[1],c[2]);
      Print(c[1], ",", c[2], "|", Index(G, DerivedSubgroup(G)), "\\n"); od;""")
    return len(exp), compare(exp, {tuple(map(int, k.split(","))): int(v) for k, v in out}), \
        "exception GL_2(2) seen as expected"


def gap_wedderga(o):
    path = json.dumps(str(Path(o.wedderga).resolve()))
    cases = [(p, n) for p in o.primes for n in range(2, o.max_n_meataxe + 1) if n % p]
    exp = {(p, n): Counter((1, p ** d) for d in exp002.method_C_cosets(n, p)) for p, n in cases}
    out = gap(f"""SetPackagePath("wedderga", {path});
      if LoadPackage("wedderga", false) <> true then Error("wedderga not loaded"); fi;
      for c in {[list(c) for c in cases]} do
      Print(c[1], ",", c[2], "|", WedderburnDecompositionInfo(GroupRing(GF(c[1]), CyclicGroup(c[2]))), "\\n"); od;""")
    obs = {tuple(map(int, k.split(","))): counter_of(json.loads(v)) for k, v in out}
    return len(exp), compare(exp, obs), f"components [1, p^d], 2 <= n <= {o.max_n_meataxe}"


CHECKS = {
    "pari-factor": pari_factor, "pari-sqrt-5": pari_sqrt5, "pari-quadratic": pari_quadratic,
    "pari-cyclotomic": pari_cyclotomic, "pari-rim": pari_rim,
    "oeis-h-minus": oeis_h_minus,
    "gap-meataxe": gap_meataxe, "gap-exp001": gap_exp001, "gap-FxM2": gap_FxM2,
    "gap-SL2": gap_SL2, "gap-GLab": gap_GLab, "gap-wedderga": gap_wedderga,
}


def versions():
    v = {"python": sys.version.split()[0]}
    v["pari"] = ".".join(dict(gp('v=version(); print("v|", v[1], ".", v[2], ".", v[3]);'))["v"].split("."))
    v["gap"] = dict(gap('Print("v|", GAPInfo.Version, "\\n");'))["v"]
    return v


def parser():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--primes", type=int, nargs="+", default=[2, 3, 5, 7, 11])
    ap.add_argument("--max-n", type=int, default=200, help="n <= max-n in pari-factor")
    ap.add_argument("--max-n-meataxe", type=int, default=40)
    ap.add_argument("--max-disc", type=int, default=5000)
    ap.add_argument("--max-cyclotomic", type=int, default=31)
    ap.add_argument("--max-certify", type=int, default=19)
    ap.add_argument("--max-rim", type=int, default=29)
    ap.add_argument("--rim-samples", type=int, default=5, help="primes q for each p in pari-rim")
    ap.add_argument("--max-sl2", type=int, default=31)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--trials", type=int, default=200)
    ap.add_argument("--wedderga", help="directory of the GAP package Wedderga (optional check)")
    ap.add_argument("--only", nargs="+", choices=sorted(CHECKS))
    ap.add_argument("--jobs", type=int, default=3, help="checks run at the same time")
    return ap


def main(argv=None):
    ap = parser()
    o = ap.parse_args(argv)
    try:
        exp002.validate(o.max_n, o.primes)
    except ValueError as err:
        ap.error(str(err))
    if min(o.max_n_meataxe, o.max_disc, o.max_cyclotomic, o.max_sl2, o.trials, o.jobs, o.rim_samples) < 1:
        ap.error("bounds, --trials and --jobs must be positive")
    if not 3 <= o.max_rim <= 31:
        ap.error("--max-rim must be between 3 and 31")
    if not 3 <= o.max_cyclotomic <= 163:
        ap.error("--max-cyclotomic must be between 3 and 163")
    missing = [t for t in ("gp", "gap") if not shutil.which(t)]
    if missing:
        ap.error(f"not installed: {missing} (apt-get install pari-gp gap-core gap-libs)")
    names = o.only or [c for c in CHECKS if c != "gap-wedderga" or o.wedderga]
    if "gap-wedderga" in names and not o.wedderga:
        ap.error("gap-wedderga needs --wedderga DIR")
    print("  ".join(f"{k} {v}" for k, v in versions().items()))
    total = bad = 0
    with ThreadPoolExecutor(o.jobs) as pool:
        for name, (n, fails, note) in zip(names, pool.map(lambda c: CHECKS[c](o), names)):
            total, bad = total + n, bad + len(fails)
            print(f"{name:<16} cases {n:>5}  disagreements {len(fails)}  ({note})", flush=True)
            for f in fails[:5]:
                print("DISAGREEMENT (case, expected, external):", name, f, file=sys.stderr)
    print(f"total cases {total}, disagreements {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
