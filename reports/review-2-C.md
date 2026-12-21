# Independent review C — THM-011, LEM-003/004, THM-012 (+ higher K statements), THM-016–018, THM-019–021

## Scope

Files reviewed (read only; nothing in the repository was modified):

- `research/algebraic/THM-011-semisimple-and-group-algebras.md` (THM-011a, THM-011b, side remarks, EXP-002 summary)
- `research/algebraic/THM-012-K1-and-higher.md` (DEF-006, LEM-003, LEM-004, THM-012, THM-013–015, Milnor/Matsumoto/Quillen statements)
- `research/topological/THM-016-018-topological-K.md` (DEF-007, THM-016 Swan, THM-017, THM-018 Bott, contrast remarks)
- `research/operator/THM-019-021-Cstar-K0.md` (DEF-008, THM-019, THM-020, THM-021, comparison table)

Dependencies consulted only to check that cited internal results say what is claimed: statement lines of THM-003, THM-006, THM-007, THM-008 (`THM-002-004-first-examples.md`, `THM-005-010-structure-of-K0.md`), the division-ring generalisation of THM-001, and the Lean declaration `K0.equivInt` (`formalization/lean/KTheoryLab/K0.lean`, stated in a `[DivisionRing D]` section, so the claimed division-ring version exists).

Method: own proofs written first (`/tmp/review2/C/independent-solutions.md`) before any repository file was opened; then a line-by-line comparison. The two $2\times2$ row-operation sequences (the repository's and mine) and the LEM-003 identity were also checked by exact rational arithmetic on 100 random inputs each (all passed). The EXP-002 case count was rechecked by hand: $\sum_{p\in\{2,3,5,7,11\}}(40-\lfloor 40/p\rfloor)=20+27+32+35+37=151$. Cosets for $\mathbb F_2[C_{15}]$: $\{0\},\{5,10\},\{1,2,4,8\},\{3,6,12,9\},\{7,14,13,11\}$, giving degrees $1,2,4,4,4$, which matches.

Not checked: pinpoint numbers in Weibel, Atiyah, Rørdam–Larsen–Laustsen, Blackadar (the files already flag most as unchecked). No primary sources were consulted.

## Independent solutions (summary)

- **THM-011a.** Ring iso $\Rightarrow$ $K_0$ iso; central idempotents split f.g. projectives over $\prod A_i$ (so $K_0(\prod A_i)=\bigoplus K_0(A_i)$); Morita $M_n(D)\sim D$ sends $M_n(D)\mapsto D^n$ and the column module $S=D^n\mapsto D$; $K_0(D)=\mathbb Z$ by dimension (IBN, all modules free). So $K_0(A)\cong\mathbb Z^r$, $[A]\mapsto(n_i)$, $[S_i]\mapsto e_i$, cone $\mathbb N^r$ (monoid is $\mathbb N^r$, cancellative).
- **THM-011b.** $\mathbb F_p[C_n]\cong\mathbb F_p[x]/(x^n-1)$. Separable because $n\in\mathbb F_p^\times$. CRT gives $\prod\mathbb F_{p^{d_i}}$. Roots of $x^n-1$ form $\mu_n\cong\mathbb Z/n$, Frobenius acts by $a\mapsto pa$, irreducible factors are the Frobenius orbits, and degree equals orbit size. Then 11a applies with all $n_i=1$.
- **LEM-003.** Expanded in two steps, $(I+aE_{ik})(I+E_{kj})(I-aE_{ik})(I-E_{kj})=I+aE_{ij}$, using only $i\ne j\ne k\ne i$. Valid over any ring.
- **LEM-004.** Gaussian elimination to $\mathrm{diag}(1,\dots,1,\det A)$, plus an explicit $2\times2$ move $\mathrm{diag}(d,e)\to\mathrm{diag}(1,de)$ (a different 4-step sequence from the repository's; both are correct).
- **THM-012.** $\det:GL(F)\twoheadrightarrow F^\times$ with kernel $SL(F)=E(F)$ (LEM-004). $[GL,GL]\subseteq SL$ because $F^\times$ is abelian, and $E\subseteq[GL,GL]$ by LEM-003. So $K_1(F)\cong F^\times$.
- **THM-017.** Bundles over a point are vector spaces, so the monoid is $\mathbb N$ and the group is $\mathbb Z$.
- **THM-019.** For projections in $M_{kn}(\mathbb C)$, Murray–von Neumann equivalence is the same as equal rank (partial isometry between ranges). So $\mathcal D\cong\mathbb N$, $K_0\cong\mathbb Z$, $[e_{11}]=1$, $[1_{M_n}]=n$.

All six agree with the repository's statements and proof strategies. No mathematical error was found.

## Findings

Severity scale: **error** (false statement or invalid step), **gap** (a step needed for completeness is missing), **imprecision** (true but loosely or over-strongly worded), **ok** (checked and correct; listed so the check is recorded).

### F1 — THM-011a header: Wedderburn–Artin is not actually a dependency of the proof (imprecision)
Quote: "| Proof | complete modulo the cited Wedderburn–Artin theorem |"
The statement *assumes* $A\cong\prod M_{n_i}(D_i)$, so the proof uses no unproved input. Wedderburn–Artin is only needed to apply the result to an arbitrary semisimple ring. THM-011b does not need it either (CRT produces the product directly).
Suggested text:
> | Proof | complete (for $A$ given in the form $\prod M_{n_i}(D_i)$); Wedderburn–Artin (cited) is needed only to apply 11a to an arbitrary semisimple Artinian ring. 11b does not use it. |

### F2 — THM-011a proof: two-factor THM-006 and the ring-isomorphism step are implicit (imprecision)
Quote: "THM-006 reduces to one factor;"
THM-006 is stated for $R_1\times R_2$, and the hypothesis is only $A\cong\prod\cdots$.
Suggested text:
> THM-005 (functoriality) transports along the isomorphism $A\cong\prod_iM_{n_i}(D_i)$, preserving $[A]$ and the classes of projectives. THM-006 and induction on $r$ reduce to one factor.

### F3 — THM-011a positivity: identification of the simple modules is not stated (gap, minor)
Quote: "Positivity: every module over a semisimple ring is a direct sum of simples, so classes of modules are exactly $\mathbb N^r$."
To get exactly $\mathbb N^r$ you also need two facts. First, the simple $A$-modules are, up to isomorphism, exactly the $r$ modules $S_i=D_i^{n_i}$ (with $A$ acting through the $i$-th projection). Second, $[S_i]\mapsto e_i$, which is THM-007's column-module clause.
Suggested text:
> Positivity: up to isomorphism the simple $A$-modules are the column modules $S_i=D_i^{n_i}$ (with $A$ acting through the $i$-th factor), and $[S_i]\mapsto e_i$ by THM-007. Every f.g. module over the semisimple ring $A$ is a finite direct sum $\bigoplus S_i^{m_i}$, so $K_0(A)^+=\{(m_i)\}=\mathbb N^r$.

### F4 — THM-011b orbit/degree correspondence asserted without its one-line reason (imprecision)
Quote: "the irreducible factors correspond to Frobenius orbits, with degree = orbit size."
Suggested text:
> For a root $\alpha=\zeta^a$, the minimal polynomial over $\mathbb F_p$ is $\prod_{j=0}^{d-1}(x-\alpha^{p^j})$, where $d$ is least with $\alpha^{p^d}=\alpha$, i.e. $ap^d\equiv a\pmod n$ ($\mathrm{Gal}(\mathbb F_p(\alpha)/\mathbb F_p)$ is generated by Frobenius). So the factors $f_i$ correspond to the $\langle p\rangle$-orbits on $\mathbb Z/n$, with $\deg f_i$ equal to the orbit size. A primitive $\zeta$ exists because $\mu_n(\overline{\mathbb F}_p)$ has exactly $n$ elements (separability) and is cyclic.

### F5 — Side remarks in THM-011 (ok)
- "$\mathbb F_p[C_p]\cong\mathbb F_p[x]/(x-1)^p$ is local, so $K_0=\mathbb Z$ by THM-008": **correct**. $x^p-1=(x-1)^p$ in characteristic $p$, and the unique maximal ideal is $(x-1)$, which is nilpotent.
- "$\mathbb Q[C_n]\cong\prod_{d\mid n}\mathbb Q(\zeta_d)$ … $K_0\cong\mathbb Z^{\tau(n)}$": **correct**. $x^n-1=\prod_{d\mid n}\Phi_d$ with pairwise distinct irreducible $\Phi_d$, then CRT and THM-003. Irreducibility of $\Phi_d$ is correctly marked as cited.
- "$\mathbb C$ and $\mathbb H$ as $\mathbb R$-algebras both give $(\mathbb Z,1)$": **correct**. $K_0(D)=\mathbb Z$, $[D]=1$ for every division ring. Optional addition: "$(\mathbb Z,\mathbb N,1)$; they are told apart by real (KO-type) invariants, not by algebraic $K_0$."
- EXP-002: the count of 151 and the examples ($\mathbb F_2[C_7]$: $1,3,3$; $\mathbb F_2[C_{15}]$: $1,2,4,4,4$) were rechecked and are **correct**.

### F6 — LEM-003: one vanishing product is missing from the list (imprecision)
Quote: "using $E_{ik}^2=E_{kj}^2=E_{ij}E_{ik}=E_{ij}E_{kj}=0$, $E_{kj}E_{ij}=0$, $E_{ik}E_{ij}=0$ gives $I+aE_{ij}$."
The product $(I+X)(I+Y)$ with $X=aE_{ik}+E_{kj}+aE_{ij}$, $Y=-aE_{ik}-E_{kj}+aE_{ij}$ also contains $a^2E_{ij}^2$. The only surviving cross term is $-aE_{ik}E_{kj}=-aE_{ij}$, which together with $X+Y=2aE_{ij}$ gives the result. The identity itself is correct (also checked numerically).
Suggested text:
> … using $E_{ik}^2=E_{kj}^2=E_{ij}^2=0$, $E_{ij}E_{ik}=E_{ij}E_{kj}=E_{kj}E_{ij}=E_{ik}E_{ij}=E_{kj}E_{ik}=0$, so that $XY=-aE_{ik}E_{kj}=-aE_{ij}$ and $(I+X)(I+Y)=I+(X+Y)+XY=I+2aE_{ij}-aE_{ij}=I+aE_{ij}$. Valid over any ring $R$ (no commutativity used). ∎

### F7 — LEM-004 elimination: the pivot-repair step needs a note that it does not disturb cleared columns (gap, minor)
Quote: "$R_j\mathrel{+}=R_i$ makes it nonzero; then clear the rest of column $j$."
This is correct because row $i>j$ (and row $j$) is zero in columns $1,\dots,j-1$, but the proof does not say so.
Suggested text (append):
> Both operations leave columns $1,\dots,j-1$ unchanged, because rows $i\ge j$ vanish in those columns, and in the clearing step $R_l\mathrel{-}=(A_{lj}/A_{jj})R_j$ row $j$ vanishes there as well.

### F8 — LEM-004 explicit 4-step sequence (ok; optional simplification)
Quote: "$\mathrm{diag}(d,e)\xrightarrow{R_2+=d^{-1}R_1}\xrightarrow{R_1-=(d-1)R_2}\xrightarrow{R_2-=R_1}\xrightarrow{R_1+=\frac{(d-1)e}{de}R_2}\mathrm{diag}(1,de)$"
Verified step by step:
$$\begin{pmatrix}d&0\\0&e\end{pmatrix}\to\begin{pmatrix}d&0\\1&e\end{pmatrix}\to\begin{pmatrix}1&-(d-1)e\\1&e\end{pmatrix}\to\begin{pmatrix}1&-(d-1)e\\0&de\end{pmatrix}\to\begin{pmatrix}1&0\\0&de\end{pmatrix}.$$
**Correct.** It needs $d\ne0$, and as written also $e\ne0$; both hold for the diagonal of an invertible matrix. Optional: write the last coefficient as $\frac{d-1}{d}$, which removes the need for $e\neq0$. Suggested text:
> $\ldots\xrightarrow{R_1\mathrel{+}=\frac{d-1}{d}R_2}\mathrm{diag}(1,de)$ (valid for $d\neq0$; intermediate matrices: $\begin{pmatrix}d&0\\1&e\end{pmatrix},\begin{pmatrix}1&-(d-1)e\\1&e\end{pmatrix},\begin{pmatrix}1&-(d-1)e\\0&de\end{pmatrix}$).

### F9 — THM-012 proof (ok)
The argument is the same as mine and is complete given LEM-003 and LEM-004. It correctly avoids THM-013 for fields. One optional clarification: the result is for **commutative** fields. For a noncommutative division ring $D$ the correct statement is Dieudonné's, $K_1(D)\cong D^\times/[D^\times,D^\times]$, and $\det$ is not defined.
Suggested text (append after "For a field this avoids …"):
> Here $F$ is commutative. For a division ring $D$, $\det$ is replaced by the Dieudonné determinant and $K_1(D)\cong D^\times_{\mathrm{ab}}$ (cited, not used).

### F10 — THM-012 "Comparison with $K_0$": the splitting is not specific to Dedekind domains (imprecision)
Quote: "for Dedekind domains $K_0$ already needs $\det$ on projectives (THM-010), and $K_1(R)\cong R^\times\oplus SK_1(R)$."
The splitting $K_1(R)\cong R^\times\oplus SK_1(R)$ holds for every commutative ring ($\det$ is split by $R^\times\to GL_1(R)$). The sentence can be read as claiming it only for Dedekind domains.
Suggested text:
> … for Dedekind domains $K_0$ already needs $\det$ on projectives (THM-010); and for every commutative ring $R$, $\det$ splits, $K_1(R)\cong R^\times\oplus SK_1(R)$ with $SK_1(R)=SL(R)/E(R)$.

### F11 — Higher K statements (ok)
- Milnor $K_2^M(F)=F^\times\otimes F^\times/\langle a\otimes(1-a)\rangle$ and Matsumoto ($K_2(F)\cong K_2^M(F)$ for fields): **correct**.
- $K_n(R)=\pi_n(BGL(R)^+)$ for $n\ge1$, agreeing with $K_1$ and Steinberg $K_2$: **correct**.
- THM-015 (Quillen) $K_{2i-1}(\mathbb F_q)\cong\mathbb Z/(q^i-1)$, $K_{2i}(\mathbb F_q)=0$ for $i\ge1$: **correct**, including the consistency check at $i=1$.
- THM-013 (Whitehead) and THM-014 ($K_1(\mathbb Z)=\{\pm1\}$, $SK_1=0$ for Euclidean domains): **correct** as statements. Weibel pinpoints were not verified by this reviewer.
- DEF-006: Morita invariance of $K_1$ is **correct**.

### F12 — THM-016 "Compactness is essential" is overstated (imprecision)
Quote: "Compactness is essential: for non-compact $X$ the module of sections of a bundle over $C(X)$ need not be finitely generated, and $C_b(X)$ / $C_0(X)$ change the statement."
Swan's theorem is stated and cited correctly (compact Hausdorff, complex bundles ↔ f.g. projective $C(X)$-modules; the Trans. AMS 105 (1962) 264–277 reference is correct). But compactness is not *essential* to every version. Bundles of finite type (trivialised by finitely many open sets) over an arbitrary space correspond to f.g. projective $C(X)$-modules (Vaserstein's extension), and this covers e.g. bundles on finite-dimensional paracompact spaces. "Need not be f.g." is true in general (e.g. unbounded rank over infinitely many components).
Suggested text:
> **Where hypotheses matter.** The cited statement requires $X$ compact Hausdorff. Without compactness it can fail (sections of a bundle of unbounded rank are not f.g.). Extensions to non-compact spaces exist for bundles of finite type (not used here), and $C_b(X)$ / $C_0(X)$ change the statement.

### F13 — THM-017 status depends on a cited theorem, although a direct proof is given (imprecision)
Quote: "| THM-017 | … | deduction | complete | from THM-016 + THM-001 |" and "the agreement is a consequence of THM-016, not an identity of definitions."
For $X=\mathrm{pt}$, Swan's equivalence is trivial (sections = fibre), and the parenthetical direct proof is self-contained. Listing THM-016 (cited, unread) as the source makes a "complete" proof formally depend on a cited result.
Suggested text:
> | THM-017 | $K^0_{\mathrm{top}}(\mathrm{pt})\cong\mathbb Z$ | deduction | complete (self-contained) | direct: bundles over a point are f.d. vector spaces, classified by dimension; consistent with THM-016 + THM-001 |
and in the body: "This is the first point where the two theories agree. For a point the agreement is elementary; for general compact $X$ it is THM-016."

### F14 — THM-018 Bott periodicity statements (ok)
$\tilde K^0(S^2)\cong\mathbb Z$ generated by $[H]-1$ with $([H]-1)^2=0$; $\tilde K^0(X)\otimes\tilde K^0(S^2)\cong\tilde K^0(X\wedge S^2)$ for compact Hausdorff based $X$; $K^{-n}\cong K^{-n-2}$; $\tilde K^0(S^{2n})=\mathbb Z$, $\tilde K^0(S^{2n+1})=0$: all **correct**. Optional: state "for $X$ compact Hausdorff (pointed)" next to the external-product isomorphism.

### F15 — "$K_0(C(S^2))\cong\mathbb Z^2$" (ok)
Correct: $K^0(S^2)=\mathbb Z\oplus\tilde K^0(S^2)\cong\mathbb Z^2$, via THM-016 or THM-020. The remark on $\mathbb C[x,y,z]/(x^2+y^2+z^2-1)$ is correctly left unaddressed.

### F16 — "Periodicity has no analogue for algebraic $K$" and table row "periodicity: no" (imprecision)
Quote (topological file): "Periodicity has no analogue for algebraic $K$ of fields: by THM-015, $K_*(\mathbb F_q)$ is not periodic."
Quote (table): "| periodicity | no | Bott, period 2 | Bott, period 2 |"
One non-periodic example does not show there is "no analogue". Integral algebraic K-groups of fields are not 2-periodic, but periodicity does appear with finite coefficients. Suslin: $K_*(\overline{\mathbb F}_p;\mathbb Z/\ell)$ and $K_*(\mathbb C;\mathbb Z/\ell)$ are $2$-periodic. Thomason relates Bott-inverted algebraic K-theory to étale K-theory.
Suggested text:
> **Contrast.** Integral algebraic K-groups are not periodic in general, e.g. $K_{2i-1}(\mathbb F_q)\cong\mathbb Z/(q^i-1)$ (THM-015). A form of periodicity reappears only with finite coefficients ($K_*(\overline{\mathbb F}_p;\mathbb Z/\ell)$, $\ell\neq p$, is 2-periodic, Suslin) or after inverting a Bott element (Thomason); cited for orientation only.
Table cell: replace "no" by "not for integral $K_*$ (e.g. $\mathbb F_q$); see remark".

### F17 — THM-019 (ok; small completeness addition)
The proof is correct and matches mine. Optional: state that equivalence is allowed across sizes (rectangular $v$), and that rank is additive and surjective onto $\mathbb N$, so $\mathcal D(M_n(\mathbb C))\cong\mathbb N$ as monoids.
Suggested text (insert after "via rank"):
> (rank is additive on $\mathrm{diag}(p,q)$, every $m\ge0$ occurs, and $p\in P_k$, $q\in P_l$ are equivalent iff ranks agree, using a rectangular partial isometry)

The Elliott remark is correct: finite-dimensional C*-algebras, and more generally AF algebras, are classified by $(K_0,K_0^+,[1])$.

### F18 — THM-020 / THM-021 and the $K_1$ contrast (ok)
- THM-020 ($K_0^{C^*}(C(X))\cong K^0(X)$, compact Hausdorff): **correct**.
- THM-021: every idempotent in a unital C*-algebra is similar to a projection, and the similarity, unitary and Murray–von Neumann pictures agree after stabilisation, so $K_0^{C^*}(A)\cong K_0(A)$: **correct**.
- $K_1$: algebraic $K_1(\mathbb C)=\mathbb C^\times$ versus $K_1^{C^*}(\mathbb C)=\pi_0(GL_\infty(\mathbb C))=0$ because $GL_n(\mathbb C)$ is connected: **correct**, and correctly flagged as a point where the theories differ.

### F19 — Comparison table and theory conflation (ok, apart from F16)
The three theories are kept apart throughout. Every identification is attributed to a bridge theorem with its hypotheses (THM-016, THM-020, THM-021), and THM-019 explicitly says its match with THM-004 holds only "after identifying the theories via THM-021". Rows checked: objects, equivalence, $K_0$ of a point/field ($\mathbb Z$ in all three), bridges, $K_1$ of $\mathbb C$ ($\mathbb C^\times$ / $K^{-1}(\mathrm{pt})=0$ / $0$), complex Bott period 2 for topological and C*-algebra K-theory. All are correct except the wording in the algebraic periodicity cell (F16). No conflation was found.

## Verdict per result

| Result | Verdict |
|---|---|
| THM-011a | **Correct; proof complete.** Imprecisions F1, F2 and minor gap F3 (fixes above). Wedderburn–Artin is not needed for the stated form. |
| THM-011b | **Correct; proof complete.** Imprecision F4. Side remarks ($\mathbb F_p[C_p]$ local, $\mathbb Q[C_n]$, $\mathbb C/\mathbb H$, EXP-002 count) all correct. |
| LEM-003 | **Correct; proof complete.** Imprecision F6 (missing $E_{ij}^2=0$ in the list). |
| LEM-004 | **Correct; proof complete.** The 4-step sequence was verified symbolically and numerically (F8). Minor gap F7. |
| THM-012 | **Correct; proof complete and self-contained for commutative fields** (F9). Wording F10. |
| THM-013–015, Matsumoto, Quillen | **Correct as cited statements** (F11). Pinpoints not verified. |
| THM-016 (Swan, cited) | **Correctly stated with correct hypotheses**; remark overstated (F12). |
| THM-017 | **Correct**; make the self-contained proof primary (F13). |
| THM-018 (Bott, cited) | **Correct** (F14, F15). The "no analogue" remark is overstated (F16). |
| THM-019 | **Correct; proof complete** (F17). |
| THM-020, THM-021 (cited) | **Correct**, including the $K_1$ contrast (F18). |
| Comparison table | **Correct** apart from the periodicity cell (F16). No conflation of theories (F19). |

No **error**-level findings. Two minor **gaps** (F3, F7) and eight **imprecisions** (F1, F2, F4, F6, F10, F12, F13, F16), each with replacement text above. After these edits, THM-011a/b, LEM-003, LEM-004, THM-012, THM-017 and THM-019 can be marked as independently reviewed (minor corrections).
