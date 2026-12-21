# Independent review: THM-001 and THM-004 (with THM-007 for the Morita part)

## Scope
Files read, only after writing my own proofs (`/tmp/review/independent-solutions.md`):
`research/algebraic/00-conventions.md` (DEF-001–005, LEM-001), `THM-001-K0-field.md` (all of it), `THM-002-004-first-examples.md` (THM-004; I also checked the THM-002/003 references made from the THM-001 table), `THM-005-010-structure-of-K0.md` (THM-007; THM-010 only where the THM-001 table relies on it).
Not checked: bibliographic pinpoints (Weibel, Rosenberg, Milnor) and the Lean build. I did not run `lake build`. A grep found no `sorry`, `admit` or `axiom` in `formalization/lean`, but that is not a build check.
Conventions: rings associative with $1$, unital left modules, $K_0=V(R)^{gp}$.

## Independent solutions (summary)
- **THM-001.** (F1) every f.g. $F$-module has a finite basis; (F2) Steinitz exchange gives IBN. From these, $\dim:V(F)\to\mathbb N$ is a well-defined, additive bijection. Then $\mathbb N^{gp}=\mathbb Z$ gives $d:K_0(F)\to\mathbb Z$, and $e(n)=n[F]$ is its inverse: $d e(1)=\dim F=1$ and $e d([P]-[Q])=[F^{\dim P}]-[F^{\dim Q}]=[P]-[Q]$. "Field" is used only through invertibility of nonzero scalars (F1, F2) and $1\neq0$ (so $\dim F=1$). Commutativity is never used, so the result holds for division rings.
- **THM-004.** $V$ is simple. $R=\bigoplus_j RE_{jj}$ with $RE_{jj}\cong V$ via $A\mapsto Ae_j$, so $R\cong V^n$. A f.g. $M$ is a quotient of $V^{nk}$, and a quotient of a finite direct sum of simple modules is a sub-sum (maximal-independent-subfamily argument), so $M\cong V^m$. $m=\dim_F M/n$ is unique. Hence $K_0(R)\cong\mathbb Z$ with $[V]\mapsto1$ and $[R]\mapsto n$. For $s:F\to M_n(F)$, $\lambda\mapsto\lambda I$: $s_*[F]=[R\otimes_FF]=[R]\mapsto n$, so $s_*$ is multiplication by $n$. The Morita functor $W\mapsto V\otimes_FW$ sends $[F]\mapsto[V]$ and is the isomorphism $1\mapsto1$.

The repository proof of THM-004 takes a different but valid route ($M=\bigoplus_iE_{ii}M$, $E_{i1}:M_1\xrightarrow{\sim}M_i$). It does not need simplicity of $V$. All results agree with mine.

## Findings

**1. ok: THM-001 §3, Steps 1–7.** Domains and codomains are correct. $\dim$ is well defined on classes (F1 + F2), and $d$ is well defined on formal differences via the witness $K$, with no cancellation assumed in $V(F)$. Both composites are checked: on the generator $1$ of $\mathbb Z$, and on an arbitrary $[P]-[Q]$. Step 6 uses F1, not injectivity of $d$, so the argument is not circular. The identification of $[F]$ as generator is correct. Step 7's remark that $-[F]$ is not of the form $[P]$ is correct, since $\operatorname{im}V(F)=\mathbb N$.

**2. imprecision: THM-001 §5.** Quoted: "$1\ne0$ is used in F2 ($F\not\cong 0$)". $1\neq0$ is used most visibly in Step 2 (surjectivity, $\dim F^n=n$) and Step 5 ($\dim_F F=1$). F2 also fails for the zero ring, so the statement is not wrong, only incomplete. *Fix:* "$1\neq0$ is used in F2 and in $\dim_FF=1$ (Steps 2, 5)."

**3. imprecision: THM-001 §4, table row 3.** Quoted: "PIDs (THM-002)" and "$\mathbb Z\times\mathbb Z$ (THM-003)".
- THM-002 covers only $\mathbb Z$; PIDs are THM-009.
- THM-003 covers products of **fields**, and $\mathbb Z$ is not a field. $K_0(\mathbb Z\times\mathbb Z)\cong\mathbb Z^2$ follows from THM-006 + THM-002.

The mathematics is correct: $\mathbb Z\times0$ is projective and not free, $[R]=(1,1)$, and $\operatorname{im}e$ is the diagonal. *Fix:* cite THM-009 and THM-006+THM-002.

**4. imprecision: THM-001 §4, row 3, column "Uses".** Quoted: "$e$ surjective (every f.g. projective is free)". Freeness is sufficient but not necessary. The exact condition is that every f.g. projective is **stably free**: $\operatorname{im}e=\mathbb Z[R]$, and $[P]\in\mathbb Z[R]$ iff $P\oplus R^a\cong R^b$. *Fix:* add "(precisely: stably free)".

**5. ok: THM-001 §4, counterexamples.** Each one checked:
- $\mathbb Z/2$ is not $\mathbb Z$-projective.
- For $R=\mathrm{End}_k(k^{(\mathbb N)})$: $V\cong V\oplus V$ gives $R\cong\mathrm{Hom}_k(V\oplus V,V)\cong R^2$ as **left** $R$-modules (action by post-composition, which commutes with pre-composition by the iso), so $[R]=0$ and IBN fails. Correct with the left-module convention.
- The zero ring lacks IBN and has $K_0=0$.
- Rank at a maximal ideal gives IBN for nonzero commutative rings.
- Local rings: Nakayama in the f.g. case, Kaplansky in general.
- Dedekind domain with $\mathrm{Cl}\neq0$: $(1,[I])\notin\operatorname{im}e=\mathbb Z\times0$. One caveat: the formula $K_0\cong\mathbb Z\oplus\mathrm{Cl}$ is THM-010, whose proof is a **sketch** relying on Steinitz (not proved; LEM-002 open). The failure of surjectivity itself only needs $I\not\cong R$ with $I$ not stably free. That needs rank + determinant, which THM-010 Step 2 supplies without Steinitz.

*Suggested note:* the row depends on THM-010 (sketch); the weaker claim "$e$ not surjective" needs only $\det$.

**6. ok: THM-001 §4, generalization.** Quoted: "holds verbatim for any division ring $D$ … Commutativity of $F$ is never used." Confirmed. Also correct: "IBN + all f.g. projectives free $\Rightarrow K_0\cong\mathbb Z$". The phrase "rank exists" in row 2 should say that IBN is what makes the rank of a *free* module well defined.

**7. gap (minor): THM-004, Statement.** Quoted: "$V=F^n$ (column vectors), a simple left $R$-module". Simplicity is asserted but never proved, and the proof never uses it. *Fix:* either add the one-line proof (if $v_j\ne0$, the matrix with $j$-th column $wv_j^{-1}$ sends $v\mapsto w$, so $Rv=V$), or delete "simple" / mark it as a remark.

**8. imprecision: THM-004 proof, "R-linearity (checked on matrix units)".** Checking $\varphi(E_{ab}v)=E_{ab}\varphi(v)$ is enough only together with $F$-linearity of $\varphi$, because $A=\sum_{a,b}(a_{ab}I)E_{ab}$ and the scalar matrices commute with $E_{ab}$. $F$-linearity is evident but should be stated. I re-did the computation: $E_{ab}\sum_iv_iE_{i1}x=v_bE_{a1}x=\sum_i(E_{ab}v)_iE_{i1}x$, using $(E_{ab}v)_i=\delta_{ia}v_b$. It is correct. *Fix:* add "$\varphi$ is $F$-linear and $R$ is $F$-spanned by the $E_{ab}$".

**9. ok, with an imprecision: THM-004 proof, "Structure of $M$".** Checked:
- $M=\bigoplus_iE_{ii}M$.
- $E_{i1}:M_1\to M_i$ with inverse $E_{1i}$, since $E_{1i}E_{i1}=E_{11}$ and $E_{i1}E_{1i}=E_{ii}$.
- Finite dimensionality: $M$ is spanned over $F$ by the $E_{ij}g_l$, and a subspace of a finite-dimensional space is finite-dimensional.
- Bijectivity of $\varphi$ via bases.
- Uniqueness of $m$ via $\dim_FV^m=nm$ with $n\ge1$.
- "Hence every f.g. module is projective": $V\cong RE_{11}$ is a summand of $R$.

Imprecision: "the scalar matrices, which are central" uses commutativity of $F$. That is harmless here, but all the proof needs is that $\lambda I$ commutes with every $E_{ij}$, which holds over any division ring. Worth stating if the division-ring generalization is ever recorded. Also, "Steps 3–7 of THM-001 give $\mu$" should say "with $[F]$ replaced by $[V]$ and $F^p$ by $V^p$".

**10. imprecision: THM-004, notation.** $e_j$ (standard column vector) clashes with the idempotents $e_i$ of THM-003. $\iota_*$ for the scalar map clashes with $\iota:M\to G(M)$ of DEF-003, which is used in the same files. *Fix:* rename the scalar map (e.g. $s$ or $\Delta$) in THM-004 and THM-007.

**11. ok: THM-004, Morita vs induced map.**
- "$M\mapsto E_{11}M$ … sends $[V]\mapsto[F]$ and $[R]\mapsto n[F]$" is correct: $E_{11}V=Fe_1$, and $E_{11}R$ is the first row, $\cong F^n$.
- "$\iota_*$ … is multiplication by $n$, not the Morita isomorphism" is correct: $\iota_*[F]=[R\otimes_FF]=[R]=n[V]$, and $K_0(F)=\mathbb Z[F]$ by THM-001.
- "$(K_0(R),[R])=(\mathbb Z,n)$ can distinguish": correct up to the sign automorphism, since $(\mathbb Z,n)\cong(\mathbb Z,-n)$, so it determines $n$.

**12. ok: THM-007 computations.** Checked:
- $r\cdot x=(rE_{11})x$ is a unital $R$-action on $E_{11}M$.
- $\Psi\Phi\cong\mathrm{id}$.
- $\alpha(m)_j=E_{1j}m\in E_{11}M$.
- $\beta\alpha=\mathrm{id}$ and $\alpha\beta=\mathrm{id}$.
- $S$-linearity: $E_{1j}AE_{l1}=a_{jl}E_{11}$ and $\sum_lE_{l1}E_{1l}=1$ give $\alpha(Am)_j=\sum_la_{jl}\cdot\alpha(m)_l$. This holds for **noncommutative** $R$, because the order $a_{jl}\cdot(\ )$ is respected.
- Preservation of f.g. projectives: $\Psi(S)=E_{11}S$ is the row module $\cong R^n$.
- $\Phi(R^n)\cong S$.

No left/right error found.

**13. gap (minor): THM-007, "Warning".** Quoted: "induces $\iota_*[R]=[S]=n[R^n]$; composed with the Morita isomorphism it is multiplication by $n$ on $K_0(R)$". Only the value on $[R]$ is computed. For general $R$, $K_0(R)$ is not generated by $[R]$ (e.g. Dedekind rings, $\mathbb Z\times\mathbb Z$), so the claim on all of $K_0(R)$ needs one more line. $S=\bigoplus_jSE_{jj}$ is a decomposition of $(S,R)$-bimodules, where right $R$ acts through $\iota$ (entrywise on the right). Each $SE_{jj}\cong R^n$ as an $(S,R)$-bimodule, so $S\otimes_RP\cong(R^n\otimes_RP)^n\cong\Phi(P)^n$ naturally in $P$. Hence $\Psi_*\iota_*[P]=n[P]$ for every $P$. For $R=F$ the gap disappears because $K_0(F)=\mathbb Z[F]$, so **THM-004 is not affected**. *Fix:* add this computation.

**14. ok: conventions used by both proofs.**
- DEF-003: transitivity witness, universal property, and "$\iota$ injective iff cancellative" are correct.
- LEM-001 is correct.
- DEF-005: $R^ke$ as row vectors times $e$ is correct for left modules.
- Finite generation is used where needed (F1; finiteness of $\dim_FM$ in THM-004).
- No hidden right-module usage.
- Commutativity is used only where flagged in Finding 9.

**15. status bookkeeping: ok.** Both files report the review as **self-review** and do not present it as independent; that is consistent with AGENTS.md (session rules). Pinpoint citations are marked "not yet checked" in THM-001/THM-004, and I did not verify them.

## Verdict per theorem
- **THM-001: accepted with minor corrections.** Apply Findings 2, 3, 4, and optionally 5. The proof is complete and correct, with no errors.
- **THM-004: accepted with minor corrections.** Apply Findings 7, 8 and 10. The proof is complete and correct, and the Morita vs induced-map statement is correct.
- **THM-007** (reviewed only as context for THM-004): the equivalence part is correct. The Warning needs the one-line extension in Finding 13 to hold on all of $K_0(R)$.

Reviewer note: this is an independent review by a separate agent. The formalization status was not verified by building.
