# Laboratory: protocol, written before the runs (2026-12-26)

Five simulations around $K_0$, in Rust, with charts. This file fixes the questions, methods and predictions. It is committed before the first run and is not changed afterwards; corrections go to `README.md` of this folder.

Conventions: for a directed graph with adjacency matrix $M$, $K(M)=\mathrm{coker}(I-M^T)$ is the group of THM-024. For a prime $p$, $c_p=\dim_{\mathbb F_p}\ker(I-M^T\bmod p)$ is the number of cyclic factors of the $p$-part (plus the free rank).

| Id | Question | Method | Prediction |
|---|---|---|---|
| EXP-008 | How does $K$ look for a random network? | directed random graphs, loops allowed, $n=60$ nodes, each edge present with probability $q\in\{0.5,\,0.1\}$, 20,000 graphs each; also average out-degree 2 ($q=2/60$). $c_p$ for $p=2,3,5$ by elimination | for $q=0.5$ and $0.1$: the Cohen–Lenstra law, $P(c_p=k)=p^{-k^2}\prod_{i>k}(1-p^{-i})/\prod_{i\le k}(1-p^{-i})$ (limit theorem of Wood for $n\to\infty$), within 4 standard errors. For average degree 2: visible deviation |
| EXP-009 | Do real networks look like random ones to $K_0$? | largest strongly connected component of four public SNAP networks (email-Eu-core, wiki-Vote, p2p-Gnutella04, p2p-Gnutella08); $c_p$ for all primes $p\le97$; for email-Eu-core also 200 randomized copies with the same degrees, $p=2,3$ | $c_p\le2$ everywhere, finite groups, and a total number of primes with $c_p\ge1$ compatible with the random law. In words: $K_0$ does not recognise a real network |
| EXP-010 | How often does $K_0$ separate networks with the same spectrum? | all $2\times2$ matrices with entries $0..N$ ($N\le40$) and all $3\times3$ with entries $0..3$ that are strongly connected and not a cycle; grouped by characteristic polynomial | the share of spectra containing at least two different groups grows with $N$ |
| EXP-011 | For how many primes $\ell$ is $K_0(\mathbb F_2[C_\ell])$ as small as possible, $\mathbb Z^2$? | $\mathrm{rank}=1+(\ell-1)/\mathrm{ord}_\ell(2)$ (THM-011) for all odd primes $\ell<10^7$; checked against direct counting of cyclotomic cosets for $\ell<2000$ | Artin's constant $0.3739558\ldots$ (a conjecture, proved under GRH by Hooley), within 0.002 |
| EXP-012 | How many semisimple rings have $N$ elements? | all $N\le10^7$ by the multiplicative formula, checked against EXP-007 for $N\le99$ | the mean tends to $\prod_{km^2\ge2}\zeta(km^2)\approx2.4996$ |

Limits fixed in advance: a simulation is evidence, not a proof. EXP-009 uses four networks, chosen for size and availability, not at random; the $c_p$ of one network at different primes are treated as independent. $K_0$ of a network here is a statement about exact copies (THM-024), not about people or opinions.
