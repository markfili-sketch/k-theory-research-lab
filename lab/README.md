# The laboratory

Five simulations around $K_0$, written in Rust without external crates. The questions, methods and predictions were fixed in [PROTOCOL.md](PROTOCOL.md) and committed before the first run. Two predictions failed; both are reported below.

```bash
cd lab
./get-data.sh            # optional: the four public networks of EXP-009
cargo test --release
cargo run --release      # about half a minute; writes results/ and charts/
```

The random numbers are seeded, so every run gives the same files. CI repeats everything except EXP-009, which needs the download, and compares the output with the stored files. The code of EXP-009 is tested in CI on a small invented graph (`tests-data/small-email.txt`) with the same kind of relations as the real one. Charts exist in English (`charts/en`) and Italian (`charts/it`).

## EXP-008 — Random networks

![Random networks](charts/en/exp008.svg)

For a network with matrix $M$ let $K=\mathrm{coker}(I-M^T)$, the group that decides which situations of forwarded copies can meet (THM-024). In a random network with many edges, $K$ follows a universal law, the one Cohen and Lenstra proposed for class groups; Wood proved the limit for random matrices (REF-015).

| Network | Agreement with the law, $p=2,3,5$ (largest distance, standard errors) |
|---|---|
| 60 nodes, edge probability 1/2 | 1.5, 1.3, 1.1 |
| 60 nodes, edge probability 1/10 | 2.8, 5.7, 7.0: **prediction (at most 4) missed** |
| 60 nodes, 2 edges per node | more than 200: no agreement, as predicted |
| 120 nodes, edge probability 1/10 (added after the run) | 1.9, 1.2, 1.5 |

*Why the second line fails.* The law is a limit, and 60 nodes are too few. A row of $I-M$ is zero when a node points only to itself, with probability $0.1\cdot0.9^{59}\approx0.0002$. Over 60 rows and 60 columns this gives about 2.4% of networks with an extra generator at every prime, close to the excess seen at $p=5$ (26.1% against 24.0%). With 120 nodes the effect is negligible, and the agreement returns. The explanation and the last line came after seeing the data.

## EXP-009 — Real networks

![Real networks](charts/en/exp009.svg)

The largest strongly connected part of four public networks from [SNAP](https://snap.stanford.edu/data/): [emails in a European research institution](https://snap.stanford.edu/data/email-Eu-core.html), [votes on Wikipedia administrators](https://snap.stanford.edu/data/wiki-Vote.html), and two days of the Gnutella file-sharing network ([4 August](https://snap.stanford.edu/data/p2p-Gnutella04.html) and [8 August 2002](https://snap.stanford.edu/data/p2p-Gnutella08.html)).

**The prediction was that $K_0$ would not recognise a real network. It was wrong for one of the four.** The email network needs exactly 3 generators at all 25 primes below 100.

**Statement.** For this network $K\cong\mathbb Z^3\oplus T$, with $T$ finite and without $p$-torsion for $p<100$.

*Proof (with computer).* Let $\rho_i$ be row $i$ of $I-M$, nodes numbered as in the file. In the component, node 697 writes to itself and to 5; so do 716 and 763. Node 567 writes to itself and 843, node 620 to itself and 290, node 843 to 290 only. Hence $\rho_{697}=\rho_{716}=\rho_{763}=-\epsilon_5$ and $\rho_{567}-\rho_{620}+\rho_{843}=-\epsilon_{843}+\epsilon_{290}+(\epsilon_{843}-\epsilon_{290})=0$, with $\epsilon_j$ the basis vectors. These are three independent integer relations, so the free rank of $K$ is at least 3. The corank modulo $p$ is the free rank plus the number of cyclic factors of the $p$-torsion; it is 3 for every $p<100$. ∎ (The program checks the relations over the integers.)

*What it means.* Take a person who wrote to themselves and, inside this component, to one other person. If a copy waits at the first, forwarding it leaves a copy there and adds one at the other, so copies at the other count as nothing in $K_0$. Three people have this relation with the same person, 5; that gives two of the three relations. The third needs 567, 620 and 843. This is a real trait of the data, but a small one: self-addressed emails are common (591 of 803 people), and the whole effect comes from the links of six.

*Checks made after seeing this.*
* Without the self-addressed emails the generators at $2,3,5,7,97$ are $1,0,1,0,0$: nothing unusual.
* In 200 copies with the same numbers of outgoing and incoming links, reconnected at random, the counts follow the random law (at 3: 110, 86, 4 copies with 0, 1, 2 generators; the law gives 112.0, 84.0, 3.9).
* The other three networks together show 10 primes with a generator; chance gives $6.6\pm2.1$.

So $K_0$ saw exact coincidences in the links, not a general signature of real networks.

## EXP-010 — Equal spectrum, different group

![Spectra](charts/en/exp010.svg)

THM-024 has one pair of networks with the same spectrum and different $K_0$. How common is that? Among all 2,689,599 connected networks with two nodes and at most 40 links per pair (not a single cycle), there are 108,716 spectra, and 14,302 of them (13.2%) contain networks with different groups. The share grows with the bound, as predicted, though not at every step. With three nodes and at most 3 links per pair it is 464 of 4,352 (10.7%). Whether it has a limit is not known here.

## EXP-011 — Primes and group algebras

![Primes](charts/en/exp011.svg)

For an odd prime $\ell$, $K_0(\mathbb F_2[C_\ell])\cong\mathbb Z^r$ with $r=1+(\ell-1)/\mathrm{ord}_\ell(2)$ (THM-011). The smallest value $r=2$ means that 2 is a primitive root modulo $\ell$. It happens for 248,491 of the 664,578 odd primes below $10^7$: 37.391%. Artin's conjecture predicts 37.396%. The conjecture is open; it follows from the generalized Riemann hypothesis (Hooley, cited from general knowledge, no pinpoint). This agreement is evidence, not proof. The distribution of the other ranks is in `results/exp011-ranks.csv`.

## EXP-012 — How many semisimple rings

![Semisimple rings](charts/en/exp012.svg)

A finite semisimple ring is a product of matrix rings over finite fields. The number of those with $N$ elements depends only on the exponents in the factorization of $N$ (OEIS A038538, matched in EXP-007). Up to $N=10^7$ the mean is 2.4938; the limit is $\prod_{km^2\ge2}\zeta(km^2)=2.4996\ldots$

## Limits

- Simulations are evidence. Only the statement in EXP-009 has a proof, and it is self-reviewed.
- Four networks were chosen for size and availability, not at random. They say nothing about real networks in general.
- $K_0$ of a network concerns copies that are counted exactly (THM-024), not opinions or influence.

## Code

| File | Content |
|---|---|
| `src/linear.rs` | rank modulo $p$, Smith invariants of small matrices |
| `src/networks.rs` | EXP-008, 009, 010 |
| `src/numbers.rs` | EXP-011, 012 |
| `src/report.rs`, `src/chart.rs` | CSV files and charts |
| `src/random.rs` | the seeded generator (SplitMix64) |

Tests compare the rank with a direct count of the kernel and with Smith invariants, the ranks of $K_0(\mathbb F_2[C_\ell])$ with cyclotomic cosets for $\ell<2000$, and the ring counts with OEIS.
