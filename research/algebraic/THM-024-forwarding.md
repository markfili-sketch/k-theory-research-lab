# THM-024 — What $K_0$ decides about forwarded messages

| Field | Value |
|---|---|
| Kind | known result (graph monoids, REF-013 Lemma 4.3 and Remark 6.7); the reading in terms of forwarded copies and the comparison of $A$ and $B$ are ours, with no claim of novelty |
| Proof | complete, elementary |
| Review | self-review |
| Formalization | none |
| Evidence | EXP-006: search and $K_0$ agree on all 182 pairs of starts tried |
| Depends on | nothing else in this repository |

## Question and answer

$$A=\begin{pmatrix}3&2\\2&1\end{pmatrix},\qquad B=\begin{pmatrix}4&1\\1&0\end{pmatrix}$$
have the same characteristic polynomial $x^2-4x-1$, hence the same entropy, the same number of closed walks of every length and the same $\det(I-M)=-4$. But $\mathrm{coker}(I-A)\cong(\mathbb Z/2)^2$ and $\mathrm{coker}(I-B)\cong\mathbb Z/4$. Can the difference be said in plain words?

**Yes, for copies that are forwarded and counted. No, for people who are informed or convinced** (§Limits).

> Start with one copy of a message at a node, or with three copies at the same node. Everybody forwards by the rules of the network, in any order. Can the two stories ever arrive at exactly the same situation?
> In network $A$: yes, from either node. In network $B$: never.

## Conventions

$E$ is a finite directed graph with nodes $1,\dots,n$ and $M_{ij}$ edges $i\to j$. Assume $E$ is strongly connected and is not a single cycle. A *configuration* is $x\in\mathbb N^n$: $x_i$ copies wait at node $i$. *Forwarding* a copy at $i$ (allowed if $x_i\ge1$) removes it and puts $M_{ij}$ copies at each $j$: $x\mapsto x-e_i+r_i$, with $r_i$ the $i$-th row of $M$. Write $x\to y$ if $y$ is obtained from $x$ by finitely many forwardings. Put
$$K(E)=\mathbb Z^n/\langle e_i-r_i\rangle=\mathrm{coker}(I-M^{T}).$$
As a group it is isomorphic to $\mathrm{coker}(I-M)$ (same Smith form). It is $K_0$ of the Leavitt path algebra of $E$ (REF-013, Theorem 3.5, cited, not used in the proof).

For chains of thoughts, read "copy" as "open thought" and "forwarding" as "a thought is replaced by the thoughts it opens".

## Statement

For nonzero configurations $x,y$: there is a configuration $z$ with $x\to z$ and $y\to z$ **if and only if** $[x]=[y]$ in $K(E)$.

## Proof

*Only if.* Each forwarding changes $x$ by $r_i-e_i$, which is $0$ in $K(E)$.

*If.*
1. *Diamond.* If $x$ goes to $x'$ by forwarding at $i$ and to $x''$ by forwarding at $j\ne i$, then $x'$ can still forward at $j$, $x''$ at $i$, and the results coincide; if $i=j$ then $x'=x''$. Hence, by induction on the numbers of steps, two configurations reachable from one configuration have a common successor. So "$x$ and $y$ have a common successor" is an equivalence relation $\sim$, and it is compatible with addition. Let $S$ be the set of classes of nonzero configurations. It is closed under addition, since every node has an outgoing edge and so a nonzero configuration never becomes $0$.
2. *From any node one can get any node and something more.* Given $i,j$: follow a closed path from $i$ through every node and ending at $j$, always forwarding the copy that travels. Some node on it has at least two outgoing edges, because $E$ is strongly connected and not a cycle; there an extra copy is left behind. So $e_i\to e_j+c$ with $c\ne0$. Repeating with a copy taken from $c$, for every nonzero $a$ and every $b$ there is $c\ne0$ with $a\to b+c$.
3. *$S$ is a group.* By step 2, for all $a,b\in S$ the equation $a=b+c$ has a solution in $S$. A nonempty commutative semigroup with this property is a group.
4. *$S\cong K(E)$.* The homomorphism $\mathbb Z^n\to S$, $e_i\mapsto[e_i]$, kills $e_i-r_i$ and so factors through $\psi:K(E)\to S$. By "only if", $\varphi:S\to K(E)$, $[x]\mapsto[x]$, is well defined. On nonzero configurations $\psi\varphi=\mathrm{id}$, so $\varphi$ is injective, which is the claim. ∎

## The two networks

| | $A$ | $B$ |
|---|---|---|
| $K$ | $(\mathbb Z/2)^2$ | $\mathbb Z/4$ |
| what never changes | the parity of the copies at node 1, and the parity at node 2 (since $A\equiv I$ mod 2) | the total number of copies mod 4 (the rows sum to $5$ and $1$) |
| one copy and three copies at node 1 | meet: $(1,0)\to(3,2)\to(5,2)$ and $(3,0)\to(5,2)$ | never meet: $1\not\equiv3$ mod 4 |
| one copy at node 1 and one at node 2 | never meet | meet: $(0,1)\to(1,0)$ |

In $A$ two copies at one node leave no trace; in $B$ only four do. In both networks the starts fall into exactly four classes.

**The spectrum cannot see this.** It gives the *number* of classes, $|\det(I-M)|=4$ for both. The answers in the table differ although all spectral data agree, so no function of the spectrum gives them.

## Do simpler quantities suffice?

For these two matrices, yes. The gcd of the entries of $I-M$ is $2$ for $A$ and $1$ for $B$, and for $2\times2$ matrices this gcd and $|\det|$ determine the group. But the gcd is the first Smith invariant factor, so it is part of $K_0$ and not a rival explanation, and it is not stable under a change of description: if one edge $1\to1$ of $A$ is delayed by an extra node, the gcd becomes $1$ while the group remains $(\mathbb Z/2)^2$ (EXP-006). The parities in the table are likewise homomorphisms $K(E)\to\mathbb Z/m$. Computing them needs only elementary arithmetic; no theorem of K-theory is required.

## Limits

1. **Copies, not people.** If two copies at a node count as one ("this person already knows"), then $2[e_i]=[e_i]$, so $[e_i]=0$ for all $i$ and the group is trivial. For the question "who has been informed" the invariant vanishes. This covers rules where hearing something twice from one source is the same as hearing it once; threshold rules in addition are not linear.
2. **Exactness.** The rule is fixed and nobody forgets. Losing one copy at $i$ changes the class by $-[e_i]$, which is nonzero for every node of $A$ and of $B$.
3. The class is a statement about what can be reached, not about speed, size or probability.

So $K_0$ is the full list of checks that exact forwarding cannot change. That suits systems with exact counting (logs, ledgers, protocols). We have no evidence that it describes the spread of beliefs, and limit 1 is a reason to expect that it does not.

## Relation with Franks' theorem

Franks (REF-012; statement checked in REF-014, Theorem 2.20) compares two *networks*: for irreducible matrices whose shifts are not a single orbit, the shifts are flow equivalent iff the groups $\mathrm{coker}(I-M)$ are isomorphic and the signs of $\det(I-M)$ agree. So $A$ and $B$ are not flow equivalent. THM-024 compares two *starts in one network*, and is what gives the elements of the group a meaning.
