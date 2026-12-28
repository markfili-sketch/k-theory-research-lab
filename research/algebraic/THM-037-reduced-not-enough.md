# THM-037 — a finitely generated domain whose $SK_1$ is not finitely generated

| Id | Statement | Kind | Proof | Review |
|---|---|---|---|---|
| THM-037 | $T=\mathbb F_p[x,t^2,t^3,y,y^{-1}]$ is a finitely generated domain and neither $K_1(T)$ nor $SK_1(T)$ is finitely generated | deduction | complete modulo two cited theorems | AI review (review 8) |

**Why.** By THM-034 and THM-035, for $R$ commutative and finitely generated over $\mathbb Z$, $K_1(R)$ is finitely generated iff the additive group of the nilradical and $SK_1(R_{\mathrm{red}})$ are. All the failures of THM-030 come from the nilradical. This example shows that the condition on $SK_1$ can fail as well.

**Cited inputs.** Units–Pic sequence of a Milnor square, Weibel I Theorem 3.10; fundamental theorem $K_1(A[y,y^{-1}])\cong K_1(A)\oplus K_0(A)\oplus NK_1(A)^2$, Weibel III Theorem 3.6 (search log entry 31).

**Proof.** Let $B=\mathbb F_p[x,t]$, $I=t^2B$, $A=\mathbb F_p[x,t^2,t^3]$. Then $I\subset A$, $A/I=\mathbb F_p[x]$, $B/I=\mathbb F_p[x][t]/(t^2)$, and $\mathrm{Pic}(B)=\mathrm{Pic}(A/I)=0$. So $\mathrm{Pic}(A)$ is the quotient of $(B/I)^\times=\mathbb F_p^\times\times(1+t\,\mathbb F_p[x])$ by the images of $B^\times=\mathbb F_p^\times$ and $(A/I)^\times=\mathbb F_p^\times$, that is, $\mathrm{Pic}(A)\cong(\mathbb F_p[x],+)$, which is not finitely generated. The determinant $K_0(A)\to\mathrm{Pic}(A)$ is onto, and $K_0(A)$ is a direct factor of $K_1(A[y,y^{-1}])=K_1(T)$. So $K_1(T)$ is not finitely generated. $T^\times$ is (THM-033), and $K_1(T)\cong T^\times\times SK_1(T)$. ∎

**What it does not say.** $T$ is not normal, hence not regular. No claim that dimension 3 is minimal. No claim of novelty. Not formalized: Mathlib has neither theorem used here in the needed form, as far as we know (not searched systematically).

The note `papers/k1-finite-generation/main.tex` puts THM-031 to THM-037 together for an outside reader.
