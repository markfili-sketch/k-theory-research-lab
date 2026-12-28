# Independent proofs (written before opening the repo)

## THM-024
Put D = M - I (rows r_i - e_i). Firing vector s in N^n takes x to x + sD. Class in K(E) is invariant, so "meet => equal class".
Edge cases: a single node with no loop (if admitted as strongly connected): firing deletes, K=0, everything meets at 0: true but
degenerate. Otherwise every out-degree is >=1; since E is strongly connected and not a cycle some node has out-degree >=2
(all out-degrees 1 + strong => cycle). The nonzero hypothesis is needed: 0 reaches only 0, while [x]=0 with x != 0 happens.
**Growth.** From x != 0 one reaches x' >= N(1,...,1) for any N: a token can be walked along any path (firing at i removes one token
at i, adds r_i >= e_j for an edge i->j; other tokens only gain). Walk one to a node of out-degree >=2, fire: total grows, never falls.
When total >= nN assign N tokens to each node and walk them there.
**Converse.** Let y - x = cD, c=a-b, a,b>=0, so x+aD = y+bD. The trap: one may not simply enlarge x and y separately and then use c,
because c changes with the enlargement. Repair: M irreducible, spectral radius rho>1 (irreducible nonneg. integer, not a permutation),
left Perron vector u>0, uD=(rho-1)u>0; approximate rationally and clear denominators: f in N^n, f>0, fD>=1 entrywise.
Let x reach x'=x+sD, y reach y'=y+s'D with x',y' >= f + 1. Pick k0 with g=a+k0 f-s>=0, g'=b+k0 f-s'>=0. From x' fire f (legal as x'>=f,
order irrelevant when supply >= f), k' times, the configuration grows, until it is >= g; fire g. Same for y, same k'. Ends:
x+(a+(k0+k')f)D = y+(b+(k0+k')f)D. QED (Alternative: nonzero part of the graph monoid is a group, plus confluence.)
**Example.** both charpoly t^2-4t-1. I-A=-(2 2;2 0): gcd 2, det -4 => (Z/2)^2. I-B=(-3 -1;-1 1): b=a, 4a=0 => Z/4, both nodes generators.
3e_i-e_i=2e_i is 0 in the first and nonzero in the second. So can meet / never.

## THM-025
Hom_K(-,V) with post-composition: V≅V⊕V gives R=Hom(V,V)≅Hom(V+V,V)=R^2, left modules. Thus R≅R^n (n>=1), every f.g. projective is Re, e=e^2;
Re≅Rf iff u in eRf, v in fRe with uv=e, vu=f iff im e≅im f iff ranks equal. Rank in N∪{∞}, all occur, additive, [R]=∞ absorbing.
[P]+[R]=[R] => K_0=0.

## THM-026
(a) unital maps; an idempotent matrix and an iso (two matrices, finitely many equations) live at a finite stage.
(b) K_0(M_k)=Z[S_k], [M_k]=k[S_k], S_k -> l S_{kl}; so K_0 = union of (1/m!)Z = Q, [R]->1.
(c) R->k residue field, K_0(k)=Z, splits Z->K_0(R), 1->[R]. Z not a summand of Q (divisible) nor of a finite group; 0 excluded. Zero ring: 0.
(d) R≅R^{n+1} gives n[R]=0; exact group is cited. n>=1; n=1 gives 0.

## THM-027
T+R=R^3. If free: rank 2, nowhere zero field, contradiction hairy ball. c_1(L)=±2 (Euler number); stably free => det: L trivial => c_1=0. contradiction.
T_C = L + Lbar, c_1=0, rank 2 bundles on S^2 classified by pi_1 U(2)=Z=c_1: trivial.
X^2=-p, pX=Xp=X, (∓i)^2X^2=p => q_±^2=(2p∓2iX)/4=q_±. (vq_+)X = v(X+ip)/2 = i vq_+. v->(v-iJv)/2 is C-linear T,J -> +i eigenbundle, iso.

## THM-028
(a) g in E_n central, commute with e_{i,n+1}(1), i<=n: gE_{i,n+1}=E_{i,n+1}g=E_{i,n+1} => column i of g is e_i => g=1. Stable group only
(finite E_n may have centre, e.g. -1).
(b) g generator of F_q^*. {g,g} generates; {a,-a}=1 (from Steinberg, a!=1; trivially a=1) => {g,g}={g,-1}, square trivial; q even: -1=1 done. q odd: in F_q\{0,1}
(q-1)/2 nonsquares, (q-3)/2 squares; a->1-a permutes => nonsquare a with 1-a nonsquare; {g,g}^{odd}=1. q=3: a=2=1-a. q=2: trivial group.

## THM-037
A=F_p[x,t^2,t^3] in B=F_p[x,t], c=t^2B; A/c=F_p[x], B/c=F_p[x][t]/t^2. Units: B*=F_p*, (A/c)*=F_p*, (B/c)*=F_p* x (1+tF_p[x]);
Pic B=Pic F_p[x]=0. Pic A≅(F_p[x],+), not f.g. K_0(A)->Pic A onto, K_0(A) summand of K_1(T), so K_1(T) not f.g.
T a f.g. domain, T* f.g., K_1(T)=T*+SK_1(T) => SK_1(T) not f.g. (T is not normal.)
