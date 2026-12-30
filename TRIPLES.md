# Exact three-way intersection counts for prescribed colours

Author: MaxwellLaw. The author, MaxwellLaw, used AI as an assistive tool.

This is a written necessary condition for [Erdős 835](https://www.erdosproblems.com/835).
It requires **no symmetry assumption**. It also holds for any list of
pairwise disjoint Steiner systems $S(k-1,k,2k)$, with repetitions of
a chosen system allowed in a query. The three-way counts are determined
even when the rest of a partition is unknown.

## Statement

Let $k$ be positive and even, $p=k+1$ and $N=\binom{2k}k$. Choose
three colour names $a,b,c$. Count ordered triples of blocks $A,B,C$
of those respective colours. A table $x=(x_0,\ldots,x_7)$ specifies
how many ground points have membership bits $1_A+2\,1_B+4\,1_C=i$.
Each of the three one-bit margins is $(k,k)$. Write

$$
T=\frac{(2k)!}{\prod_i x_i!},\quad
d=(x_1+x_5,x_1+x_3,x_2+x_3),\quad
R_j=\frac{(-1)^{d_j}T}{\binom{k}{d_j}},\quad S=\sum_j R_j .
$$

Here $j$ runs over AB, AC, BC and the distances count points in the
first block of the pair but outside its second. Introduce eight
indeterminates $u_i$ and let $\Delta$ be the discriminant in $z$ of

$$
\det\left(
\begin{pmatrix} u_0 & u_1 \\ u_2 & u_3 \end{pmatrix}
+z\begin{pmatrix} u_4 & u_5 \\ u_6 & u_7 \end{pmatrix}
\right).
$$

Set $L=N[u^x]\Delta^{k/2}$. Then the requested number is

| Colour pattern | Number of ordered triples |
|---|---|
| All the same | $(T+kS+k(k-1)L)/p^3$ |
| Exactly the pair $j$ equal | $(T+pR_j-S-(k-1)L)/p^3$ |
| All distinct | $(T-S+2L)/p^3$ |

These are counts for **particular** named classes. They include repeated
blocks where the table permits them.

## Proof

Write $g_a(A)=p\,1_{\{A\text{ belongs to }a\}}-1$ on the middle layer
and extend by zero to all other subsets. At every $(k-1)$-set its
extension sum is zero, by the Steiner property. A single class has
$N/p$ blocks by double counting. In each $(k+1)$-set at most one of
its deletions can belong to the class, and counting all inclusions
gives exactly one on average. Thus the sum on deletions is also zero.

The tensor with coefficients $g_a$ in the binary word basis of
$(\mathbb C^2)^{\otimes 2k}$ is fixed by the simultaneous action of
$\mathrm{SL}_2$. In detail, replacing a single bit 1 by 0 and summing
over slots gives the extension sum as the output coefficients.
Replacing a single 0 by 1 gives the deletion sum. These operators
annihilate the tensor. Their exponentials are the two simultaneous
elementary shears because operators on distinct slots commute. The
two shear families generate $\mathrm{SL}_2$ by elimination.

For fixed $A$, sum $g_b(B)$ over blocks of the ambient middle layer
with $|A\setminus B|=d$. This gives
$(-1)^d\binom{k}d g_b(A)$. Indeed the sum of $g_b$ on all supersets
of any proper subset of A is zero by iterating extension sums, and
inclusion-exclusion gives $(-1)^d g_b(A)$ for each exact intersection
of size $k-d$. At fixed table the number of choices for the third set
given the pair depends only on the pair distance by relabelling.
There are $\binom{k}d^2$ choices of the second set at this distance.
Since the average of $g_a g_b$ on the same block is $k$ for equal
names and $-1$ otherwise, the pair terms in the table sum are
$kR_j$ or $-R_j$.

For the three-centred term form the polynomial

$$
P(u)=\sum_{A,B,C}g_a(A)g_b(B)g_c(C)
\prod_{s=1}^{2k}u_{1_A(s)+2\,1_B(s)+4\,1_C(s)}.
$$

The sum ranges over all ordered middle-layer triples. This contracts
the three fixed tensors against the same eight-entry array at each
slot. It is invariant under independent determinant-one changes of
basis in each of the three bit directions. Consequently
$P(u)=P(e)\Delta(u)^{k/2}$, where $e$ has entries 1 at 0 and 7 and zero
elsewhere. This is the classical Cayley invariant calculation, see
[Bremner, Bickis and Soltanifar](https://arxiv.org/abs/1106.5068).

Here is a direct justification for this particular application.
The discriminant transforms under three invertible two-by-two
matrices by the square of the product of their determinants. Two
matrices act by row and column operations on the pencil, and the
third changes variables in the homogeneous binary quadratic.
The degree-$2k$ invariant P transforms by the k-th power of that same
product, by splitting each matrix over the complex numbers into a
scalar and a determinant-one matrix. When the discriminant is
nonzero there are two distinct singular directions of the pencil.
The corresponding matrices are nonzero of rank one, since a zero
matrix would force a repeated root. Their left factors are independent
and so are their right factors, or every matrix in the pencil would
be singular. Taking these two slices and independent bases on both
sides therefore gives e. Since $\Delta(e)=1$ and k is even, the
identity follows off the discriminant locus, hence everywhere by
polynomial identity.

At e only $A=B=C$ contributes. Using disjointness and class sizes,
$P(e)/N$ equals $k(k-1)$, $-(k-1)$ or 2 for the three patterns in
the table, respectively. Finally expand the three indicators as
$(1+g)/p$. The one-centred sums vanish because each marginal is
uniform on all blocks. The constant term contributes T. Adding the
pair and triple terms proves all five counts.

## Why the denominators always cancel

**For every odd prime $p=k+1$ and every admissible table, all five
displayed quotients are integers, whether or not any design exists.**
Thus testing integrality of these particular global counts cannot
exclude a prime parameter.

First $N$ has exactly one factor p by its factorial formula. Each
$\binom{k}d$ is prime to p. Also $R_j$ is an integer: one may choose
the first two sets of the corresponding pair in
$N\binom{k}{d_j}^2$ ways and the number of completions to x is
constant. In particular $p\mid T$ and $p\mid R_j$. Modulo $p^2$ the
three $R_j$ are congruent to T, since
$\binom{p-1}d\equiv(-1)^d\bmod p$.

To see the stronger cancellation, work in the rationals with
denominators prime to p. Fix any k-set W and define

$$
g(A)=-\frac{(-1)^d}{\binom{k}d},\qquad
d=|A\setminus W|,\qquad w(A)=(1+g(A))/p .
$$

These w are p-integral by the same binomial congruence.
The extension sums of g vanish: at a $(k-1)$-set with r points outside
W they are $(r+1)g_r+(k-r)g_{r+1}=0$. Complementation preserves g
since k is even, hence deletion sums vanish as well. In particular
$\sum_A g(A)=0$, and

$$
\sum_A g(A)^2=\sum_{d=0}^k 1=p,\qquad
\sum_A g(A)^3=-\sum_{d=0}^k\frac{(-1)^d}{\binom{k}d}.
$$

Use g in all three slots of the same invariant argument. The
expansion of $p^3\sum_{x(A,B,C)=x} w(A)w(B)w(C)$ gives the congruence

$$
T+\frac{p}{N}S+H\sum_A g(A)^3 \equiv 0\pmod {p^3},
\qquad H=[u^x]\Delta^{k/2}.
$$

The rational coefficient $p/N$ has no p in its denominator.
On the diagonal of equal blocks the identity is

$$
N+3p+\sum_A g(A)^3=\sum_A(1+g(A))^3\equiv0\pmod {p^3}.
$$

Consequently

$$
T-L + (p/N)(S-3L)\equiv0\pmod {p^3}.
$$

Write $r=p/N$. We have $N/p=\binom{2p-1}{p-1}/(2p-1)$, which is
$-1\bmod p$ by expanding the binomial product. So $r\equiv-1\bmod p$.
Since $S\equiv 3T\bmod p^2$ and $p$ divides T and L, reduction of
the last congruence modulo $p^2$ gives $-2(T-L)\equiv0\bmod p^2$.
Hence $R_j\equiv T\equiv L\bmod p^2$ for each j. This reasoning only
cancels 2 and applies also at $p=3$.

Now the numerator for distinct names is
$(T-L)-(S-3L)$, divisible by $p^3$ because $(1+r)(S-3L)$ is.
The two-equal numerator differs from it by $p(R_j-L)$. The all-equal
numerator differs from the distinct one by
$p(S-3L)+p^2L$. This proves the claim.

## Reproduction and limitations

[TripleArithmetic.lean](TripleArithmetic.lean) checks the integer
cancellation step. Its q denotes N/p. Multiplying the congruence for
T−L by q gives the input to `table_square` and `triple_divisibility`.
The remaining inputs are the lower-power congruences above. The
construction of the invariant, the table counts and the derivation of
those inputs are written mathematics outside these Lean lemmas.

Run `python3 check_triples.py` to build the discriminant polynomial
from the determinant pencil, generate tables independently by margins,
and check all five patterns using integers. The checks include the
weighted sum at every table, the total for each colour pattern, and
the zeros forced by equality, complementation and adjacency.
For the following parameters the remaining counts are strictly positive.

| k | 10 | 12 | 16 | 18 | 22 | 28 | 30 |
|---|---|---|---|---|---|---|---|
| Tables | 876 | 1617 | 4401 | 6700 | 13872 | 33825 | 43776 |

At k=4 and 6 some further counts vanish. In particular the pattern
with one prescribed equal pair has zero count at the two tables
supported on one parity of the three bits, with each occupied cell
of size k/2. The check does not infer nonexistence from these zeros.

Direct cross-checks use all five patterns of the k=2 colouring,
the affine binary planes on eight points for one k=4 class, and
the 132 hexads of the small Witt design for one k=6 class. For the
last example the script generates the supports from the
[Paley-5 ternary Golay construction](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Data/Code/TietavainenPerfectCodesAndGolay/TernaryGolay.html).
It verifies the Steiner property before computing the intersection
histograms by direct enumeration. The single-class examples supply
no partition at k=4 or k=6.

The [research overview](https://erdosproblems.ai/wiki/research/erdos_835)
gives the two-block counts. The formula here resolves a different
aggregate, for three prescribed names and all eight membership cells.
This note makes no priority claim. Integrality alone is automatic for
the prime parameters. [The sign proof](POSITIVITY.md) establishes nonnegativity and the
exact zero pattern for every even k ≥ 16. Realizability as a joint
colouring and the original existence question remain unresolved.
