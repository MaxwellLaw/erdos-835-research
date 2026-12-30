# Conditional positive semidefiniteness for every even k ≥ 16

Author: MaxwellLaw. The author, MaxwellLaw, used AI as an assistive tool.

The [prescribed-colour triple formula](TRIPLES.md), divided by each
table size T, defines probabilities on each ordered triple of blocks.
They pass the following stronger consistency test. **After fixing a
colour at any one block, the conditional covariance matrix of all
block-colour indicators is positive semidefinite.** This holds
simultaneously for the full palette, with no symmetry required of a
putative solution. The result concerns a relaxation. It gives neither
a distribution on whole colourings nor a general test involving four
blocks.

## The moments

Let $p=k+1$, $N=\binom{2k}k$ and $V$ be the k-subsets of a 2k-set.
For $B,C\in V$ set $R(B,C)=(-1)^d/\binom{k}d$, where
$d=|B\setminus C|$. Fix $A\in V$ and put

$$
K_A(B,C)=\frac{N}{T}[u^x]\Delta^{k/2}
$$

for the membership table x of $(A,B,C)$. Take colours indexed by
$1,\ldots,p$, let $J$ be the all-ones matrix, and set
$G=pI-J$. Define $D_{abc}$ to be $k(k-1)$ for equal colours,
$-(k-1)$ when exactly two agree, and 2 otherwise. These are the
third moments of $g_a=p\,1_{\{X=a\}}-1$ for a single uniform colour X,
so summing over any one colour index gives zero. The three-way
prescription is

$$
p^{-3}\left(1+G_{ab}R(A,B)+G_{ac}R(A,C)+G_{bc}R(B,C)
+D_{abc}K_A(B,C)\right).
$$

Every entry is nonnegative by [the sign proof](POSITIVITY.md).
Summing over one colour gives the corresponding pair marginal,
independently of the dropped block. In particular a block has uniform
colour. Repeated blocks have the required diagonal support.
Only moments of up to three positions are being used.

## Two operators

Write H for the space of functions on V with zero extension sums at
each $(k-1)$-set. The projector onto H is $R/p$: each column is
in H by the binomial recurrence, and the shell-sum formula in
[TRIPLES.md](TRIPLES.md) shows that R acts on H as p times the
identity. Its trace gives $\dim H=N/p$.

The columns of $K_A$ also belong to H. Here is one way to verify
this without assuming any colouring exists. For $f\in H$ the deletion
sums are zero too. The two incidence operators D (remove one) and U
(add one) are adjoints, and their commutator $DU-UD$ is zero on
the middle layer by counting two-step paths. Hence
$\|Uf\|^2=\|Df\|^2=0$. Thus the invariant proof of the triple
formula applies to any three functions in H. Use the same
$f(B)=R(W,B)$ in all slots for fixed W. Its diagonal cubic sum is
$\sum_{j=0}^k(-1)^j/\binom{k}j>0$, since the two endpoints give 2
and the other k−1 terms each have magnitude at most $1/k$.
Averaging $f(A)f(B)f(C)$ over simultaneous permutations gives that
cubic sum times $K_A(B,C)/N$: the orbits are precisely the tables.
Every summand as a function of C belongs to H. Symmetry now shows
that $K_A$ vanishes on $H^\perp$. Also $K_A(B,B)=R(A,B)$ by the
equal-block discriminant calculation.

## Decomposition with A fixed

We give details to account for all eigenvalues. On subsets of one
k-point half let $D,U$ be the down and up operators as above. On
level i we have $DU-UD=(k-2i)I$ since off-diagonal contributions
cancel. Thus U is injective for $i<k/2$ by the norm identity.
For $0\le t\le k/2$ the space $W_t$ of level-t vectors killed by D
has dimension

$$
d_t=\binom kt-\binom k{t-1},
$$

where the second binomial is zero at t=0. For a unit vector $w\in W_t$
write $w_j=U^jw/j!$ and $n=k-2t$. The commutator gives
$Dw_j=(n-j+1)w_{j-1}$ for $j\ge1$ and
$\|w_j\|^2=\binom nj$ for $0\le j\le n$, with $w_{n+1}=0$.

All chains formed from orthonormal bases of the $W_t$ are mutually
orthogonal at a common level, by moving U to its adjoint until one
side is killed or both reach the initial vectors. They fill level i
since the dimensions for $t\le\min(i,k-i)$ sum to $\binom ki$.

For clarity, their initial spaces are irreducible and pairwise
inequivalent under the symmetric group on a half. At level $k/2$
any commuting matrix is constant on pairs with the same intersection
size, so the space of commuting matrices has dimension $k/2+1$.
The projections onto the orthogonal chain spaces already give that
many independent matrices. A proper invariant summand would produce
an extra projection, and an equivalence would produce a nonzero
off-diagonal block. This argument works over the complex numbers.

Apply this decomposition to A and its complement. For a pair of
chains starting in degrees t and u, write $n=k-2t$ and $n'=k-2u$.
The middle layer in their tensor product has indices
$i+j=(n+n')/2$. If $n>n'$, the smallest possible i is positive,
and its down coefficient forces the first coordinate to vanish in
any vector killed by D. The other coefficients vanish successively.
Interchanging halves treats $n<n'$. At equal degree the kernel is
one-dimensional per pair of chains, spanned by

$$
\sum_{j=0}^n \frac{(-1)^j}{\binom nj}\,w_{n-j}\otimes w'_j.
$$

Indeed adjacent coefficients cancel under the down operator, and
this recurrence determines all coordinates. Every summand has norm
one. Thus H splits into spaces $H_t$ of dimensions $d_t^2$. Each
has equal squared mass on every shell of distance t through k−t
from A for every unit vector in it, by orthogonality of the chains.

The product of the two point permutation groups acts on $H_t$ as
the tensor product of the two initial spaces. A commuting operator
must be scalar there and cannot mix distinct t. To see this, take
matrix entries in the second factor. The resulting maps in the first
factor are zero between different types and scalar for the same type
by the middle-level commutant calculation. Commuting with the second
factor then forces a scalar there too.

## Spectrum and conditional covariance

In particular $K_A$ acts on $H_t$ by some scalar $\lambda_t$.
The trace restricted to the diagonal positions at distance j from A
can be computed two ways. For $0\le j\le k/2$,

$$
(-1)^j\binom kj
=\sum_{t=0}^j\frac{\lambda_t d_t^2}{k-2t+1}.
$$

The left side uses $K_A(B,B)=R(A,B)$. The right side uses the
equal shell masses of the projections. Subtracting consecutive
identities, starting with a zero previous trace at j=0, gives

$$
\lambda_t=\frac{p(-1)^t}{d_t}.
$$

Now condition on the colour at A being a. Let $v=G e_a$ and
$r=R(\,\cdot\,,A)$. In the block-colour coordinates $g_b$ the
conditional mean is $r\otimes v$ and the conditional covariance is

$$
R\otimes G+ K_A\otimes(vv^\top-G)
-rr^\top\otimes vv^\top .
$$

This follows directly by summation, since
$D_{abc}=v_bv_c-G_{bc}$. The indicator covariance is this matrix
divided by $p^2$. The constant colour direction and $H^\perp$ give
zeros. We have $\|v\|^2=pk$, $r$ spans $H_0$ by symmetry and
$\|r\|^2=p$. On $H_0$ the subtraction cancels the remaining
second moment exactly. On $H_t$ for $t\ge1$, the indicator
covariance has the following eigenvalues.

| Colour direction | Eigenvalue | Multiplicity in this block |
|---|---|---|
| Along v | $1+(k-1)(-1)^t/d_t$ | $d_t^2$ |
| Orthogonal to v and the constants | $1-(-1)^t/d_t$ | $(k-1)d_t^2$ |

For t=1, $d_1=k-1$ and the first value is zero. For
$2\le t\le k/2$ the ratios
$d_{t+1}/d_t=(k-t+1)(k-2t-1)/[(t+1)(k-2t+1)]$
decrease, so the minimum on this range is at an endpoint.
Here $d_2=k(k-3)/2>k-1$ and $d_{k/2}$ is the Catalan number
of index $k/2$, also larger than $k-1$ for $k\ge16$. The latter
follows at index 8 from 1430 and then by induction since the
successive ratio $2(2m+1)/(m+2)$ is greater than two for $m\ge8$.
Thus no further zero occurs. The rank is

$$
k(N/p-1)-(k-1)^2 .
$$

The moment matrix augmented by a constant coordinate is also positive
semidefinite by its Schur complement. The same calculation works for
every choice of A and a. This establishes feasibility of the stated
conditional tests, without extending the probabilities to four or
more distinct blocks.

## Checks and scope

Run `python3 check_spectrum.py`. It computes one signed matrix
action per t directly from discriminant coefficients on sample even
orders. For this calculation, inside each half mark t disjoint pairs.
Take the product of signed choices of one point per pair, times
the equal-degree chain on the remaining n points in each half.
The initial signed vector is killed by D, as the two choices
cancel. The divided up powers leave exactly one point per pair,
since choices including both cancel. Choose B with positive choices,
all remaining points of A and none of the remaining points outside A.
Its vector entry is 1. In C let l and h be the numbers of reversed
choices inside and outside, and let q residual points be taken
outside. The entry is $(-1)^{l+h+q}/\binom nq$ and the number of
choices is $\binom tl\binom th\binom nq^2$. This explains the
independent matrix-action sum in the script. It also checks the
trace equations and the rank. The proof is written mathematics,
outside the repository's Lean count.

For background on the two-point relaxation see
[the research overview](https://erdosproblems.ai/wiki/research/erdos_835).
This note only tests the conditional matrices displayed here. It
makes no claim for every higher-order semidefinite relaxation.
