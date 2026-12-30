# All three-block counts pass the sign test for even k ≥ 16

Author: MaxwellLaw. The author, MaxwellLaw, used AI as an assistive tool.

Use the notation of [the three-way formula](TRIPLES.md). This note
concerns the five *expressions*, without assuming the existence of a
colouring. They are nonnegative for all even $k\ge16$. A count is
zero exactly when some pair violates one of these rules.

* At distance 0 or k the two colours must agree.
* At distance 1 or $k-1$ they must differ.

Combined with automatic integrality for $p=k+1$ prime, this rules out
a strategy of rejecting any remaining prime parameter by the sign,
denominator or extra vanishing of one of the three-block counts.
It does not give a global colouring.

## Boundary tables

Write $k=2m$, $r_j=R_j/T$, $\ell=L/T$ and $r(d)=(-1)^d/\binom{k}d$.
Permuting the three slots or complementing a slot preserves the formula,
with the colour pattern permuted accordingly. This follows from the
symmetry of the discriminant (also immediate from its twelve terms)
and $r(k-d)=r(d)$.

If A and B coincide, the only surviving part of $\Delta^m$ is
$(u_0u_7-u_3u_4)^k$, hence $\ell=r(d_{AC})=r(d_{BC})$.
Substitution gives zero if their colours differ. If they agree,
the expressions divided by T are $(1+kr(d_{AC}))/p^2$ when all agree,
and $(1-r(d_{AC}))/p^2$ otherwise. This gives the exact claimed support.

Suppose now $d_{AB}=1$, with no distance 0 or k. Put $u=r(d_{AC})$
and $v=r(d_{BC})$. Then

$$
(k-1)\ell=-(u+v).
$$

Here are details. Set $P_i=u_i u_{7-i}$ for $0\le i\le3$ (the
subscripted variables refer to the discriminant). Only terms linear
in each of the two disagreement types AB=10 and AB=01 matter.
In $\Delta^m$ their sum is

$$
m(P_0-P_3)^{k-2}
\left[-2(P_0+P_3)(P_1+P_2)
+4(u_0u_3u_5u_6+u_1u_2u_4u_7)\right].
$$

If both differing points are outside C, then $d_{AC}=d_{BC}=d$ and
$x_0=k-d-1,x_3=d-1,x_4=d,x_7=k-d$. The coefficient is
$4m(-1)^{d-1}\binom{k-2}{d-1}$. Multiplying by
$\prod_i x_i!/(k!)^2$ gives $-2r(d)/(k-1)$. Complementing C covers
both inside. If only the point of A is inside C, write $d_{AC}=d$,
$d_{BC}=d+1$. Then $x_0=x_7=k-d-1,x_3=x_4=d$. The coefficient is

$$
-2m(-1)^d\left[\binom{k-2}d-\binom{k-2}{d-1}\right],
$$

which gives $-(r(d)+r(d+1))/(k-1)$. Exchanging A and B covers the
last case.

Substitution makes the all-equal and AB-only-equal counts vanish.
For the AC-only-equal case the numerator divided by T simplifies
to $p(1/k+u)$, and likewise with v for BC. The distinct-colour
numerator divided by T is $1+1/k-(1+2/(k-1))(u+v)>0$, since both
absolute values are at most $1/k$. This proves the boundary claim.

## A uniform bound on the interior

All three distances now lie in $[2,k-2]$. We will prove

$$
k^2|\ell| + 6/(k-1)<1. \tag{1}
$$

This suffices since $|r_j|\le2/[k(k-1)]$. In each numerator divided
by T the constant term is 1, the three pair coefficients have absolute
values at most k and the final coefficient has absolute value below
$k^2$.

Group the eight cells into complementary pairs. Each pair contains
one cell of even parity and one of odd parity. The difference between
the even and odd entries is the same for all four pairs: subtract the
three balanced bit-margin equations in pairs, or solve the four
differences with those three linear equations. By flipping a bit
if needed we can write the entries as $(a_i+t,a_i)$ with $t\ge0$ and
$\sum_i a_i=k-2t$. Pair distances and their complements are all six
numbers $t+a_i+a_j$ for $i<j$.

Replace the coefficients of $\Delta$ by their absolute values. The
resulting majorant is

$$
(P_0+P_1+P_2+P_3)^2+4E+4O,
$$

where E and O are the products of the four even and four odd variables,
respectively. In the m-th power, if O is chosen b times, E must be
chosen $b+t$ times. Put $s=t+2b$, $n=k-2s$. The remaining paired
powers have exponents $y_i=a_i-b\ge0$ with sum n. For fixed t each s
occurs at most once. After multiplication by the factorials from
$N/T$, this contribution to the majorant for $|\ell|$ is

$$
\frac{m!4^s n!}{(m-s)!\,b!\,(b+t)!\,(k!)^2}
\prod_{i=0}^3 \frac{(y_i+b)!(y_i+b+t)!}{y_i!}. \tag{2}
$$

For $16\le k<50$ even, [check_positivity.py](check_positivity.py)
exhausts (2) by exact integer arithmetic. For each $0\le t\le m$ it
generates the nondecreasing quadruples of nonnegative integers summing
to $k-2t$, retaining those with $a_0+a_1+t\ge2$. This suffices by
symmetry of (2). For each quadruple it sums the coefficients for
$b=0,\ldots,a_0$ and multiplies by the eight cell factorials.
The largest upper bound for the left side of (1) among these k is
$20757994/41409225$ at k=16.

## Tail proof for all even k ≥ 50

For $s\ge2$, compare (2) to the same expression at $b=0,t=s$
with the same $y_i$. The ratio is

$$
\binom{s}b\prod_i
\frac{(y_i+b)!(y_i+s-b)!}{y_i!(y_i+s)!}\le 2^s.
$$

Each factorial ratio is at most 1 by pairing the b factors in the
two rising products. We keep the binomial factor in this bound.
The new product $\prod_i(y_i+s)!$ is maximized by putting all n
in one cell: moving one unit from a smaller positive entry to a
larger one never decreases it. Thus (2) is bounded by

$$
C_s=\frac{m!8^s(k-2s)!(k-s)!(s!)^2}{(m-s)!(k!)^2}.
$$

The ratios $C_{s+1}/C_s=4(s+1)^2/[(k-2s-1)(k-s)]$ increase.
Consequently the sum of all terms with $s\ge2$ is at most
$C_2+(m-2)(C_3+C_m)$ by taking endpoints on $[3,m]$.

For $s=0$, the four $a_i$ sum to k and any two sum to at least
two. In particular the largest is at most $k-3$: the other three
sum to at least three. Thus $\prod_i a_i!\le (k-3)!\,3!$ by the same
unit transfers with this cap. This bounds (2) by
$6/[k(k-1)(k-2)]$.
For $s=1$, the four $a_i$ sum to $k-2$ and at most one is zero.
The product $\prod_i(a_i+1)!$ is maximized at $(k-4,1,1,0)$
up to order, again by transferring units while keeping three
entries positive. Formula (2) is then bounded by
$8/[k(k-1)^2(k-2)]$.

Even with the last estimate enlarged to $12/[(k-1)^2(k-2)]$,
the left side of (1) is bounded above by

$$
\frac6{k-1}+\frac{6k}{(k-1)(k-2)}
+\frac{12k^2}{(k-1)^2(k-2)}
+k^2 C_2+k^2(m-2)C_3+k^2(m-2)C_m. \tag{3}
$$

Here $C_2=64/[k(k-1)^2(k-3)]$,
$C_3=36C_2/[(k-5)(k-2)]$ and
$C_m=8^m/\binom{2m}m^2$. The first five terms are decreasing
for $k\ge50$. For the fifth use that $(m-2)/(k-5)$ decreases.
For the last term the ratio as m increases by one is

$$
\left(\frac{m+1}{m}\right)^2
\frac{m-1}{m-2}
\frac{2(m+1)^2}{(2m+1)^2}
\le (26/25)^2(24/23)\,2(26/51)^2<1 .
$$

At $k=50$ expression (3) is below $7/10$ by substitution.
The script evaluates this rational number exactly. This proves
(1) and completes the sign argument.

## Verification scope

Run `python3 check_positivity.py` for the finite coefficient bound and
tail base. The separate `python3 check_triples.py` evaluates the signed
polynomial directly on ten sample parameters and checks the boundary
identities. This extension is a written proof with an exact finite
check. The Lean arithmetic lemmas on divisibility in the preceding
note do not prove the estimates here.
