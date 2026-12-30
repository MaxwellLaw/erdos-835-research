# A strictly positive fractional second layer for every Latin first layer

Author: MaxwellLaw. The author, MaxwellLaw, used AI as an assistive tool.

## Scope and statement

For every integer $k\ge16$ and **every** Latin square of order $k$, the point
equations below have a simultaneous rational solution, strictly positive
on every allowed entry. This includes both line directions and the common
cell totals for all colours. The equations are local to one centre of
$J(2k,k)$. They do not require consistency of different centres, global
moments, or an integral solution.

For comparison, the [two-point relaxation in the research overview](https://erdosproblems.ai/wiki/research/erdos_835)
specifies symmetric pair moments on the whole space without prescribing
a Latin square. Here we fix an arbitrary integral first layer and solve
a different, local extension problem. No equivalence between the two
relaxations is assumed.

## Equations forced by a colouring

Fix a $k$-set $B$ and denote its colour by $a$. Index the rows by points of
$B$ and the columns by points outside $B$. The colours of $B-i+j$ form
a Latin square $L$ with the $k$ remaining colours. Indeed, each row and
each column together with $B$ is a clique of size $k+1$.

For unordered pairs $I$ of rows and $J$ of columns, $D_c(I,J)$ represents
the indicator that $(B\setminus I)\cup J$ has colour $c$. A colour is allowed if it is
absent from the rectangle $L[I,J]$. Write $q(I,J)=4-|L[I,J]|$, using
the set of distinct symbols, so $q$ is 0, 1 or 2.

We seek nonnegative rational entries summing to one over all colours at
each rectangle. For each fixed $I$ and column $j$ require

$$
\sum_{J\ni j} D_c(I,J)=
1-\mathbf 1_{\{c\in L[I,\{j\}]\}} .
$$

Also require the transpose equation for each fixed $J$ and row $i$.
The first equation uses the star above $(B-I)+j$. Two extensions are
single swaps with colours in $L[I,\{j\}]$. The transposed equation uses
the deletions from $(B-i)+J$. In particular every forbidden entry vanishes.
With integral entries this describes precisely a proper colouring of
the induced ball of radius two. Two double swaps are adjacent just when
one pair stays fixed and the other changes one point. The new result is
about the **rational relaxation**.

## The correction

Put $t=k-4$. Work in units of $1/(k-3)$, writing $X_c=(k-3)D_c$.
For each $c\ne a$, identify every column with the row where that column
contains $c$. In those coordinates $c$ is allowed just when $I,J$
are disjoint. Start with $X_c=1$ on disjoint pairs and zero elsewhere.
This already satisfies both point equations in scaled units because a
fixed point outside a fixed pair has $k-3$ partners outside that pair.
At every stage set $X_a=k-3-\sum_{c\ne a}X_c$. This preserves both
equations for $a$ as well, since at a point the other colours have
exactly $k-2$ nonzero right sides. Initially $X_a=1-q$, which may be
negative.

Write $e_A$ for the coordinate vector of an unordered pair. For disjoint
pairs $A,C$ put

$$
v(A,C)=e_A+e_C-\tfrac12\sum_{x\in A,\,y\in C}e_{\{x,y\}} .
$$

Every point sum of this vector is zero. For each allowed source $(A,B')$
in the coordinates for $c$, use $z=q(A,B')$, evaluated in the original
square with the column identification undone. Subtract from $X_c$

$$
\frac{3z}{4(t+z)}\,
\mathop{\mathrm{avg}}_{C,D}
v(A,C)\otimes v(B',D),
$$

where $C,D$ are an ordered choice of two disjoint unordered pairs in
the $t$ points outside $A\cup B'$. This is a simultaneous sum over
sources. All point sums are unchanged and only allowed entries change.
Each calculation uses its own column identification, undone before
summing the colours.

At an allowed target $(I,J)$ the averaged coefficient vanishes if
$I\cap B'$ or $J\cap A$ is nonempty. Otherwise, with
$h=|I\setminus A|$, $l=|J\setminus B'|$, it equals

$$
K_{h,l}=\frac{(-1)^{h+l}h!\,l!}{(t)_{h+l}},
\qquad (t)_s=t(t-1)\cdots(t-s+1),\quad (t)_0=1.
$$

Indeed, the $h+l$ prescribed points must land in the corresponding
auxiliary pairs. Among four ordered slots this has probability
$(2)_h(2)_l/(t)_{h+l}$. Each one-point change brings a factor $-1/2$.
The formula is symmetric in source and target. For a fixed target the
number of sources of type $(h,l)$ passing the disjointness tests is
$\binom{2}{h}\binom{2}{l}(t)_{h+l}/(h!\,l!)$. Choose the retained points and
then use distinct new points outside $I\cup J$. Hence the total even
coefficient is $1+1+1+4+1=8$ from types $(0,0),(0,2),(2,0),(1,1),(2,2)$.
The multiplier is at most $3\cdot2/[4(t+2)]$. Thus on each allowed cell

$$
X_c\ge 1-8\cdot\frac{3}{4}\frac{2}{t+2}>0 \qquad (c\ne a).
$$

## The centre colour

Fix a target and write $q$ for its number of repeated symbols. It allows
$t+q$ noncentral colours. The unchanged pair of pairs contributes
$3q/4$ to $X_a$ after summing those colours. We bound the rest separately
for each allowed $c$ in its identified coordinates.

For fixed rows, regard the repeat counts as edge weights on the columns.
Every vertex has weighted degree two. At a given column, each of its two
symbols occurs once in the other row outside that column. A double
coincidence counts twice. The total edge weight is $k$. The transposed
claim also holds, and renaming columns preserves both facts.

* For type $(0,1)$ the sum of source repeat counts is at most $4-2q$,
  from the two column endpoints after removing their mutual edge.
  Type $(1,0)$ has the same bound. Their combined negative contribution
  has magnitude at most $\frac{3}{4t}\frac{8-4q}{t}$.
* For type $(1,2)$ there are $2t$ choices of source row pair. The source
  column pair is then confined to $t-1$ points, so has total repeat
  count at most $t-1$. Including $(2,1)$ gives negative magnitude at
  most $\frac{3}{4t}\frac{8}{t-2}$, using $|K_{1,2}|=2/(t)_3$.
* For $(0,2)$ the remaining $t$ points have total edge weight at least
  $k-8=t-4$ since four deleted vertices remove at most eight. The same
  holds for $(2,0)$.
* For $(1,1)$ fix the retained $i\in I,j\in J$. For each new row $x$
  outside $I\cup J$ there is a unique column $y$ with
  $L(x,y)=L(i,j)$. These $y$ are distinct. At most four are outside
  the pool of $t$ new points. Moreover $x\ne y$ since the diagonal
  symbol is $c$ while $L(i,j)\ne c$. Thus there are at least $t-4$
  repeats for each of four retained choices. Each source here has a
  unique retained choice.
* These three positive types together give at least
  $\frac{3}{4(t+2)}\frac{8(t-4)}{t(t-1)}$. The remaining $(2,2)$
  contribution can be discarded in a lower bound.

Consequently

$$
X_a\ge 1-\frac q4-\frac34\left(1+\frac qt\right)
\left(\frac{8-4q}{t}+\frac8{t-2}
-\frac{8(t-4)}{(t+2)(t-1)}\right)>0 .
$$

For $t\ge12$ the last two terms in parentheses sum to at most $2/5$.
After clearing positive denominators the difference has nonnegative
coefficients in $t-12$. Replacing this sum by $2/5$ and $t$ by 12 in
the other fractions gives positive lower bounds for $q=0,1,2$.
This proves simultaneous strict positivity on the entire allowed support.

## Checks and limits

[Margins.lean](Margins.lean) proves the three rational inequalities
as `allowed_margin`, `correction_bound`, and `centre_margin`.
The combinatorial construction and counting argument above are written
proofs. They have not been translated into Lean.

Run `python3 check_radius.py` with Python 3.10 or newer.
The script uses integer common denominators, checks the kernel by
source bit masks against direct sums on selected cells, and verifies
**all** entries and both families of point equations in the original
coordinates on five examples. The centre is defined by the common
total. The five examples cover 85,105 rectangles and include an odd
order since this local statement holds even there. The local fractional
solution supplies no proper colouring of the whole graph. In particular
the existence question in Erdős 835 remains open here.
