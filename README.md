# A two-point completion test for Erdős 835

Author and Lean formalization author: MaxwellLaw.
The author, MaxwellLaw, used AI as an assistive tool.

This repository gives a kernel-checkable reduction and a certificate for
rejecting individual partial assignments. **The existence question remains
open here.** There is no assertion of priority for the underlying graph
ideas or of eligibility for a whole-problem award.

## Question and theorem

[Erdős 835](https://www.erdosproblems.com/835) asks whether for **some**
integer k > 2 the k-subsets of a 2k-element set can be coloured with k+1
colours so that every (k+1)-subset contains every colour.
See [the pinned Formal Conjectures wording](https://github.com/google-deepmind/formal-conjectures/blob/b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1/FormalConjectures/ErdosProblems/835.lean)
and [JSP-000691](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000691).
The local predicate `Full` quantifies colours on the subtype of actual
k-sets, with membership of each colour expressed by an existential witness.
No open theorem from another project is imported.

Fix two distinct points x and y. Only guess colours on the **outside**
k-sets, those containing both points or neither. A site S is a (k−1)-set
avoiding x and y. The two missing k-sets at S are S+x and S+y.
Two sets of the same size are adjacent when they differ in one point.

The theorem [Johnson.completion_iff](Johnson.lean) says a given outside
assignment extends exactly when all three tests pass.

1. Adjacent outside sets have different colours.
2. At each site, exactly two colours are absent from the outside
   neighbours of S+x.
3. Form a graph with one vertex (S,a) for each available colour a at S.
   Join the two vertices at each site. Join vertices at adjacent sites
   when they have the same colour. This graph must be bipartite.

[Johnson.problem_835_iff](Reduction.lean) retains the quantifiers over k,
the ground set Fin (2*k), and k+1 colours. The reduction searches over
outside assignments. For any fixed such assignment the remaining problem
is a graph traversal. On 2k points there are 2 binom(2k−2,k−2) outside
sets and binom(2k−2,k−1) sites. The code permits arbitrary values of the
outside function on other inputs and never constrains those values.

## Proof and certificate

On any (k+1)-set the k-subsets correspond bijectively to the point
deleted. Having all k+1 colours there is equivalent to pairwise distinct
colours. Each adjacent pair has this form in its union. This proves
`rainbow_iff`. The bridge `full_iff_rainbow` removes the auxiliary values
on sets of other sizes.

The outside neighbours of S+x and S+y coincide by exchanging x and y.
The (k+1)-set S+x+y has these two deletions and k−1 outside deletions.
Consequently in any completion the two colours at S are exactly the
available pair. This is `forced`. Within either layer adjacency is
adjacency of sites. Across layers S+x and T+y are adjacent precisely
when S=T. These facts are `same_outside`, `same_side` and `cross`.

Use the bit at (S,a) to specify which layer receives a. Opposite bits
at S assign the two distinct colours once each. Edges between sites
prevent a colour from repeating on adjacent sets in either layer. This
is precisely `lift_iff`. The construction `assemble` and its proof
`extend` check all nine ordered pairs of layer types. The reverse
construction reads off the two bits from a completion.

A closed walk of odd length in this graph rules out the particular
outside assignment by [Johnson.odd_obstruction](Reduction.lean).
The formal graph includes unused isolated pairs so that its vertex type
does not depend on finding the available colours first.

## A single guessed layer suffices

[Reconstruction](Reconstruction.lean) proves a stronger search reduction.
Guess only the k-sets containing both marked points. At each site S,
delete from the palette the colours of the k−1 sets obtained by removing
an element of S from S+x+y. The remaining pair is forced in any full
colouring by `permitted_iff`.

For a k-set T avoiding both points, take the union of these available
pairs over the sites contained in T. The set T is adjacent to both
extensions at each such site, so its colour lies outside this union.
Conversely, the rainbow condition on T+x forces every other colour to
occur among those extensions. Thus exactly one colour survives, and it
is the colour of T. This is `survivor_iff`. In particular two full
colourings agreeing on the doubly marked k-sets agree on all outside
k-sets by `outside_unique`. No complement symmetry or ambient-size
assumption enters this proof.

With 2k points the guessed layer now has binom(2k−2,k−2) entries.
A guess with a missing or nonunique survivor cannot extend. Otherwise
fill in the survivors and run the three original tests. The number of
possible first layers is still large and the existence question remains.

## A certificate involving three different colours

Theorem [triangle_parity](Triangle.lean) controls interactions that checking
each single-colour graph on its own misses. Suppose sites S, T, U have
available pairs {a,b}, {b,c}, {c,a} with distinct a,b,c. Join S to T
inside the b-layer, T to U inside the c-layer, and U to S inside the
a-layer. In any extension the sum of the three path lengths must be odd.
Indeed the three changes of colour add three edges to the closed walk.
Thus paths of lengths 1, 1, 2 in this order give a seven-edge obstruction
(`seven_obstruction`). The theorem assumes the paths exist. It supplies
no claim that every outside assignment contains them.

In each k=4 example the graph of sites missing colour a is a cube. Its
vertices choose one point from each pair in the matching for a, and
adjacency flips one choice. All five graphs are therefore bipartite.
For each pair of colours, select the unique site containing point 0
with this available pair. The independent script verifies this choice
exists uniquely in the examples and that every triple gives lengths
1, 1, 2 in some order. This gives 60 checks over six examples. The
obstruction uses three different colours simultaneously.

## Compatibility of the rows attached to a fixed core

Fix a set D of k−2 points and call its complement U, of size k+2.
Give each pair of U the colour of the pair together with D.
By [star and unique_partner](Slice.lean), each colour gives a perfect
matching on U. This is the usual one-factorization constraint. Fixing
one endpoint leaves k+1 choices for the other. They are pairwise
adjacent and must all have distinct colours.

For each z in D, colour a triple T of U by the colour of (D−z) ∪ T.
Call this the row z. The same matching for a colour a is used by every row.

* In a row, the triples of colour a decompose the graph on U obtained by
  deleting the a-matching into triangles. Indeed, for any pair u,v in U,
  the star above (D−z) ∪ {u,v} uses colour a once. The choice z completes
  a matching edge. Otherwise there is exactly one completing point in U.
  This is `row_pair` together with the injectivity in `star`, which also
  rules out multiple completions on a matching edge.
* For a particular triple of U, the rows give **each** colour except the
  three internal pair colours exactly once. To see this, delete one point
  from the (k+1)-set D ∪ T. The three deletions in T supply precisely the
  three distinct pair colours, leaving k−2 different colours for the
  deletions in D. This is `missing_row` and `triple_rows`.

Thus for a fixed colour, the k−2 triangle decompositions partition all
triples meeting each matching edge at most once. A single complement of a
matching has (k+2)k/2 edges, so it needs (k+2)k/6 triangles per row.
For k=16 each row needs 48 triangles per colour, and each of the 17
colours has 14 rows. These are necessary counts, not existence claims.

This explains why the k=4 cube argument does not automatically extend.
When two elements x,y of D are marked, a triple of U avoids three pair
colours. In addition, deleting any of the other k−4 elements of D uses a
different colour. Exactly the rows x,y supply the two available choices.
A transversal of three matching pairs alone need not have the chosen
colour available after these further deletions. These are derived-design
constraints, formalized here as consequences of the original rainbow
hypothesis. They do not exclude every remaining parameter.

## A limitation of the second layer

Around any one centre the single swaps form a Latin square. For **every**
Latin square of order k ≥ 16, the double swaps have a simultaneous
fractional assignment satisfying all cell totals and both families of
point equations. It is strictly positive on every allowed colour.
The [written construction and proof](RADIUS_TWO.md) use an average of
four-point exchanges. [Margins.lean](Margins.lean) verifies the three
numerical bounds in the proof. The combinatorial averaging remains a
written argument. [The exact tests](check_radius.py) check five examples
including three different Latin squares of order 16. An integral
extension and consistency across centres are still required.

## Cyclic three-layer test at k = 16

[CYCLIC.md](CYCLIC.md) gives a local equivalence under a 17-cycle.
One certificate colours a subgraph on 3,417 blocks properly. A separate
schedule passes the 40 individual orbit tests but fails the joint
edge conditions. The checker enumerates one-element deletions directly
on the labelled blocks and distinguishes the two outcomes. Neither
certificate settles the existence of a full colouring.

## Three-block counts without a symmetry assumption

[TRIPLES.md](TRIPLES.md) gives the number of ordered triples of any
three prescribed colours with each eight-cell membership table. The
formula uses the discriminant of a two-by-two matrix pencil. For every
odd prime p = k+1 all five count expressions are integral independently
of the existence of a colouring. Thus an integrality test of these
counts cannot eliminate a prime parameter. [The sign argument](POSITIVITY.md)
also proves nonnegativity for every even k ≥ 16, with zeros exactly
at pairwise conflicts. Its finite part uses exact integer arithmetic.
[TripleArithmetic.lean](TripleArithmetic.lean)
checks the final divisibility from explicit congruence inputs.
The invariant argument and the derivation of the congruences are
written proofs. [check_triples.py](check_triples.py) tests the formulas,
including direct comparison to small designs.

## Conditional covariance

[The spectrum calculation](CONDITIONAL.md) shows that fixing one block
and its colour gives a positive semidefinite conditional covariance
matrix on the full set of block-colour indicators for every even
k ≥ 16. Its rank is k times (Catalan(k) − 1) minus (k − 1) squared.
The proof uses the eight-cell counts. The separate Python check
evaluates signed matrix actions on small parameters. The argument
does not address four-block consistency.

## Four blocks of a single colour

[FOUR.md](FOUR.md) proves that restricting the four-block invariant
polynomial to equality and adjacency has rank k−1 for every even
k ≥ 8 in the fully symmetric subspace. For k=16, 28 coordinates
reduce to 13 directions in the homogeneous kernel. This constrains
differences between any two solutions to the boundary equations.
It does not establish existence of a solution.

## Small examples and verification

Run from the project root with elan and Python 3.10 or later.

```sh
lake exe cache get
lake --wfail build
python3 check_axioms.py
lake env leanchecker -v Johnson
lake env leanchecker -v Reduction
lake env leanchecker -v Reconstruction
lake env leanchecker -v Triangle
lake env leanchecker -v Slice
lake env leanchecker -v Margins
lake env leanchecker -v TripleArithmetic
python3 check_examples.py
python3 check_radius.py
python3 check_cyclic.py
python3 check_triples.py
python3 check_positivity.py
python3 check_spectrum.py
python3 check_four.py
```

Lean is pinned to 4.33.1. Mathlib is pinned to
`0df444a360eaa60ab8c11dca51a86af692955474` with all dependency
revisions in the manifest. The [audit](Audit.lean) explicitly reports
all 39 theorem declarations. The checker allows only propext,
Classical.choice and Quot.sound.

[The independent Python examples](check_examples.py) reconstruct a valid
k=2 colouring and verify every triple. For k=4 they take the six
one-factorizations of the labelled complete graph on six points up to
colour names. Assign a colour to each pair from its matching, then give
the pair with both distinguished points and its complement this colour.
Every one of these outside assignments produces an odd cycle of length
seven. The script checks each cycle edge and the closing vertex.
Complement symmetry is used only to generate examples. Lean imposes no
such restriction. The examples provide no new parameter exclusion.

## Prior work and remaining question

[Ma and Tang](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf)
exclude composite k+1. The [research overview](https://erdosproblems.ai/wiki/research/erdos_835)
discusses the Steiner partition, the known two-point constraints and
local compatibility. Related submissions include [the composite case](https://github.com/TheJustinSunPrize/awards/pull/52)
and [other partial obstructions](https://github.com/TheJustinSunPrize/awards/pull/5078).
The present contribution formalizes a joint test for the two missing
layers and their interaction across colours. Even for k=16, this leaves
the problem of finding a passing outside assignment or excluding them all.
A negative answer requires exclusions for all remaining k.
