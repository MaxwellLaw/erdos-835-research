# A cyclic three-layer test at k = 16

Author: MaxwellLaw. The author, MaxwellLaw, used AI as an assistive tool.

The [Erdős 835 question](https://www.erdosproblems.com/835) permits
arbitrary colourings. Here we study a particular symmetry, a 17-cycle
on points fixing 15 points. The results concern an induced subgraph.
No full colouring or nonexistence conclusion follows.

## Model

Let Z be the residues modulo 17 and F a separate set of 15 labels. Write

    B(A,T) = (F minus A) union T,    A contained in F, T contained in Z,
    |T| = |A|+1.

The first three layers have |T| = 1, 2, 3. We require translation by 1
on Z to add 1 to the colour modulo 17. This normalization costs no
generality **within the symmetry hypothesis**. All B(empty,{x}) form a
clique permuted cyclically. Their colours label the entire palette and
force the same cycle on colours. We name the colour at x by x.

We describe just colour zero and translate it. Every orbit of a moving
set T in these layers has 17 elements, since the translation group
has prime order and T is nonempty and proper. At a fixed A, select
exactly one T in each orbit. Its translate by h will have colour h.

## Exact local test

1. For each fixed label i, choose a perfect matching M_i of the 16
   nonzero residues, using each undirected difference 1 through 8 once.
   The 15 matchings partition all pairs of nonzero residues. Such a
   matching is usually called a starter. Use it at A = {i}.
2. For each of the 40 translation orbits of triples, schedule all 105
   unordered pairs of fixed labels in its 17 rounds, one round for
   each translate T. In round T, the pairs must form a perfect matching
   of the labels i for which M_i contains no edge inside T. Assign T
   to colour zero for exactly the scheduled pairs A.
3. For each pair of labels {i,j}, the 40 triples assigned to it must
   decompose the edges of the complete graph on Z after deleting
   M_i and M_j. Each of the 120 remaining edges must occur once.

These three tests are **necessary and sufficient** for a proper cyclic
colouring of the induced first three layers.

To see this, consider colour zero. Its only singleton is {0}. A pair at
label i avoids 0 by adjacency to the singleton. It must be disjoint from
the other pairs at i by adjacency within that layer. Each translation
orbit of pairs is determined by the undirected difference, so there are
eight pairs, giving a perfect matching. Different labels cannot use the
same pair. All 120 pairs of nonzero points are thus used.

At a pair of labels, no triple can use an edge of either corresponding
starter, by adjacency to a block in the preceding layer. Two triples
assigned to those same labels cannot share an edge. There are
binom(17,3)/17 = 40 triples, giving exactly 120 edges as in test 3.
Within an orbit each label pair occurs once. For fixed T, distinct
label pairs using it must be disjoint. The allowed labels number 14
if T contains 0 and 12 otherwise. Indeed, the three edges of a triple
avoiding 0 lie in three distinct starters. Each orbit has three triples
through 0. Its total capacity is 3 times 7 plus 14 times 6, exactly
105, forcing all allowed labels to be matched.

Conversely all clashes within colour zero are covered by these tests.
In equal layers, adjacency either changes one moving point at fixed A
or changes one fixed label at fixed T. In consecutive layers it adds
one moving point and deletes one fixed point. Layers separated by two
cannot be adjacent. Translation now proves properness for every colour.

## Two different stored examples

* [cyclic_patch.json](cyclic_patch.json) gives a proper colouring of all
  blocks of the first two layers and two entire triple layers, with
  missing labels {0,1} and {0,3}. This is an induced subgraph on
  17 + 15 times 136 + 2 times 680 = **3,417 blocks**. It provides
  two simultaneously compatible systems. The other 103 pairs of
  labels are unassigned.
* [cyclic_rounds.json](cyclic_rounds.json) uses the same starters in
  a separate experiment. It satisfies tests 1 and 2 on all 40 orbits.
  The 17 rounds for each orbit are in translation order starting
  at its lexicographically least triple. The orbits are sorted by
  that representative. Consecutive pairs of numbers in each flat
  list give the matching edges. All 4,200 assignments together cover
  only 8,158 of the 12,600 required incidences in test 3. This is a
  **failed extension** on 73,457 blocks. It shows that the first two
  tests together do not imply the third for a given schedule.

Run `python3 check_cyclic.py` from the repository root. The verifier
requires Python 3.10 or later with assertions enabled. It reads both
certificates directly. In addition to the orbit count it constructs the
actual labelled 16-subsets as bit masks and tests every one-element
deletion for repeated occurrences within a colour. On the second data
set it counts 75,514 occurrences in excess of the first, 17 times 4,442.
This counts excess incidences, not unordered adjacent pairs.

For discovery we generated starters recursively by pairing the least
unmatched point with a remaining point of an unused difference, then
solved exact cover on the 120 edges. For the small patch we covered the
40 orbits and 120 allowed edges for each selected label pair with
triples, excluding triples already used by an intersecting label pair.
For the other experiment we solved a separate exact cover per orbit.
Each candidate covers one label pair and its two label incidences in
one round. The stored witnesses suffice for verification independently
of the search order or any time limits. This is a written reduction and
an exact Python check, outside the Lean axiom count.

## Context

[Yi Yu's paper](https://doi.org/10.5281/zenodo.24702043) excludes
involutions at k = 16. A cycle of length 17 has odd order.
[The Lucas obstruction](https://isitsolved.com/journal/2612.01729/erdos-835-lucas-modular-automorphism-obstruction-and)
investigates other prime-order cycle structures. We assume neither
result in the proof. A full construction under our symmetry would
have to satisfy all three tests and extend through the remaining
layers. Exclusion even of this entire symmetry class would leave the
unrestricted question open.
