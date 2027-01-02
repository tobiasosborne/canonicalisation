# From the library's diagrams to a four-photon coefficient

The library lists **630** diagrams with one electron circle, four named
photons and two internal photons. The [labelled calculation](../../research/qed/labelled/README.md)
integrates 630 directed words. This check matches them one by one, then
evaluates the integrand **only on the representatives the library chooses**,
61 for the all-plus state and 117 for ++−−. Weighted by the library's
orbit sizes, they give the stored three-loop coefficients of $T$, $M$ and
$N$ exactly, as rational functions of $d$.

The check is optional. It uses the public programs of the [library](../../docs/qed.md)
and the public functions of the research code. Neither side reads this
directory, and each keeps its own checks.

```sh
bash bridge/qed/check.sh          # one minute after the first build
bash bridge/qed/check.sh --full   # also all 630 diagrams in both frames, seven minutes
```

Use the toolchains of the library and Python 3.10+. The times are from one
run on the machine described [below](#what-the-symmetry-saves).

The scope is the local four-photon term at three loops with one electron
circle, 1PI, in low-energy spinor QED. Nothing here is a new integral.

## What the 630 are

They are **directed, rooted diagrams with individually named photons**.
Start at photon 0 and follow the arrows. The other three names and the ends
of two internal photons fill seven places, and the internal photons have
no names and no ends of their own, so there are $7!/(2^2\,2!)=630$.
Each has exactly one electron circle, no symmetry fixing its external names,
and weight one. Calling two of them "the same" requires a move that the
library does not make by itself. We give it the moves and ask for the
representative and the stabiliser of each of the 630 words. A class is the
set of words with the same representative. Its size times the order of the
stabiliser must equal the number of moves.

| Moves allowed | Number of moves | Classes | Sizes, as number × size |
|---|---:|---:|---|
| None | 1 | 630 | 630×1 |
| Reverse all arrows | 2 | 315 | 315×2 |
| All-plus frame | 8 | 86 | 1×2, 13×4, 72×8 |
| All-plus frame and reversal | 16 | **61** | 1×2, 11×4, 25×8, 24×16 |
| Mixed frame | 4 | 171 | 27×2, 144×4 |
| Mixed frame and reversal | 8 | **117** | 21×2, 45×4, 51×8 |
| Any renaming | 24 | 29 | 1×6, 4×12, 24×24 |
| Any renaming and reversal | 48 | 22 | 1×6, 4×12, 10×24, 7×48 |

Forgetting the names entirely leaves 29 classes, or 22 without arrows. The integrand
in a fixed frame is **not** constant on those. Only the two rows in bold
are used for integrals.

## One diagram in three notations

Take the crossed diagram with names in the order 0, 1, 2, 3.

| Where | How it is written |
|---|---|
| Library row | `\|1 2 3 4 5 6 7 0\|8 9 4 5 2 3 10 11\|1` |
| Word with letters | `0 1 4 5 4 5 2 3` |
| Research word | `(0, 1, -1, -2, -1, -2, 2, 3)` |

- **Arrows.** Vertex $v$ is followed by $v+1$. Both sides read along the
  electron arrows and neither identifies a diagram with its reversal.
- **External photons.** Table entry $8+j$ is photon $j$, the letter $j$.
  Vertex 0 always carries photon 0.
- **Internal photons.** Two vertices that name each other share a letter.
  The first internal photon met along the arrows is 4, the second 5. The
  research writes them $-1,-2$.
- **Skeleton.** The library's last field is 1 for alternating ends, which is
  ABAB. It is 0 for AABB. The two parts have 210 and 420 diagrams.
- **Multiplicity.** With names on the internal photons and on their ends,
  eight sequences give each word. The research generates those separately
  and all fibres have size eight.

## Two different signs

**The physical sign** is $-1$ for one closed electron loop. The library
reports it with every diagram and its Lean reader recomputes it. It is the
same on all 630, so it is a common factor. The research writes it once, as
the minus in front of the trace, and strips it from the stored sums.

**The relabelling sign** tells how a diagram's contribution changes along a
move. The library takes it as an input with each move. **We set it to $+1$
for every move, so it is our assumption about the integrand and not
something the library finds.** It holds at orders 1 and $x^2y^2$.
Exchanging photons 0 and 2 in the all-plus frame changes the sign
of $xy$, which reverses the order $xy$. So do half of the 16 moves. Weights
without signs are therefore valid at the two even orders, and the all-plus
comparison uses only these. They give a wrong, nonzero answer at order $xy$,
where the true sum is zero. `--full` shows both.

## What the symmetry saves

| Frame | Diagrams evaluated | Taylor terms | CPU time |
|---|---:|---:|---:|
| All-plus, library representatives | 61 | 619,124 | 104 s |
| All-plus, every diagram | 630 | 8,093,506 | 1,377 s, with one extra order |
| Mixed, library representatives | 117 | 1,116,165 | 185 s |
| Mixed, every diagram | 630 | 8,601,438 | 1,272 s |

Terms are counted at the orders each frame needs. The time covers the
trace, the ordinary Dirac check, the expansion and the average, summed over ten
processes. It omits the reduction. This is one sample on a shared laptop
with an Intel Core i7-1365U, Python 3.12 and Lean 4.37.1. Asking the library for
the classes and replaying them takes about 15 seconds of the quick check. The
research code already evaluated one diagram from each of the same classes, so
the saving itself is not new. Here the library supplies the classes, with
evidence. We make no claim about speed on other inputs.

## The proof

### Claim

Let $D$ be the library's complete list of directed circles at four external and
two internal photons. Let $f(g)$ be the coefficient of a fixed order in $x,y$ of the
regulated contribution of $g$, reduced to $T,M,N$ over $\mathbb Q(d)$,
in the all-plus or mixed frame. Let $r$ run over the library's
representatives, with class sizes $w_r$. Then at orders $1$ and $x^2y^2$

$$
\sum_{g\in D}\operatorname{sign}(g)\,f(g) \;=\; -\sum_r w_r\,f(r).
$$

**Assume** that $f$ has one value on each class. ⟨1⟩3 says why it
should and ⟨1⟩5 decides it on the data. The physical meaning of $f$ rests on the
[hypotheses of the labelled calculation](../../research/qed/labelled/README.md#claim-and-hypotheses).

### ⟨1⟩1. The two lists are the same list

**⟨2⟩1.** `canon-qed-chords-check` accepts the library's rows. An accepted
list contains every rooted diagram exactly once
([`Replay.accepted`](../../lean/Canon/QEDChords/Replay.lean)).

**⟨2⟩2.** `table` in [Partition.lean](Partition.lean) writes the library's
table of a word. The replay checks that the tables of the 630 words are the
accepted rows in some order. Then every diagram is the table of
exactly one word on the list (`Accepted.unique_word`).

> The list has no repeated table by ⟨2⟩1. A rearrangement of it has none
> either, so two words with the same table are equal. Existence is
> membership.

**⟨2⟩3.** [bridge.py](bridge.py) obtains the words by reading the rows, with a separate
inverse, and compares them as a set with the research's own
enumeration. QED.

### ⟨1⟩2. The classes are exactly the orbits

**⟨2⟩1.** A move renames the external photons and may reverse the arrows.
On a diagram the vertices and internal photons stay in place
(`Move.graph`). On a word, start again at photon 0 afterwards and name the
internal photons in order (`Move.act`).

**⟨2⟩2.** The replay checks the following for the listed moves $G$ and
classes (`exact`, `exact_iff`, `exhibited`).

1. The distinct images of the representatives, taken together, are the
   630 words, each once.
2. Each class contains its representative, and every move sends the class to itself.
3. Its stated weight is its number of distinct images.
4. Its stated stabiliser order $k$ is the number of moves fixing the
   representative, and $w\,k=|G|$.
5. Move the diagram of a representative and take the library's normal form.
   The result is the table of the moved word.

**⟨2⟩3.** Apply any sequence of moves to a representative. By 2 the
result stays in the class. By 1 and the definition of an image, every member is one move
away. So a class is everything that can be reached (`Exact.linked`).

**⟨2⟩4.** By 1 two different classes share no word. No diagram can
be moved into both (`Exact.separate`), so nothing was split. The weights add up to 630
(`Exact.mass`). The argument uses no group law, since 2 was checked.

**⟨2⟩5.** Two diagrams have the same normal form exactly when they are isomorphic
with external names and arrows respected ([`least_eq_iff`](../../lean/Canon/QEDGraphCanonical.lean)).
With 5 and ⟨1⟩1, a listed diagram belongs to a class exactly when it is
isomorphic to a moved copy of the representative (`Accepted.class_iff`).
This states the classes without reference to words. QED.

### ⟨1⟩3. Which moves preserve the integrand

**⟨2⟩1. The external state.** The photons have momenta $(xk,yl,-xk,-yl)$.
Every term is a trace of an even number of $\gamma$ matrices
without $\gamma_5$, averaged over loop momenta. It depends on the external vectors only through
their scalar products. A renaming that preserves all of these up to a common
sign $s$ of $xy$ multiplies the coefficient of $(xy)^r$ by $s^r$.

**⟨2⟩2.** `frame` tries all 24 renamings on the actual vectors.

- For polarisations $(E,F,E,F)$ it finds eight, $j\mapsto\pm j+b$ modulo 4.
  Four of them have $s=-1$.
- For $(E,F,F,E)$ it finds the four that permute the pairs $\{0,3\},\{1,2\}$
  and $\{0,2\},\{1,3\}$. All have $s=+1$.

These are the symmetries of the chosen **frame**. In a general all-plus
configuration every renaming preserves the helicities but changes the momenta.

**⟨2⟩3. Reversal.** Assume charge conjugation, $C\gamma_\mu^TC^{-1}=-\gamma_\mu$.
Transposing the trace reverses the order of its factors and reverses each electron momentum.
Each of the eight vertices gives a minus sign, and $(-1)^8=1$. Reversing the loop
momenta restores the propagators. The algebra is `reversal` in
[Diagram.lean](../../research/qed/labelled/Diagram.lean). Hence reversal is allowed for
this integrated contribution in both frames. It is not an equality of
integrands at a fixed loop momentum.

**⟨2⟩4. A limit.** The unreduced scalar rows of two members of a class can
differ, by integrals that vanish. Starting the circle elsewhere shifts a loop
momentum. So one compares $T,M,N$, and the equality uses the stated
reduction identities. QED, conditional on the stated hypotheses. ⟨1⟩5 replaces this argument by a check.

### ⟨1⟩4. Sum over representatives

**⟨2⟩1.** By ⟨1⟩2 the sum over the words is a sum over the classes. On a class
with one value $f(r)$ it is $w_r f(r)$ (`weighted_sum`, which uses
[`Labelled.reuse`](../../research/qed/labelled/Diagram.lean)).

**⟨2⟩2.** Transfer to the library's diagrams by ⟨1⟩1 (`Accepted.labelled_sum`).
By ⟨1⟩2⟨2⟩5 it suffices that $f$ ignores the numbering of the vertices and is
preserved by each listed move of a diagram (`Accepted.invariant_sum`).

**⟨2⟩3.** Every rooted circle has negative sign by the library's
classification theorem. Take out the common factor (`Accepted.signed_sum`). QED.

### ⟨1⟩5. Decide the hypothesis and compare

**⟨2⟩1.** The quick check evaluates $f$ on the library's representatives, multiplies by $w_r$,
reduces and compares with the stored
[all-plus](../../research/qed/labelled/inputs/z2.first.json) and
[mixed](../../research/qed/labelled/inputs/mixed.first.json) claims. Each channel
agrees on $T,M,N$ over $\mathbb Q(d)$. Order 1 vanishes in both frames, and order $xy$ in the
mixed one. In the all-plus frame only `--full` evaluates order $xy$. The stored claims came from other
representatives. Of 61 and 117 only 2 and 3 coincide.

**⟨2⟩2.** With `--full` the triple $f(g)$ is computed for **every** diagram in both frames.
It is constant on every class, so the hypothesis of ⟨1⟩4 holds for this
evaluator. The literal sums agree with the weighted ones. Of the 48 renamings with or without reversal,
exactly the 16 and the 8 listed moves preserve all 630 values.

**⟨2⟩3.** [quartic.py](../../research/qed/labelled/quartic.py) turns the two new
claims into the renormalised coefficients. **QED.**

## Where proof ends

| Level | What it covers |
|---|---|
| Proved in Lean | An accepted list of rows is complete. A list of words, moves and classes accepted by `accept` gives the bijection, classes that are exactly the diagrams isomorphic to a moved representative, their sizes and stabilisers, and the signed weighted sum for **any** $f$ constant on the classes. |
| Decided on the data | `accept` runs on the actual 630 rows, words, moves and classes, in Lean's evaluator rather than its kernel. The library's Lean programs verify the minimum, the transport and the stabiliser for all 630 words under each choice of moves, and the sign of every diagram. Python decides the rational comparisons. With `--full` it also decides that $f$ is constant on classes. |
| Tested | Translation between notations by two inverse functions. Comparison with the research's own list and classes. Rejection of the changes below. A finite ordinary Dirac trace for every diagram evaluated. |
| Assumed | That the evaluator computes the QED contribution, with Feynman gauge, the Wick rule, charge conjugation, translation invariance, tensor averaging in $d$ dimensions, the local expansion and the master reduction. In the quick check also that $f$ is constant on classes. |

**The agreement does not test the physics.** The stored claims came from the
same integrand, tensor average and reduction at other representatives. The
comparison tests the list of diagrams, the classes and the weights.

**One gap.** We never give the library a move with sign $-1$. At order $xy$
in the all-plus frame half of the moves would need it, and signed weights should
then give zero. This is not tested.

Lean never sees an integrand. It knows $f$ only as a function, and the numbers that Python computes are
outside it. Text parsing, files and native execution are trusted or
tested as in the library's own [verification boundary](../../docs/proofs/README.md#scope-of-verification).

## Changes that must be rejected

The numbers of rows and words stay the same, and the class sizes still add up
to 630. Merging, splitting and leaving out reversal change the number of
classes or moves. For the library's readers we also check the message, so a
claim that merely fails to parse does not count as rejected.

| Change | Rejected by |
|---|---|
| A diagram replaced by a copy of another, one of its arrows turned back, or all of them reversed | Library rows |
| A word replaced by a copy of another, or read against the arrows | Bijection |
| Two names exchanged in a representative | Partition and integrals |
| One unit of weight moved between classes | Partition and integrals |
| The sizes of two classes exchanged, two classes merged, or one split in two halves | Partition |
| Reversal left out, or a renaming outside the frame | Partition |
| The sign of a claim or a transport, two names in a transport, a member that is not least, a doubled stabiliser | The library's answer reader |
| The physical sign of one record, or a repeated record | The library's diagram reader |
| The sign of one class | Integrals |

Replacing a representative by another member of its class is no
error. The check accepts it, as it should. Likewise the integrals alone cannot detect
a representative whose arrows were reversed, because its value is the same.

## Six photons

The same code matches the 45,360 library rows with the research words,
30,240 adjacent and 15,120 alternating. Under all 720 renamings they form
**66** classes, 6 of size 360 and 60 of size 720. With reversal there are
**46**, 6 of size 360, 20 of size 720 and 20 of size 1,440. Here Lean checks the
completeness of the list, one transport per class and a lower bound on its
stabiliser. Python lists each orbit, which shows that the bound is
exact. No integral is attached to these classes.
