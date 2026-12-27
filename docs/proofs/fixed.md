# Fixed words need at most two signed states

**Module** [Canon.Fixed](../../lean/Canon/Fixed.lean).

A million ways of permuting copies of the same symbol can all have the
same effect on the input. Check this possibility before building a search
table. The test allows a movement of slots to be undone by label renaming.

**Assume** a valid problem $P$ with input $x$ and ordered generators $G$.
For each $g\in G$, let $p_g,q_g,e_g$ be its position permutation, label
permutation and sign bit. Suppose $q_g[x[p_g[i]]]=x[i]$ at every position
$i$ for every generator.

**Prove** `Fixed.certificate` is accepted. Its tree consists of the root
and, exactly when a generator is negative, one child.

**⟨1⟩1. Lift the fixed-word test to both parities** (`fixesInput_iff`).
The [action formula](action.md) reads no sign bit to construct the output
word. Hence the test on $(x,0)$ holds iff each $g$ takes $(x,b)$ to
$(x,b\oplus e_g)$ for both bits $b$.

**⟨1⟩2. No negative generator exists.**

> **⟨2⟩1.** Every step fixes $(x,0)$ by ⟨1⟩1. The empty edge list and
> one-state list meet the [tree and closure conditions](orbit.md).
> This includes the case of no generators.
>
> **⟨2⟩2.** The empty path reaches the only state. Its word is least
> and only the positive bit occurs. The [claim checker](answer.md) accepts.

**⟨1⟩3. Otherwise let $i$ be the first negative generator index.**

> **⟨2⟩1.** The list search witnesses $G[i]$ and $e_{G[i]}=1$. The edge
> $(0,i)$ reaches $(x,1)$, distinct from the root. Both possible
> successors of either state lie in this list by ⟨1⟩1.
>
> **⟨2⟩2.** The word $x$ is least at both parities. The empty path
> and $[i]$ realise them. The sign is therefore `Zero`.

**⟨1⟩4. QED** (`Fixed.accepted`). The two cases exhaust the list search.
By [`Verified.exhausted_iff`](solve.md), counting the implicit root gives
the exact budget threshold of one or two. The test scans at most one
word per generator, with no table of visited states.
