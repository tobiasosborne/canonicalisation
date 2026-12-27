# Canonical images, sign transport and cancellation

**Module** [Canon.Signed](../../lean/Canon/Signed.lean).

**Assume** a [verified](answer.md) certificate for $x$, with signed root
$r=(x,0)$, least word $w$, admissible bits $B$ and exact finite list $X$.
Write $s\leadsto t$ for forward reachability by the supplied steps. Define
$T_b(u,a)=(u,a\oplus b)$. A negative loop means $r\leadsto (x,1)$.

**Prove**

1. Replacing the input by an attainable word preserves the image, and
   the sign set shifts by the parity of the chosen transport.
2. For the same generators, equal images are equivalent to unsigned reachability.
3. Both signs occur at the image iff there is a negative loop.
   In a compatible interpretation without two-torsion such an input vanishes.

## Proof

**⟨1⟩1. Reachable states admit return paths** (`Reach.back`, `Verified.returnPath`).

> **⟨2⟩1.** Reachability composes by induction over the second path
> (`Reach.chain`). The [action lemmas](action.md) imply by induction that
> every reachable word is valid (`Problem.Valid.reachable`). Each step is
> therefore injective on $X$.
>
> **⟨2⟩2.** An injective self-map $g$ of a finite duplicate-free list $Y$
> hits every member (`onto`). Otherwise adjoining a missed member to $g(Y)$
> would give $|Y|+1$ distinct entries of $Y$, an impossibility.
>
> **⟨2⟩3.** Consider any edge $u\to g(u)$ in $X$. Let $Y$ consist of the
> members of $X$ reachable from $g(u)$. It contains $g(u)$ and is closed
> under $g$. By ⟨2⟩2 there is some $a\in Y$ with $g(a)=g(u)$. By ⟨2⟩1
> $a=u$, so $g(u)\leadsto u$. No inverse generator has been assumed.
>
> **⟨2⟩4.** Induct on the path from $r$. The empty path reverses itself.
> Reverse the final edge by ⟨2⟩3 and append the inductive return path.

**⟨1⟩2. A change of sign commutes with any path** (`Reach.twisted`).
Every step transforms the word independently of the bit, then XORs a
fixed bit. The two XOR operations commute. Induct on the path, including
the empty path. Moreover $T_b(T_b(s))=s$ by the Boolean truth table.

**⟨1⟩3. Transport the answer** (`Verified.reroot`).
Assume $r\leadsto(y,b)$. For every state $t$,

$$
(y,0)\leadsto t\quad\Longleftrightarrow\quad r\leadsto T_b(t).
$$

> **⟨2⟩1.** Forward, shift the path by $b$ using ⟨1⟩2, then prepend the
> path from $r$.
>
> **⟨2⟩2.** Backward, first go from $(y,b)$ to $r$ using ⟨1⟩1. Follow
> the given path to $T_b(t)$. Shift this concatenation by $b$.
>
> **⟨2⟩3.** The sets of reachable words therefore coincide. The minimum
> stays $w$, and membership of bit $a$ there means $a\oplus b\in B$.
> These are the three cases of `Sign.twistBy`.

**⟨1⟩4. Prove the image criterion** (`Verified.same_image_iff`).

> **⟨2⟩1.** If the second word is reachable with some parity, use ⟨1⟩3
> and [uniqueness](answer.md) for its certificate.
>
> **⟨2⟩2.** Conversely, let both inputs have image $w$, attained with
> bits $b$ from the first input and $a$ from the second. Follow the first
> path. Append the second return path from ⟨1⟩1 shifted by $a\oplus b$.
> The endpoint has the second word and bit $a\oplus b$.

**⟨1⟩5. Prove the negative-loop criterion** (`Verified.zero_iff`).

> **⟨2⟩1.** If both signs occur, go to $(w,1)$ and follow the return
> path from $(w,0)$ shifted by one. This reaches $(x,1)$.
>
> **⟨2⟩2.** If a negative loop exists, apply ⟨1⟩3 with $y=x$ and $b=1$.
> By uniqueness the sign set is invariant under complementation.
> The only nonempty such subset of $\{0,1\}$ is the entire set.

**⟨1⟩6. Interpret cancellation** (`Verified.zero_value`).
Assume $V(u,1)=-V(u,0)$, $V$ is invariant under each step on valid
states, and $-a=a$ implies $a=0$. Induction along the negative loop
gives $V(x,0)=V(x,1)=-V(x,0)$. Thus $V(x,0)=0$.

**⟨1⟩7. QED.** A unique sign rules out this particular reason for
vanishing. Further linear identities may still make an expression zero.

## Three parallel lines

**Module** [Canon.ThreeLines](../../lean/Canon/ThreeLines.lean).

**Assume** two distinguished vertices with three interchangeable internal
ports each, joined by the identity wiring. At each end the two adjacent
swaps have a common sign bit, respectively $l$ and $r$.

**Prove** there are six scalar wiring automorphisms, and the signed action
has a negative loop iff $l\ne r$.

**⟨1⟩1. Enumerate local orders** (`allPermutations`). Every permutation of
$[0,1,2]$ has length three and entries below three. Checking the $3^3$
triples of bounded entries leaves precisely the six listed orders. Each
listed order passes the permutation test.

**⟨1⟩2. Count the stabiliser** (`automorphisms_exact`). A slot pullback $p$
and label pushforward $q$ fix the identity exactly when $q(p(i))=i$ for
each $i$. For each of the six choices of $p$ there is exactly one
$q=p^{-1}$. Lean separately filters all 36 pairs and checks both
distinctness and the exact predicate. This count does not follow from the
orbit size alone.

**⟨1⟩3. Check all sign assignments** (`verified`, `cancellation_iff`).
The slot swaps reach all six wirings. If $l=r=0$, all paths are positive.
If $l=r=1$, every step changes both the parity of the wiring and the sign
bit, so returning to the identity requires an even number of steps.
If $l\ne r$, applying generators 0 and 2 preserves the wiring and flips
the sign. Prepending that loop to any path reaches the other sign.
Lean checks the five-edge or eleven-edge tree for each of the four cases
by kernel reduction. Apply ⟨1⟩5 of the previous proof. **QED.**
