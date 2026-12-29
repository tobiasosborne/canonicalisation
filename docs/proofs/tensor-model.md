# Tensor monomials, their action and the slot search

This proof covers the meaning of the [tensor interface](../tensor.md), its
translation to a signed action, and the Rust
[slot search](../../src/tensor/search.rs). It is a proof about the
algorithm. The answer for one input can be checked in Lean by
[tensor replay](tensor-replay.md), which trusts no search.

## Setting

**Given** declarations as in the [file format](../tensor.md#file-format).
There are index types with a metric, tensor kinds with a rank, slot types,
signed slot moves, a grade and an order rule, and names. A *product* is a
list of factors in written order with a label in each slot. Its number of
pairs of each type is part of it. Signs are bits, and 1 means minus.

The rules change a product and carry a bit.

- **R1.** Apply a slot move of a factor, with its bit.
- **R2.** Exchange two neighbouring factors unless both are ordered. The bit
  is 1 iff both are odd.
- **R3.** Exchange two pairs of one type, with bit 0.
- **R4.** Exchange the ends of a pair if its type has a metric, with bit 1
  iff that is antisymmetric.

Let $V$ be the rational vector space on all products, divided by $u=(-1)^bv$
for each rule from $u$ to $v$ with bit $b$.

The *normal order* of a product has the ordered factors first and then the
others sorted by kind, both stable. Its list of kinds is the *frame*. The
bit $ν$ counts inverted pairs of odd factors modulo two. The *word* $x$
lists the labels in normal order. The [compiled
action](../tensor.md#the-compiled-action) generates a group $G$ of signed
permutations of slots, pair ends and occurrences.

**Claims.**

- **M1.** Let products $u,v$ have the same numbers of pairs. Rules lead from
  $u$ to $v$ with bit $b$ iff the frames agree and some $g∈G$ with bit
  $b+ν(u)+ν(v)$ takes the word of $u$ to that of $v$.
- **M2.** Let $c$ be the least word in the orbit of $x$, reached with bit
  $t$. If an odd element of $G$ fixes $x$ then $u=0$ in $V$. Otherwise
  $u=(-1)^{t+ν}\hat c≠0$, where $\hat c$ is the product with this frame and
  word. Distinct nonzero $\hat c$ are linearly independent.
- **M3.** The equations of M2 hold for the values of $u$ and $\hat c$ in
  every realisation of the declarations.
- **M4.** With $h_i$ the number of slot permutations of factor $i$, $n_k$
  the number of factors of a commuting kind $k$, and $d_τ$ pairs of type
  $τ$,
  $$|G|=2^{ω}\prod_i h_i\prod_k n_k!\prod_τ e_τ^{d_τ}\,d_τ!$$
  where $e_τ$ is 2 with a metric and 1 without. Here $ω$ is 1 iff
  products of the slot moves of some factor change just the sign.
- **M5.** If its budget suffices, the slot search returns $c$, an element of
  $G$ from $x$ to $c$, generators of the stabiliser $G_x$, and its order.

M5 needs that every slot group occurring has at most 128 permutations or
contains all permutations of the slots. Call a factor of the second kind,
with at least three slots, *full*. It is recognised by an exchange of two
slots whose images under the moves connect all slots.

## The model

**⟨1⟩1. M1 holds.**

> **⟨2⟩1. One rule becomes one element of $G$.** Let a rule with bit $b$
> lead from $u$ to $v$.
>
> R1, R3 and R4 act on the word like generators of families 1, 4 and 3.
> The third rule for two pairs that are not neighbours is a product of
> neighbouring exchanges. The order of the factors and $ν$ do not change.
>
> For R2 let the factors be $A,B$. If they have the same kind, it is a
> commuting one. No factor lies between them, so they are neighbours in
> normal order, and the rule exchanges them there. This is a generator of
> family 2 with bit $b$, and $ν$ stays the same since it depends on the
> list of kinds only. If the kinds differ then the sort keys differ, since
> at most one is ordered. The normal order of the factors stays the same.
> Exactly one pair changes between inverted and not inverted, which
> changes $ν$ by $b$. Take $g=1$.
>
> **⟨2⟩2.** Compose the elements of ⟨2⟩1 along a sequence of rules. This
> proves one direction.
>
> **⟨2⟩3. The converse.** Sort $u$ by exchanging inverted neighbours. Two
> such factors are not both ordered, so R2 applies, and the total bit is
> $ν(u)$. In normal order each generator of $G$ is one rule with the same
> bit. $G$ is finite, so $g$ is a product of generators. Apply their rules
> and undo the sorting for $v$. QED.

**⟨1⟩2. M2 holds.**

> **⟨2⟩1.** If an odd $g∈G$ fixes $x$, then M1 gives a sequence of rules from
> $u$ to $u$ with bit 1. So $u=-u$ and $u=0$.
>
> **⟨2⟩2.** Otherwise all $g$ from $x$ to $c$ have the same bit $t$. The word
> $\hat c$ is in normal order, so $ν(\hat c)=0$. M1 gives $u=(-1)^{t+ν}\hat c$.
>
> **⟨2⟩3.** Define a linear function $φ$ on products by $φ(v)=(-1)^b$ if rules
> with bit $b$ lead from $\hat c$ to $v$, and $φ(v)=0$ if none do. The bit is
> unique, since two different bits would give rules from $\hat c$ to itself
> with bit 1, hence an odd fixer of $c$ and of $x$. The function respects all
> four rules, so it is defined on $V$. It is 1 on $\hat c$ and 0 on all
> other canonical products. This shows $\hat c≠0$ and independence. QED.

**⟨1⟩3. M3 holds.** A realisation takes values in a $\mathbb Z_2$-graded
algebra over a field of characteristic zero. It gives each tensor components
of its grade that satisfy its slot moves. Components of two tensors commute
up to the sign of R2 unless both are ordered. A pair is summed over a basis
and its dual basis with respect to the metric, or over a basis of a space and
its dual space.

> **⟨2⟩1.** R1 and R2 hold for each term of the sum. R3 renames summation
> variables. For a form $η$ with bit $e$, exchanging the two arguments of its
> inverse gives $(-1)^e$, which is R4.
>
> **⟨2⟩2.** So the value is a linear function on $V$. Apply M2. QED.

The [component test](../../tests/tensor/components.rs) evaluates random
realisations with matrices over an exterior algebra.

**⟨1⟩4. M4 holds.**

> **⟨2⟩1.** Every element is a product $abd$ with $a$ from the slot moves, $b$ a
> permutation of equal commuting factors and $d$ a renaming of pairs with
> exchanged ends. The renamings commute with the others, and $b$ normalises
> the slot moves.
>
> **⟨2⟩2.** Forget the bit. The images determine $b$ by the hidden labels, then
> $d$ by the other labels and $a$ by the slots. Each family is free to take
> all its values, which gives the product without $2^ω$.
>
> **⟨2⟩3.** The kernel of forgetting the bit contains only the identity with
> either bit. Suppose $abd$ has trivial images. By ⟨2⟩2 $b$ and $d$ are
> trivial and have bit 0, and $a$ is a product of elements of the slot groups
> that move no slot. Its bit is 1 for some choice iff one factor allows it.
> QED.

## The slot search

Two facts reduce the problem. Every pair occurs in the word, so an element of
$G$ that fixes $x$ is determined up to $ω$ by its action on slots and
factors. And the best names for the pairs can be read off.

Let an *arrangement* $σ$ send every factor to a place of its own kind and
its slots to the slots there, by an element of its slot group. An ordered
factor keeps its place. If $σ$ is fixed, only the names of the pairs are
free. At a position in reading order call an end *first* if its partner has
not been read.

**⟨1⟩5. Greedy names.** For each $σ$ the least word $w(σ)$ gives the $j$-th
first end of a type the number $j$ among the pairs of this type, counted
from zero. With a metric it gets the first label of that pair. Without one
it keeps its end.

> **⟨2⟩1.** Read from left to right. The label of a second end and of a name
> is determined by the labels before it. At a first end the pairs already
> used are those of earlier first ends. The pairs of a type have increasing
> labels, so the least unused pair gives the least label, whichever end is
> required. With a metric the first end of that pair is less and allowed.
>
> **⟨2⟩2.** Any two unused pairs are exchangeable at that moment, so the
> choice does not restrict what follows. By induction the word is least. QED.

Three consequences are used below. Within a type, the labels of first ends
increase with the position. A second end has a greater label if its first
end stands later. A second end has a smaller label than any first end at the
same position.

**⟨1⟩6. States.** A state after $u$ places has a word $w$ for these places
and a list $D$ of *decisions*, each saying that an input slot $s$ is at a
position $p$. It stands for the set $S(w,D)$ of all arrangements $σ$ whose
word starts with $w$ and that satisfy $D$. The implementation stores

- for some factors a place and a set $E_f$ of slot permutations, as a list or
  as in ⟨1⟩10,
- cells, each with a set $F$ of the other factors of one kind and a set $P$ of
  *waiting* places among the first $u$.

The *pattern* of a factor is its least block of labels if all partners in
other factors are unread, counting pairs from the start of the block. $C_f$
is the set of slot permutations that give it.

**Invariant.** $σ∈S(w,D)$ iff every factor with a place goes there by an
element of $E_f$, and in every cell the places in $P$ get distinct factors
$f∈F$ that have the least pattern in $F$, by elements of $C_f$. The other
factors of $F$ go to later places without any condition. If later places
remain, more than $|P|$ factors have the least pattern.

It holds at the start. There is one cell for each ordered factor and one for
each commuting kind, with no waiting places.

**⟨1⟩7. One step.** Let $u$ be the next place and $F,P$ its cell. For a factor
$f∈F$ and a slot permutation $h$, consider all $σ∈S(w,D)$ that put $f$ at $u$
by $h$. `try_place` reads their least block.

> **⟨2⟩1. Labels from left to right.** A name is fixed. An end whose partner
> stands earlier in the block is a second end. Otherwise let $t$ be the
> partner, in a factor $g$.
>
> If $g$ has a place, all elements of $E_g$ are possible. The least label
> comes from the elements that put $t$ first. If $g$ is in a cell with a
> waiting place and has the least pattern there, it can take the first
> waiting place not used before in this block. Its positions there precede
> those at other waiting places, and $C_g$ is treated like $E_g$. In both
> cases a second end is less than a first end. If neither applies, $g$ comes
> later and the label is that of a new pair.
>
> Each condition restricts one factor $g$ only. So what is left still has
> the form of the invariant, and the greedy labels are least.
>
> **⟨2⟩2. Unlinked factors.** Call $f$ linked if some partner can be at a
> finished place. The block of an unlinked $f$ is its pattern, shifted by the
> pairs in use. So among unlinked factors those with the least pattern and
> $h∈C_f$ give the least block. Suppose a factor with the least pattern in $F$
> is linked. Take $h∈C_f$. At the first slot with a possible partner the label
> becomes that of a second end, and the earlier ones are the same. This is
> less than the pattern. So an unlinked factor is relevant only if it has the
> least pattern in $F$, and testing one is enough. `step` does this.
>
> **⟨2⟩3. Skipped factors.** Let the first label of the best block belong to
> a pair whose first end is at place $v$. Factors are tried in the order of
> their patterns. If one of the remaining factors could start with a name,
> so could the first one, and the best block would start with a name. So
> they start with an end of a pair. If their partners can only be at places
> after $v$, this first label is greater by the consequences of ⟨1⟩5. They
> are skipped.
>
> **⟨2⟩4. No second end in the least block.** Then the block is the least
> pattern of $F$, attained by all unlinked $f$ with this pattern, and by no
> linked one. In fact ⟨2⟩2 shows that no factor with the least pattern is
> linked. Exactly those $σ$ remain that put such a factor at $u$ by an element
> of $C_f$. This adds $u$ to $P$ and decides nothing.
>
> **⟨2⟩5. Second ends in the least block.** Let `choices` contain one entry for
> each list of input slots at the second ends whose partners lie in other
> factors, over all $(f,h)$ that give the least block. These lists differ in
> their decisions, so the choices describe disjoint sets. Together they cover
> all $σ$ with the least block. For one list, $f$ is determined, $h$ ranges
> over the merged set, and the labels say exactly where each partner stands.
> By ⟨2⟩1 this restricts $E_g$, or gives $g$ a place. The rest of the cell is
> unchanged. So each choice is a state with the new decisions.
>
> **⟨2⟩6. Full cells.** If as many places wait as there are factors with the
> least pattern, these factors are exactly the ones there. `apply` splits the
> cell. The remaining factors form a cell without waiting places. This
> restores the last part of the invariant. QED.

**⟨1⟩8. The search returns the least word.**

> **⟨2⟩1.** `descend` follows least blocks and first choices to a state after
> all places. All its arrangements give the same word, which becomes the
> best word $b$.
>
> **⟨2⟩2.** `probe` explores another choice depth first. By ⟨1⟩7 a block is
> least for its state. If it exceeds that of $b$, all arrangements of the
> state give greater words. If it is less, a smaller word exists and the
> search continues there. If it is equal, all choices are tried until one
> gives $b$ or all are excluded.
>
> **⟨2⟩3. Omitted choices.** Let $α$ be a symmetry of $x$, seen as a permutation
> of input slots and factors. Then $w(ασ)=w(σ)$, where $ασ$ applies $α$ first.
> If $α$ fixes the slots in $D$, then $σ↦ασ$ permutes $S(w,D)$ and
> the choices there. Two choices exchanged in this way have the same words.
> So one of them is enough. `next_choice` uses only symmetries that fix all
> decided slots on the way.
>
> **⟨2⟩4. Rejoining.** Suppose a probe has reached place $u$ with the word of $b$
> so far and has used the same factors as the best arrangement $σ$. Suppose
> also that one of its arrangements $σ'$ agrees with $σ$ on every slot of
> these factors whose partner is in another factor. Use $σ'$ for these
> factors and $σ$ for the rest. All later labels are those of $σ$, since they
> depend on the rest and on the positions of these partners. So this
> arrangement gives $b$.
>
> **⟨2⟩5.** `settle` treats the levels of the path from the last one up.
> When it ends, every choice at every level is on the path, is excluded, or
> is equivalent to one of these. If a smaller word appears, the path above
> that level stays, and the choices already excluded there have words greater
> than an earlier best word. They stay excluded. The best word decreases each
> time, so this ends. By induction from the last level, $b$ is least in each
> state on the path, and so among all arrangements. By ⟨1⟩5 it is $c$. QED.

**⟨1⟩9. The search returns the stabiliser.** Let $A$ be the group of symmetries
of $x$ as permutations of slots and factors. For a state $S$ on the path let
$A_S$ be the subgroup that fixes its decided slots, and $M_S⊆S$ the set of
arrangements that give $b$.

> **⟨2⟩1. $A_S$ acts on $M_S$ simply transitively.** It acts by ⟨1⟩8. Let
> $σ,σ'∈M_S$ and let $α$ apply $σ$ and then the inverse of $σ'$. Both words are
> equal and each end occurs once, so $α$ keeps names, pairs and kinds and
> consists of allowed moves. It is a symmetry. Both $σ$ and $σ'$ put a decided
> slot at the same position, so $α$ fixes it. No other $α$ takes $σ'$ to $σ$.
>
> **⟨2⟩2. Leaf.** At the last state $M_S=S$. By the invariant its size is the
> product of $|F|!$ for each cell, of $|C_f|$ for each factor in a cell, and of
> $|E_f|$ for each other factor. The symmetries of `retain_free` exchange two
> factors of one cell or change one slot permutation, and they generate $A_S$.
> For the latter, the quotients in $E_f$ form a group by ⟨2⟩1, and
> `coset_generators` keeps elements until their quotients generate it.
>
> **⟨2⟩3. One level.** Let the state $S$ have the choices $S_1,…,S_k$ with the path
> in $S_1$. The sets $M_{S_i}$ are disjoint and cover $M_S$. $A_S$ permutes
> them, and is transitive on the nonempty ones by ⟨2⟩1. So
> $|A_S|=r\,|A_{S_1}|$, where $r$ is the number of nonempty ones. These are the
> choices that known symmetries join with $S_1$, since every other one was
> excluded. $A_{S_1}$ and the symmetries that join them generate $A_S$. The
> code multiplies these numbers and keeps these symmetries.
>
> **⟨2⟩4.** At the first state $A_S=A$. Each $α∈A$ extends to an element of $G_x$
> by a unique renaming of pairs. Its bit is the sum over the slot moves, the
> exchanges of odd factors and the exchanged ends of antisymmetric pairs. The
> code computes it from two arrangements. By M4 these elements and, if $ω=1$,
> the odd identity generate $G_x$, and $|G_x|=2^ω|A|$. QED.

## Full factors

The permutations of a full factor are not listed. Some symmetries of $x$ are
known in advance instead. They exchange

- two slots of a full factor with the same name,
- the ends of a contraction of a full factor with itself, if the type has a
  metric, or two such contractions,
- two parallel lines, which are contractions between the same two full
  factors. Without a metric their upper ends have to be in the same factor.

Let $P$ be the group they generate, as permutations of slots. Its order is a
product of factorials and powers of two. Fix an order of the members of
each such family. An arrangement is *sorted* if positions increase in this
order, for parallel lines in either factor.

**⟨1⟩10. One place.** Let $f$ be full. For the factor at the next place let
the state be as in ⟨1⟩6, and take sorted arrangements only.

> **⟨2⟩1. Its least block.** All orders of the slots are allowed. At each
> position the least label comes from a name if one is left. Then come second
> ends of earlier pairs. Next is the first end of a contraction within $f$,
> followed by its second end, and at last the ends whose partners come later.
> Without a metric the upper ones of these are less.
>
> **⟨2⟩2. Its positions.** So names, second ends, inner contractions and first
> ends follow each other in the block. A partner of one of these first ends
> can be at any first position not yet decided, of its direction. The least
> label for its second end comes from the first such position. So the decided
> ones are always an initial part, and $E_f$ is given by its end. This is
> `Slots::Full`. The $E_g$ of a full partner $g$ in ⟨1⟩7 is restricted in the
> same way.
>
> **⟨2⟩3. Parallel lines.** When the later one of two full factors is placed,
> all lines between them become second ends at once if they do at all. The
> labels increase along the block, and so do the positions of the partners.
> The two orders agree. `place_full` offers a line only after the ones before
> it in its family, and keeps all other ways to get the least label. By
> ⟨2⟩1 this gives all sorted arrangements with the least block. The choices
> differ in their decisions. If there are more than 1,024, the search
> stops as with an exceeded budget. QED.

**⟨1⟩11. Sorted arrangements suffice.** Let $A°$ be the symmetries in $A$ that
take each family to a family and preserve the order in it.

> **⟨2⟩1.** Each $α∈A$ maps families to families, since it preserves names,
> partners, directions and full factors. So $P$ is normal in $A$. There is a
> unique $π∈P$ such that $πα$ preserves the orders. Hence
> $P∩A°=1$, $A=PA°$ and $|A|=|P|\,|A°|$.
>
> **⟨2⟩2.** $P$ acts freely on the arrangements with the same word. Each of its
> orbits contains one sorted arrangement, so the least word is attained by
> one. This and ⟨1⟩10 give ⟨1⟩8 for sorted arrangements.
>
> **⟨2⟩3.** In ⟨1⟩9 use $A°$ and sorted arrangements. If $σ$ and $σ'$ are
> sorted and have the same word, the symmetry from one to the other takes
> the $i$-th member of a family in the order of positions to the $i$-th member
> of another family. So it lies in $A°$. Conversely $ασ$ is sorted if $σ$ is
> and $α∈A°$. The rest of the proof is unchanged. The code adds generators of
> $P$ and the factors of its order at the end (`hidden_symmetries`). QED.

M5 follows from ⟨1⟩8, ⟨1⟩9 and ⟨1⟩11. An odd element of $G_x$ exists iff one of
its generators is odd. This decides the sign by M2.

## The other methods

**⟨1⟩12.** All methods solve the same problem for the word $x$ and the group $G$.

> **⟨2⟩1.** The [coset search](coset-search.md) takes the compiled action
> itself. The sign, transport and symmetries are read from its result.
> Hidden labels give the permutation of the factors.
>
> **⟨2⟩2.** Without pairs, and if every factor has a slot, $G$ is the group of a
> [block shape](block-sort.md). It has a row of ordered factors and of copies of
> each commuting kind. The hidden labels follow the slots, so they add
> nothing to the group. Symmetries of the least word are moved back along the
> transport. QED.

## Cost and limits

Let there be $N$ factors with $n$ slots, and let $H$ bound the number of listed
permutations of one factor. A node tests at most $NH$ pairs $(f,h)$. This
takes $O(nH^2)$ steps for bounded numbers of links. For a full factor of rank
$r$ it takes $O(r^3)$ steps for each choice. A state takes $O(N+n)$ words, and
one is stored for each level with a choice.

The number of nodes is not bounded by a polynomial. The problem contains
the isomorphism of graphs, by placing a symmetric tensor on each vertex.
Regular graphs that look the same near every vertex are hard. The budget
turns this into an error.

A certificate for `certify` comes from the coset search. That search bounds
the labels of dummies by orbits, not by order of appearance, and can visit
many more nodes. An input can therefore have an answer within a budget but no
certificate.

The proof covers the algorithm as described. That the Rust code follows it is
supported by [tests](../../tests/tensor/main.rs) against three programs that
share no code with it. They apply the four rules until nothing new appears,
list all elements of $G$, and evaluate random components.
