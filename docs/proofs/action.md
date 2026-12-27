# Validation and the signed action

The declarations are in [Canon.Action](../../lean/Canon/Action.lean), in
namespace `Canon`. Write $R_k$ for `List.range k`, the increasing list of
naturals strictly below $k$. Indexing starts at zero. Write $u \sim v$ for
`List.Perm u v`, which preserves multiplicity as well as membership.

A `Word` is a list of naturals. A `State` is a pair $(x,b)$ of a word and a
Boolean sign. For a `Generator` $g$, write $p$, $q$, and $e$ for
`g.positions`, `g.labels`, and `g.negative`.

- `ValidWord n m x` means $|x|=n$ and $a<m$ for every $a\in x$.
- `Generator.Valid g n m` means $p\sim R_n$ and $q\sim R_m$.

Neither predicate restricts a sign. All sizes below are natural numbers.

## 1. Testing one permutation

**Claim** (`checkPerm_iff`, private). For any $k$ and list $u$,
`checkPerm k u` returns true exactly when $u\sim R_k$.

1. **⟨1⟩1. Identify the two tests.** Let $d=|u|$ and let $v$ be the
   nondecreasing merge sort of $u$. By `checkPerm`, Boolean conjunction,
   and correctness of Boolean equality, acceptance means
   $d=k$ and $v=R_d$. The length test runs first. The range uses the
   measured length $d$, so an oversized declaration cannot enlarge it.
2. **⟨1⟩2. Assume acceptance. Prove $u\sim R_k$.**
   1. **⟨2⟩1.** By `List.mergeSort_perm`, $v\sim u$.
   2. **⟨2⟩2.** Reverse that permutation and substitute $v=R_d=R_k$
      from ⟨1⟩1.
3. **⟨1⟩3. Assume $u\sim R_k$. Prove acceptance.**
   1. **⟨2⟩1.** Permutations preserve length, and $|R_k|=k$, so $d=k$.
   2. **⟨2⟩2.** Transitivity gives $v\sim R_k$ via $u$.
   3. **⟨2⟩3.** Natural order is total and transitive. Thus
      `List.pairwise_mergeSort` makes $v$ nondecreasing.
      `List.pairwise_le_range` gives the same property for $R_k$.
   4. **⟨2⟩4.** By antisymmetry of natural order and
      `List.Perm.eq_of_pairwise`, these two ordered permutations are equal.
      Hence $v=R_k=R_d$, the second test.
4. **⟨1⟩4. QED.** Steps ⟨1⟩2 and ⟨1⟩3 prove both implications.

## 2. Validating the whole input

**Claim** (`validInput_iff`). For any $n,m,x,gs$, `validInput n m x gs`
returns true exactly when `ValidWord n m x` holds and every $g\in gs$
satisfies `Generator.Valid g n m`.

1. **⟨1⟩1. Characterize the word test.**
   1. **⟨2⟩1.** The length comparison succeeds exactly when $|x|=n$.
   2. **⟨2⟩2.** By `List.all_eq_true` and correctness of `decide`, the
      label scan succeeds exactly when every member of $x$ is below $m$.
   3. **⟨2⟩3.** Their conjunction is `ValidWord n m x`.
2. **⟨1⟩2. Characterize the generator scan.**
   1. **⟨2⟩1.** Fix a generator in $gs$. Apply §1 to $(n,p)$ and $(m,q)$.
      The two tests together are equivalent to $p\sim R_n$ and $q\sim R_m$.
   2. **⟨2⟩2.** Apply `List.all_eq_true` to quantify this equivalence over
      all members of $gs$.
3. **⟨1⟩3. QED.** `validInput` conjoins the tests of ⟨1⟩1 and ⟨1⟩2.

For $n=0$, the word and all position tables must be empty. For $m=0$,
no natural can be a word entry, so the word must be empty and $n=0$.
The label tables must then be empty too. An empty generator list satisfies
the universal condition for any valid word.

## 3. Exact action and preservation

**Assume** `Generator.Valid g n m` and `ValidWord n m x`. Let
$(y,c)$ be `Generator.step g (x,b)`.

**Prove** $c=b\mathbin{\mathrm{xor}}e$, $y[j]=q[x[p[j]]]$ for every
$j<n$, and `ValidWord n m y`.

1. **⟨1⟩1. Determine the sign** (`Generator.step_sign`). The second
   projection of `Generator.step` is $b\mathbin{\mathrm{xor}}e$ by
   definition, even without the validity hypotheses.
2. **⟨1⟩2. Establish the lengths.**
   1. **⟨2⟩1.** By permutation invariance of length and `List.length_range`,
      $|p|=n$ and $|q|=m$ (`Generator.Valid.positions_length`,
      `Generator.Valid.labels_length`).
   2. **⟨2⟩2.** Mapping over $p$ preserves its length. Thus $|y|=n$
      (`Generator.Valid.step_length`).
3. **⟨1⟩3. Establish both lookup bounds.**
   1. **⟨2⟩1.** If $j<|p|$, then $p[j]\in p$, hence $p[j]\in R_n$.
      Thus $p[j]<n=|x|$ (`Generator.Valid.position_index`).
   2. **⟨2⟩2.** If $i<|x|$, then $x[i]\in x$, so $x[i]<m=|q|$
      (`Generator.Valid.label_index`).
4. **⟨1⟩4. Evaluate one output entry** (`Generator.Valid.step_getElem`).
   1. **⟨2⟩1.** For any $i<|x|$, `List.getElem?_eq_getElem` turns the
      optional word lookup into `some` of $x[i]$. By ⟨1⟩3 the optional
      label lookup likewise gives `some` of $q[x[i]]$. Each `getD`
      therefore returns its present value (`Generator.Valid.lookup`, private).
   2. **⟨2⟩2.** Fix $j<n$. By ⟨1⟩2 this indexes both $p$ and $y$.
      By `List.getElem_map`, the map uses $i=p[j]$ at this entry.
      Apply ⟨1⟩3 and ⟨2⟩1 to obtain $y[j]=q[x[p[j]]]$.
5. **⟨1⟩5. Prove preservation** (`Generator.Valid.step_valid`).
   1. **⟨2⟩1.** Take any $a\in y$. By `List.mem_iff_getElem` there
      exists $j<|y|=n$ with $y[j]=a$.
   2. **⟨2⟩2.** By ⟨1⟩4, $a$ is an entry of $q$. Since $q\sim R_m$,
      $a\in R_m$ and $a<m$. Together with ⟨1⟩2 this proves validity.
6. **⟨1⟩6. QED.** Combine ⟨1⟩1, ⟨1⟩4, and ⟨1⟩5.

## 4. Injectivity on valid states

**Claim** (`Generator.Valid.step_injective`). Assume $g$ is valid at
$(n,m)$, both $x$ and $z$ are valid words at these dimensions, and
`g.step (x,b) = g.step (z,c)`. Then $(x,b)=(z,c)$.

1. **⟨1⟩1. Recover the sign.** Equality of second projections gives
   $b\mathbin{\mathrm{xor}}e=c\mathbin{\mathrm{xor}}e$.
   By `Bool.xor_left_inj`, $b=c$.
2. **⟨1⟩2. Recover the word.** Both words have length $n$. By
   `List.ext_getElem`, it suffices to prove equality at any common index $i$.
   1. **⟨2⟩1.** As $i<n$, we have $i\in R_n$. From $p\sim R_n$
      obtain $i\in p$. Thus the map visits every input position.
   2. **⟨2⟩2.** The equal first projections are maps over the same list
      $p$. By `List.map_inj_left` their functions agree at the member $i$.
      Apply `Generator.Valid.lookup` to each side to get $q[x[i]]=q[z[i]]$.
   3. **⟨2⟩3.** By `List.nodup_range` and `List.Perm.nodup_iff`,
      $q$ has no duplicates. Both indices in ⟨2⟩2 are in bounds by
      `Generator.Valid.label_index`. Hence `List.Nodup.getElem_inj`
      gives $x[i]=z[i]$.
3. **⟨1⟩3. QED.** Apply `Prod.ext` to ⟨1⟩2 and ⟨1⟩1. With $n=0$ the
   word comparison is vacuous and the sign argument still applies.
