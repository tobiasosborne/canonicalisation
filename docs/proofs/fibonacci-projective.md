# Projective order on a fixed Fibonacci charge

[Lean order calculation](../../lean/Canon/FibonacciOrder.lean) ·
[Lean projective separation](../../lean/Canon/FibonacciProjective.lean) ·
[Exact matrix tests](../../tests/fibonacci_projective.rs)

**Assume** a commutative ring $K$ into which the integers embed, and
$z\in K$ with $1+z+z^2+z^3+z^4=0$. Take the Fibonacci fusion rules
$\tau^2=1+\tau$, the normal form with $a=z+z^{-1}$ and crossings
$R^{\tau\tau}_1=z^2$, $R^{\tau\tau}_\tau=-z$. Write $M$ for the
action of $\sigma_1\sigma_2^{-1}$ on three copies of $\tau$ with total
charge $\tau$, in the order $1,\tau$ of the first fusion. We compare
operators in this same basis. No phase reference from the other total
charge is used.

**Claim** For any nonnegative $m,n$, there is a $c\in K$ with
$M^m=cM^n$ if and only if $m=n$. This implies infinite projective
order for all four complex choices of $z$.

**⟨1⟩1. Restrict the product.** The two legal paths ending at $\tau$
are $(\tau,1,\tau)$ and $(\tau,\tau,\tau)$. Every product of
generators vanishes on illegal paths and between distinct total charges
(*eval_supported*). In the sum defining multiplication of two such
operators only these two terms remain (*block_mul*). Concatenating the
words for two powers adds the exponents (*powers_add*).

**⟨1⟩2. Determine the possible factor.**

* **⟨2⟩1.** With
  $F=\left(\begin{smallmatrix}a&1\\a&-a\end{smallmatrix}\right)$ and
  $D=\operatorname{diag}(z^2,-z)$ the block is
  $M=DFD^{-1}F$. Indeed the first crossing acts in the path basis and
  the inverse second crossing acts after changing to its fusion basis
  (*twine_entry*). As $a^2+a=1$, $F^2=I$, so $\det M=1$
  (*determinant_twine*).
* **⟨2⟩2.** By ⟨1⟩1 the usual two by two determinant product formula
  applies. Induction gives $\det(M^k)=1$ for every $k$
  (*determinant_powers*).
* **⟨2⟩3.** If the two blocks differ by $c$, taking determinants
  gives $1=c^2$. Thus $M^{2m}=M^{2n}$ (*remove_factor*).
  This works even if the only available assumption is the embedding of
  the integers, without assuming that $K$ is a field.

**⟨1⟩3. No positive power has trace two.**

* **⟨2⟩1.** By ⟨1⟩2 and direct multiplication, the characteristic
  polynomial is $X^2-a^2X+1$ (*twine_recurrence*). Write
  $T_r=\mathrm{tr}(M^r)$. Then $T_0=2$, $T_1=1-a$ and
  $T_{r+2}=(1-a)T_{r+1}-T_r$.
* **⟨2⟩2.** Write $T_r=p_r-q_ra$ for positive $r$. The recurrence
  gives $(p_1,q_1)=(1,1)$, $(p_2,q_2)=(0,3)$. For two successive
  pairs $(p,q),(u,v)$ the next is $(u+v-p,u+2v-q)$ (*trace_powers*).
  The conditions $0<q\le v$, $p,u\ge0$ and $p\le u+v$ hold initially
  and are preserved by substitution. In particular every $q_r$ is
  positive (*traces_positive*).
* **⟨2⟩3.** If $T_r=2$, then $p_r-2=q_ra$. Substitute this in
  $a^2+a=1$ after multiplying by $q_r^2$ and complete the square.
  By injectivity on integers the resulting equality
  $(2(p_r-2)+q_r)^2=5q_r^2$ holds in $\mathbb Z$. Reducing modulo
  five first forces five to divide the left square root and then
  to divide $q_r$. Dividing both roots by five gives the same
  equation with smaller positive $q_r$, impossible by descent
  (*five_descent*, *trace_ne_two*).

**⟨1⟩4. Separate the exponents.** If the doubled exponents differ,
write the larger as $d$ plus the smaller with $d>0$. By ⟨1⟩1 and
⟨1⟩2 we have $M^d B=B$ where $B$ is the smaller power and has
determinant one. Multiply on the right by its adjugate and take
traces (*cancel_trace*). This gives $T_d=2$, contradicting ⟨1⟩3.
Therefore $m=n$. The converse takes $c=1$. QED (*projective_powers*).

## Reproduction and limits

Run `cargo +1.85.0 test --locked --test fibonacci_projective` for a
separate finite check. For each of the four embeddings the test evaluates
the words for powers zero through ten in Rust. It compares all pairs by
the six minors of the two flattened matrices. Over a field these vanish
for proportional rows. Conversely, taking any nonzero entry of the first
row as pivot, each vanishing minor forces the same ratio on every other
entry. The test checks that both rows are nonzero. As a positive control
it appends $(\sigma_1\sigma_2)^3$, which changes the matrix but passes
the projective comparison for these inputs.

The quantified result is a statement about one explicit cyclic subgroup.
It gives no density theorem, braid group faithfulness, or decision
procedure for arbitrary braid words. Rust matrix evaluation can run out
of arithmetic range or exceed its path budget. The Lean proof uses
neither bound.
