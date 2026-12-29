# Transporters, projective classes and associators

[Pointed model](../../lean/Canon/Pointed.lean) ·
[Bar compiler](../../lean/Canon/Bar.lean) ·
[Torus solver proof](torus.md) ·
[Rust API](../../src/pointed.rs) ·
[Worked example](../../examples/pointed.rs)

**Assume** a finite labelled group $G$ with identity $1$ (index zero),
a finite nonempty right $G$-set $X$, and normalised additive phases in
$\mathbb Q/\mathbb Z$. The physical gauge group allows all real turns
modulo one. Group and object labels stay fixed. All cochains vanish if
a group argument is the identity. A table uses row-major order with the
last group coordinate fastest. For an ambient associator or an ordinary
projective representation take $X$ to be a point.

**Claim** The algorithm computes internal Hom bases and coherent
composition, decides existence of a module at fixed associator, and
classifies composition tables at fixed action and twist. On a point it
decides equality of $H^2(G,U(1))$ classes of projective data for trivial
twist and $H^3(G,U(1))$ classes of associators. Each decision has a
replayable certificate. The Klein four group has precisely two projective
classes. The nontrivial parity associator on $C_2$ obstructs a point module
and permits a regular one.

## Action groupoid

**⟨1⟩1. Compute the basis.** Group validation checks closure, both units,
two-sided inverses and every associative triple. Checking $x1=x$ and
$(xg)h=x(gh)$ gives a right action, since action by $g^{-1}$ supplies the
inverse. Kernels are retained. For a simple object $x$, a homogeneous
simple $g$ contributes $\operatorname{Hom}(xg,y)$ to the degree-$g$
component of the internal Hom. In the split semisimple model this has
dimension one for $xg=y$ and zero otherwise. Filtering the group list
therefore gives the whole basis without repetition (*internalHom_exact*).
At $y=x$ this is exactly the stabiliser (*internalEnd*).

**⟨1⟩2. Compose.** Multiply the basis element from $x$ of degree $g$ by
one from $xg$ of degree $h$. The result is the basis element from $x$ of
degree $gh$ times the phase $\alpha(x,g,h)$. The action law proves the
target (*composite*). A mismatched source gives a composition error.
Restricting to $[x,x]$ gives the twisted stabiliser algebra object.
Normalisation supplies both unit laws. In a twisted ambient category the
associativity law includes the associator $\omega(g,h,k)$.

> **⟨2⟩1.** With the product in application order the left path contributes
> $\alpha(x,g,h)+\alpha(x,gh,k)$. The right path contributes
> $\omega(g,h,k)+\alpha(xg,h,k)+\alpha(x,g,hk)$.
> The input coefficients cancel. Thus associativity is precisely
> $d_2\alpha=-\omega$ (*associativity_iff*), where
> $d_2\alpha=\alpha(xg,h,k)-\alpha(x,gh,k)+\alpha(x,g,hk)-\alpha(x,g,h)$.
> The module associator has phase $-\alpha$.
>
> **⟨2⟩2.** Rephase the degree-$g$ arrow at $x$ by $u(x,g)$. This adds
> $d_1u=u(xg,h)-u(x,gh)+u(x,g)$ to $\alpha$. Substitution gives
> $d_2d_1u=0$ by cancellation using the action and group laws
> (*d₂_d₁*, *regauge*). All these moves have inverse $-u$. For commuting
> stabiliser elements $g,h$ the two orders acquire equal phases, so their
> difference is invariant (*commutator*).
>
> **⟨2⟩3.** The pointed pentagon is the equality of the three-step path
> $\omega(h,k,l)+\omega(g,hk,l)+\omega(g,h,k)$ and the two-step path
> $\omega(gh,k,l)+\omega(g,h,kl)$. Their difference is $d_3\omega$.
> A binary gauge adds the ordinary $d_2$ on the point (take the inverse
> basis change if using the opposite sign convention). Expanding
> $d_3d_2=0$ cancels all terms (*d₃_d₂*). Pointwise addition stacks
> coherent data by linearity, with the ambient twists adding too.

## Reduction to integral characters

**⟨1⟩3. Compile the signed faces.** A face is the integer row evaluating
a single cochain coordinate, or the zero row on identity slots. Its dot
product reads the cochain with those slots pinned to zero (*dot_face*).
Taking differences commutes with evaluation (*dot_diff*). Thus alternating
the faces gives exactly the maps of ⟨1⟩2 (*compile₁*, *compile₂*).
The Rust loops divide the flat index by successive powers of $|G|$.
Deleting the first vertex acts on $x$, deleting an interior vertex
multiplies its adjacent labels in order and deleting the last truncates.
Alternating signs give the same three, four or five terms. All input slots
and coherence rows are checked, including the unit rows.

**⟨1⟩4. Decide.** Solve $D u=b$ using the [torus theorem](torus.md),
with $D$ from ⟨1⟩3. For comparison set $b$ equal to the second table
minus the first. For module existence use $D=d_2$ and $b=-\omega$ on
every object. These are precisely the requirements of ⟨1⟩2. The two
certificate rules are as follows.

> **⟨2⟩1.** A gauge vector is accepted exactly when its size and unit
> slots are correct and direct application of the faces yields $b$.
> In the existence problem it is the requested composition table.
>
> **⟨2⟩2.** A cycle vector is accepted exactly when its length is correct,
> its boundary on all free columns vanishes over the integers and its
> pairing with $b$ is nonzero modulo one. Each signed face adds its
> coefficient to the corresponding boundary entry. Summation gives
> exactly $zD$, so the torus alternative proves exclusion of all gauges.
>
> **⟨2⟩3.** The torus theorem supplies one of these witnesses. A fixed
> trace yields equal normal forms iff such a gauge exists (*classify*,
> *classify₃*), and solving for a composition table succeeds iff one
> exists (*realise*). This is a class comparison algorithm for supplied
> cocycles. It does not enumerate every possible symmetry group or quotient
> by relabellings. Arithmetic failure or incompatible fixed data give no
> verdict.

## Two physical examples

**⟨1⟩5. Klein four.** Write $V=\{1,a,b,c=ab\}$ and
$\chi(f)=f(a,b)-f(b,a)$ for an ordinary normalised factor set.

> **⟨2⟩1.** The cocycle equations on $(a,a,b),(a,b,a),(b,a,a)$ imply
> $2\chi(f)=0$ by subtraction (*Klein.order_two*). Conversely, for each
> $2p=0$, $f_p(g,h)=p\,g_a h_b$ in binary coordinates is bilinear
> and hence a cocycle with $\chi(f_p)=p$ (*realised*).
>
> **⟨2⟩2.** Equality of invariants makes the difference $w$ a cocycle
> with $w(a,b)=w(b,a)$. Choose $2u(a)=w(a,a)$ and $2u(b)=w(b,b)$.
> Set $u(1)=0$ and $u(c)=u(a)+u(b)-w(a,b)$. This fits the two diagonal
> and both mixed generator entries. The cocycle equations on
> $(a,a,b),(b,a,a),(b,b,a),(a,b,b)$ force all products of a generator
> with $c$. The equation on $(a,b,c)$ fixes the last diagonal.
> Therefore $d_1u=w$ (*difference*, *symmetric*). Necessity follows
> from ⟨1⟩2. This proves *Klein.classify*.
>
> **⟨2⟩3.** In real or rational turns the equation $2p=0$ has exactly
> $p=0,1/2$ because $0\le 2p<2$ for the reduced representative
> (*Turn.order_two*, *klein_classes*, *klein_distinct* for rational turns).
> Thus the two classes commute and anticommute respectively. Stacking
> adds their invariants (*Klein.stack*). A mere projective sign on $C_2$
> is removable by $u(1_{\rm odd})=1/4$ (*Bar.c₂Gauge_exact*).
> Restricting gauges to signs would incorrectly retain this distinction.

**⟨1⟩6. Parity anomaly.** The only possibly nonzero value of a normalised
3-cochain on $C_2$ is the all-odd value $p$. Evaluating ⟨1⟩2 on four
odd arguments gives $2p=0$ and every remaining equation holds
(*parity_cocycle*). On three odd arguments a normalised binary coboundary
on a point vanishes. Hence $p=1/2$ is inequivalent to zero and forbids a
point module (*parity_obstruction*). On the regular action put
$\alpha(x,g,h)=-\omega(x,g,h)$. Its equation is exactly the ambient
pentagon on $(x,g,h,k)$ by ⟨1⟩2 (*regular_realises*). This proves the
claims by ⟨1⟩1–5. QED.

## Reproduce

Run the following from the repository root.

~~~sh
cargo run --locked --example pointed
cargo test --locked --test pointed
(cd lean && lake build Canon.Bar)
~~~

The [tests](../../tests/pointed.rs) independently multiply all potential
eight-element central extensions from sign tables on the Klein group.
They also cover seeded rephasings, cyclic carry cocycles, noncommutative
transporters, malformed data and false witnesses. The abstract Lean
proofs assume a group and action. The checks of raw table shape and laws,
flattening, Rust phase arithmetic and sparse elimination are tested Rust
implementation boundaries. The internal-Hom interpretation uses the stated
split semisimple hypothesis. Lean formalises the support and structure
coefficients.

## Replay Rust witnesses in Lean

[PhaseCheck](../../lean/Canon/PhaseCheck.lean) ·
[Reader](../../lean/PointedReplay.lean) ·
[Round trip and mutations](../../tests/pointed_replay.py)

~~~sh
(cd lean && lake build Canon.PhaseCheck)
cargo run --quiet --locked --example pointed -- --replay \
  | (cd lean && lake env lean --run PointedReplay.lean)
python3 tests/pointed_replay.py
~~~

The example emits four LF-terminated rows in this order.

| Tag | Entries | Meaning |
|---|---:|---|
| klein | 16 integers | Cycle separating the trivial and anticommuting factors |
| sign | 2 fractions | Arrow gauge for the projective sign on $C_2$ |
| point | 8 integers | Obstruction to the odd layer on one object |
| regular | 8 fractions | Composition for the same layer on the regular action |

Use one space between tokens. A fraction is an unsigned numerator and
positive denominator separated by a slash, with numerator strictly less
than denominator. The finite groups, ordering, actions and target phases
are defined independently in Lean and never supplied by the Rust witness.

**Assume** an integer matrix $D$, full distinct coordinate enumerations
and a right side $b$ in a decidable additive group.
**Claim** The two typed replay rules are sound. Over a divisible group
one of them always has evidence. Acceptance of the four rows after decoding
establishes the stated four assertions over rational turns.

**⟨1⟩1.** The gauge test ranges over every row, so acceptance is exactly
$Dx=b$ (*gauge_iff*). The obstruction test ranges over every column and
checks the pairing, so acceptance is exactly $zD=0$, $zb\ne0$
(*obstruction_iff*). These are exclusive by the transpose identity
(*excludes*) and exhaustive by the constructive torus theorem (*complete*).

**⟨1⟩2.** The instantiations check lengths against the coordinate lists,
read by index, and enforce the unit slots of both proposed gauges.
The four conclusions follow by ⟨1⟩1 and the face identities of ⟨1⟩3 in
the reduction above (*klein_sound*, *sign_sound*, *point_sound*,
*regular_sound*). QED.

The command runs compiled Lean definitions. Parsing and process execution
are outside the soundness proof. The generic typed replay rules work on any
matrix of the indicated form. This text interface only accepts the four
worked examples.
