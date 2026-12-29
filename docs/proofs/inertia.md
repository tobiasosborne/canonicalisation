# Which twisted class sums survive?

For an ordinary group algebra, the centre has a basis of conjugacy class
sums. In a twisted action groupoid algebra there are two changes. A
class can disappear altogether, and the coefficients within a surviving
class can have different phases.

[Worked example](../coefficients.md) ·
[Rust calculation](../../src/pointed/inertia.rs) ·
[Lean proof](../../lean/Canon/Inertia.lean) ·
[Matrix oracle](../../tests/inertia.rs)

## Statement

**H1.** A finite group $G$ acts on the right on a finite set $X$.
Write $[x,g]$ for the arrow from $x$ to $xg$. Products are in application
order. We use a normalised additive two-cocycle $\alpha$ with values in
an abelian group $P$ and a faithful multiplicative character $\chi$ into
a field. Set

$$
[x,g][xg,h] = \chi(\alpha(x,g,h))[x,gh].
$$

Products with unmatched endpoints are zero. [Associativity](pointed.md)
means
$\alpha(x,g,h)+\alpha(x,gh,k)=\alpha(xg,h,k)+\alpha(x,g,hk)$.
In the Rust interface $P$ is rational turns with the usual complex phases.

**H2.** A loop is a pair $p=(x,g)$ with $xg=x$. Let
$p^h=(xh,h^{-1}gh)$ and

$$
c(p,h)=\alpha(x,g,h)-\alpha(x,h,h^{-1}gh).
$$

**Claim.** The centre consists of vectors supported on loops whose
coefficients satisfy $z_{p^h}=\chi(c(p,h))z_p$. Its dimension is the
number of loop orbits having no obstruction. At $p=(x,g)$ an obstruction
is an $h$ fixing $x$, commuting with $g$, and satisfying
$\alpha(x,g,h)\ne\alpha(x,h,g)$.

## Proof

**⟨1⟩1.** Sliding gives a right action on loops.

* **⟨2⟩1.** Put $q=h^{-1}gh$. Then $hq=gh$ and $(xh)q=xgh=xh$.
  Thus the new arrow is a loop. The identity fixes it. Sliding through $h$
  then $k$ conjugates by $hk$.
* **⟨2⟩2.** A slide fixes the loop precisely when both $xh=x$ and
  $hq=gh=hg$ with $q=g$. These statements are `slide_mul` and `stabilises`.

**⟨1⟩2.** The coefficient equations are necessary and sufficient for
centrality.

* **⟨2⟩1.** Commuting with every basis arrow suffices by bilinearity.
  Compare $Z[x,h]$ and $[x,h]Z$ at output $[z,gh]$. This enumerates
  every output exactly once for fixed $h$. On the left the sole possible
  contributing entry of $Z$ is $[z,g]$, requiring $zg=x$. On the right
  it is $[xh,q]$, requiring $z=x$. This is `Central`.
* **⟨2⟩2.** If $zg\ne z$, take $x=zg$ and $h=1$. The left coefficient
  is $z_{(z,g)}$ by normalisation and the right is zero. This is `supported`.
* **⟨2⟩3.** For $zg=z=x$, the equality of coefficients becomes
  $z_{(x,g)}\chi(\alpha(x,g,h))=z_{(xh,q)}\chi(\alpha(x,h,q))$.
  Divide by the second phase. This gives H2 with the indicated sign.
* **⟨2⟩4.** Conversely, the last equation suffices at loops. If $z=x$
  but $zg\ne z$, then $(xh)q\ne xh$ by invertibility, so both relevant
  coefficients vanish. If $z\ne x$, any possible contribution on the
  left would be a nonloop and the right is zero. This proves `centre_iff`.

**⟨1⟩3.** The shifts form a one-cocycle. Put $r=k^{-1}qk$. Apply H1
to $(g,h,k)$, $(h,q,k)$ and $(h,k,r)$ at $x$. Subtract the second
equality from the first and add the third. Substitute $xg=x$, $hq=gh$
and $kr=qk$. The uncancelled terms give
$c(p,hk)=c(p,h)+c(p^h,k)$. The shift at the identity vanishes by
normalisation. This proves `shift_mul` and `cocycle`.

**⟨1⟩4.** One coordinate per unobstructed orbit is both necessary and
sufficient.

* **⟨2⟩1.** List each loop once. For every $h$ emit the edge from its
  source loop to its image with shift $c(p,h)$. This array satisfies
  `Cocycle.Presents` by `presents`. The [forest theorem](line-check.md)
  now gives zero exactly when a loop stabiliser has nonzero shift.
* **⟨2⟩2.** By ⟨1⟩1, the stabilising labels are exactly the commuting
  pairs in the claim. The condition $q=g$ reduces $c(p,h)$ to the claimed
  commutator. Thus a contradiction involving many edges always has a
  single-edge witness at the root. This is `verified_obstruction`.
* **⟨2⟩3.** Assign independent values to the free loop roots and extend
  along the forest. Set all nonloop coefficients to zero. This linear
  extension is inverse to restriction by ⟨1⟩2. The resulting coordinates
  give `centre_dim` for the full algebra. ∎

## Changes of basis and ambient twists

**⟨1⟩5.** Under $\alpha\mapsto\alpha+\delta u$ the shift changes by
$u(x,g)-u(xh,q)$. Expand the two coboundaries. The internal product
labels coincide because $gh=hq$, and the terms $u(x,h)$ cancel because
$xg=x$. The change vanishes on a stabiliser. With the root coefficient
fixed at one, all other coefficients pick up the phase at the root
divided by the phase at that loop. This is `regauge`.

**⟨1⟩6.** If two coherent tables share the same ambient associator
$\omega$, then $\delta\alpha=\delta\beta=-\omega$. Subtraction gives
$\delta(\beta-\alpha)=0$ and preserves normalisation. Apply ⟨1⟩1–4 to
this difference. This proves `relative` and `relative_unit`. For a
single module with nontrivial associator the ordinary algebra construction
is inapplicable. Computing a monoidal or Drinfeld centre would require
different data.

## Exact examples and costs

`Klein.dimensions` builds both four-loop systems from the multiplication
tables in Lean. In the trivial case all four coordinates are free.
In the projective case with multiplier $(-1)^{ad}$ on $(a,b),(c,d)$,
the three nonidentity loops have negative commutators. The resulting
centres have dimensions four and one over the rationals. The certificates
reduce in the kernel.

If $\ell$ loops occur, the solver uses $\ell|G|$ equations. Building
the index costs $O(|X||G|)$, and inverting the group table by row search
costs $O(|G|^2)$. All remaining work, including the search for individual
commutator witnesses, takes $O(\ell|G|)$ operations. Each loop appears
in at most one basis column. The matrix tests independently form all
commutators in the full algebra over a finite field containing the required
roots, test the returned vectors and compare nullities. The typed proof
starts from the specified tables and bijection. The native producer,
wire parser and compiled execution retain the usual implementation
boundary.
