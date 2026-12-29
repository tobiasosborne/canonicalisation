# Solve at one object per orbit

[Lean proof](../../lean/Canon/GaugeDescent.lean) ·
[Rust implementation](../../src/pointed/descent.rs) ·
[Comparison tests](../../tests/descent.rs)

A free transitive action can have thousands of multiplication phases and
only one loop at its representative. A change of basis there is trivial.
How do we recover a change of basis on every arrow? This is where keeping
the transporters in a canonicalisation result pays off.

**Assume** a right action of a group $H$ on $X$, an additive abelian
group $P$, and two normalised composition tables $A,B$ with the *same*
ambient associator $\omega$. Normalisation means a zero phase whenever
one argument is the identity. Our sign convention is

$$
 A(x,g,h)+A(x,gh,k)=A(x^g,h,k)+A(x,g,hk)+\omega(g,h,k).
$$

For each orbit choose an object $r$ and paths $t_x:x\to r$.
For $g:x\to y$ put $k=t_x^{-1}g t_y$. Write $a=B-A$. A normalised
gauge $b$ solves the comparison if

$$
 a(x,g,h)=(\delta b)(x,g,h)=b(x,g)+b(x^g,h)-b(x,gh).
$$

**Claim** A gauge exists exactly when the restriction of $a$ to each
representative stabiliser $H_r$ is a coboundary. Given solutions $f_r$
there, one global solution is

$$
 b(x,g)=f_r(k)+L(x,g),\qquad
 L(x,g)=a(x,g,t_y)-a(x,t_x,k).
$$

## Proof

**⟨1⟩1. Reduce arrows to loops.** By the
[transporter calculation](skeleton.md), $k$ fixes $r$ and
$t_x k=g t_y$. For $h:y\to z$ put $l=t_y^{-1}h t_z$. Then
$kl=t_x^{-1}gh t_z$. The identity goes to the identity.
A family of witnessed minima always supplies such a choice of paths
(`Section.ofMinima`, `loop_fixes`, `square`, `loop_mul`, `loop_one`).

**⟨1⟩2. The difference is closed.** Subtract the equations for
$B$ and $A$. The two copies of $\omega$ cancel. Thus the equation
above holds for $a$ with zero rightmost term (`closed_difference`).

**⟨1⟩3. Establish the correction identity** (`descent_identity`).

> **⟨2⟩1.** Apply ⟨1⟩2 to $(g,h,t_z)$ at $x$ to get
> $a(x,g,h)=a(y,h,t_z)+a(x,g,h t_z)-a(x,gh,t_z)$.
>
> **⟨2⟩2.** Since $h t_z=t_y l$, closure at $(g,t_y,l)$ rewrites the
> middle term as $a(x,g,t_y)+a(x,g t_y,l)-a(y,t_y,l)$.
>
> **⟨2⟩3.** Since $g t_y=t_x k$, closure at $(t_x,k,l)$ rewrites
> $a(x,g t_y,l)$ as $a(r,k,l)+a(x,t_x,kl)-a(x,t_x,k)$.
>
> **⟨2⟩4.** Collect the terms in ⟨2⟩1–3. The result is
> $a(x,g,h)=a(r,k,l)+L(x,g)+L(y,h)-L(x,gh)$.

**⟨1⟩4. Prove both implications.**

> **⟨2⟩1.** Given a global gauge, set $x=r$ and $g,h\in H_r$.
> Then $x^g=r$, so its restriction is a solution on $H_r$
> (`restrict_exact`).
>
> **⟨2⟩2.** Given the local gauges, substitute
> $a(r,k,l)=f_r(k)+f_r(l)-f_r(kl)$ in ⟨1⟩3. Use ⟨1⟩1 to obtain
> $a=\delta b$ for the displayed formula. At $g=1$ the two terms
> of $L$ vanish by normalisation and $f_r(1)=0$ (`lift_exact`).

**⟨1⟩5. QED** by ⟨1⟩2 and ⟨1⟩4 (`stabilisers_iff`, `compare_iff`).
No choice of representative, path or local solution affects the decision.

## Witnesses and cost

For a negative answer the local solver returns an integral combination
of rows with zero gauge coefficients and nonzero evaluation on $a$.

**⟨1⟩1.** Extend the combination by zero outside the triples $(r,k,l)$.
Each such row mentions only the columns $(r,k)$, $(r,l)$ and $(r,kl)$.
These are exactly the local columns, with the same unit convention.

**⟨1⟩2.** Thus every column sum is zero and evaluation on $a$ is unchanged.
Every coboundary evaluates to zero, contradicting the nonzero evaluation.
This proves the global obstruction. QED.

`Module::compare_by_stabilisers` solves one system with $|H_r|^2$ rows
and $|H_r|$ arrow coordinates per orbit, before dropping unit entries.
The direct comparison has $|X||H|^2$ rows and $|X||H|$ coordinates.
The successful lift writes $|X||H|$ phases. Inverse lookup by scanning
the group table costs $O(|H|^2)$ once. A negative certificate is still
expanded to the full input shape. The input tables and their validation
remain part of the end-to-end cost.

The Lean argument proves the identity and the criterion over the abstract
action. The tests compare the two Rust algorithms and replay both kinds of
certificate with `Module::verify` on the original action. They include
a non-normal subgroup of $S_3$, a nonzero common twist and a disconnected
action with an obstruction in the second orbit. The comparison fixes the
action and associator. It does not decide equivalence under a relabelling
of the symmetry group or a change of the ambient tensor category.

## Agreement with the global decision procedure

The [bar bridge](../../lean/Canon/BarDescent.lean) connects the criterion
directly to the [integer elimination theorem](torus.md). Assume finite
enumerations and a phase group with roots of every positive order, such
as $\mathbb Q/\mathbb Z$.

**⟨1⟩1.** Expanding the alternating-face definition of $d_2$ shows
$d_2 A=-\omega$ exactly when the equation at the start of this chapter
holds (`twisted_iff`). The same holds for $B$.

**⟨1⟩2.** By `Bar.classify`, the full integer systems give equal normal
forms exactly when $B=A+d_1 u$ with the unit coordinates of $u$ pinned
to zero. Every such $u$ gives a normalised $b$ by evaluation. Conversely
a normalised $b$, indexed as a vector, is unchanged by pinning. Expanding
$d_1$ proves equality with the coboundary used here (`global_iff`).

**⟨1⟩3.** Apply `compare_iff` to ⟨1⟩1 and ⟨1⟩2. The normal forms agree
exactly when the stabiliser equations have solutions. This is
`Bar.classify_on_loops`. In a free action every loop is the identity,
so normalisation supplies the zero local solutions. Then $L$ itself is
a global gauge (`Bar.free_witness`). QED.
