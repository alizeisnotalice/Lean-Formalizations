# R368 — Supremum Bounds for Weighted Complete Sequences

Yibo Peng, Haotian Tang and Zhihao Zheng. The reference is the submitted
manuscript `PTZ18-lean-linked/hexagon-six/R368/main.tex`. Its three numbered
results are Theorem 1.1, Lemma 2.1 and Proposition 5.1. All are challenge
statements with proof holes.

## Common conventions

Let $H$ be a real or complex Hilbert space, and let $(f_n)_{n\ge1}$ have
closed linear span $H$. This implies separability. The Lean assumptions are
`RCLike 𝕜`, `NormedAddCommGroup H`, `InnerProductSpace 𝕜 H`, `CompleteSpace H`
and `R368.IsCompleteSequence 𝕜 f`. The paper's positive indices and labels
are shifted down by one. Paper index $n+1$ has Lean index $n$.
The paper uses the first slot for the linear variable, hence
$\langle x,f_{n+1}\rangle$ is `inner 𝕜 (f n) x`.

For positive weights write

$$
M_w(x)=\sup_{n\ge1} w_n|\langle x,f_n\rangle|,\qquad
D_\infty=\{x\in H:M_w(x)<\infty\}.
$$

`R368.coeffSup` takes values in the extended nonnegative reals, and
`R368.coeffDomain` is exactly the finite locus. Finiteness of individual
weights and lower limits follows from their real type.

## Theorem 1.1 — `R368.weighted_complete_sequence`

Source lines 86–94, with equation (4.2) in lines 190–194.

For every $A>0$ and every sequence $0<\eta_n<\infty$, there exist finite
weights $w_n\ge\eta_n$ and vectors $u_n\in H$ such that

$$
M_w(x)\ge\sqrt A\,\|x\|\quad(x\in H), \tag{1.2}
$$

$$
\sum_{n\ge1}\|u_n\|\le A^{-1/2},\qquad
x=\sum_{n\ge1}w_n\langle x,f_n\rangle u_n
\quad(x\in D_\infty). \tag{1.3}
$$

The series for $x$ converges absolutely in norm. In `R368.Reconstructs`,
the sum of the synthesis norms must be summable, and `HasSum` and
summability of the term norms specify the value and absolute convergence
of the reconstruction. The lower bound applies even when $M_w(x)=\infty$.

The same witnesses must satisfy the stronger estimate from the proof
for every $x\in D_\infty$ and every integer $N\ge0$,

$$
\left\|x-\sum_{n=1}^{N}w_n\langle x,f_n\rangle u_n\right\|
\le 2^{-N}A^{-1/2} M_w(x). \tag{4.2}
$$

`Finset.range N` gives exactly these first $N$ terms, including the empty
sum for $N=0$. The use of `toReal` here is restricted to $D_\infty$.

## Lemma 2.1 — `R368.tail_orthonormal_basis`

Source lines 103–105, using the standing completeness assumption.

Put $H_m=\overline{\operatorname{span}}\{f_j:j\ge m\}$. There exist an
orthonormal basis $(b_k)_{k\in I}$ of $H$ and positive integer labels
$s(k)$ with $b_k\in H_{s(k)}$ for all $k$, such that for every $m\ge1$,

$$
\#\{k\in I:s(k)=m\}\le2.
$$

The orthonormal family has full closed span. `R368.tailSpace` implements
the closed tail, and `Set.encard` enforces the bound even for potentially
infinite fibers. The label bound makes $I$ at most countable, so a small
index type suffices. Empty and finite bases are allowed.

## Proposition 5.1 — `R368.compact_coefficient_domain`

Source lines 199–202.

For the weights of Theorem 1.1, $D_\infty$ equipped with the norm
$\|x\|_w=M_w(x)$ is a Banach space and its inclusion into $H$ is compact.

The statement applies to every positive finite $w$ and every $u$ satisfying
(1.2) and (1.3), including absolute convergence, for $A>0$. One can take
$\eta=w$ in the prescribed lower limits. No remainder hypothesis is used.
A Banach space $B$ and an injective continuous linear map $i:B\to H$
with range exactly $D_\infty$ and $\|y\|_B=M_w(i y)$ for all $y\in B$
realize the asserted norm and completeness by transport along the bijection
onto that range. `IsCompactOperator i` asserts compactness of this very
inclusion. This formulation keeps the coefficient norm separate from the
ambient Hilbert norm and allows $D_\infty=\{0\}$.
