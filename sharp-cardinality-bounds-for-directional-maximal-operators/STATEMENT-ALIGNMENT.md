# Statement alignment for R411

The source is Yibo Peng, Haotian Tang and Zhihao Zheng, *Sharp Cardinality Bounds for Directional Maximal Operators*, **hexagon:2612.07740v1**. Page numbers refer to the printed pages of this 12-page version. The namespace is `PalomarR411`.

| Lean declaration | Source | Content |
| --- | --- | --- |
| `theorem_1_1` | p. 1, §1, Theorem 1.1 and preceding definitions, with §6 on pp. 7–8 | For each of the three line operators, the supremum over sets of at most $N$ nonzero vectors in $\mathbb R^n$, $n\ge3$, has strong $L^p$ order $N^{e_{n,p}}$ for $1<p\le2$ and weak $(1,1)$ order $N$. |
| `theorem_1_2` | pp. 1–2, §1, Theorem 1.2, last paragraph of §7 on p. 9 | The $L^2$ norm of the maximum of the absolute multiplier outputs is at most $C_n A N^{a_n}\lVert f\rVert_2$. The second conjunct expresses sharpness on the normalized class $A\le1$. |
| `theorem_1_3` | p. 2, §1, Theorem 1.3 and preceding display, §9 on pp. 10–11 | For positive plane dimension $k$ and $c=m-k\ge2$, the worst strong norm over at most $N$ unoriented planes has order $N^{((c+1)/p-1)/c}$ for $1<p\le2$. The worst weak $(1,1)$ norm has order $N$. Both hold uniformly over nonempty $S\subset(0,\infty)$. |
| `lemma_3_1` | pp. 2–4, §2 (2.1)–(2.2), §3 (3.1)–(3.3) | The projection telescope bounds the maximal $L^2$ output by the level sum (3.3) times $C_d\lVert f\rVert_2$. |
| `fixed_offsets` | p. 9, §8, definition of $J_{v,s}$ and (8.1) | In one normalized chart the symbols $1_{\{\xi\cdot v>s\}}$ have maximal $L^2$ bound $C_n N^{a_n}\lVert f\rVert_2$ uniformly for each fixed common $s\in\mathbb R$. |
| `common_bv` | p. 10, §8, second unnumbered display | For a common right-continuous complex BV symbol in that chart the bound is $(\lvert m(-\infty)\rvert+C_n\operatorname{Var}(m)N^{a_n})\lVert f\rVert_2$. |

## Norms, exponents and quantifiers

* `E n` is Euclidean $\mathbb R^n$ with volume measure. `Hilb n` is complex $L^2$ on this space. `a n` and `e n p` are $(n-2)/(2(n-1))$ and $(n/p-1)/(n-1)$ from p. 1. The particular $L^2$ orders in Theorems 1.1 and 1.3 are the $p=2$ instances. The plane theorem uses `e (m - k + 1) p`.
* `comparable` gives both inequalities with positive constants. Each pair of constants precedes $N\ge1$ and any choice of scales. The weak endpoint has its own constants independent of $p$. A common pair suffices for the three operators in Theorem 1.1 since this list is finite.
* `opSize` takes the supremum on the closed unit ball of complex $L^p$. `outputSize` uses the $L^p$ norm for $p>1$ and $\sup_{s>0}s\,|\{g>s\}|$ at $p=1$. Norms and suprema use extended nonnegative reals. A non-a.e.-measurable output receives infinite size.
* `line`, `tail` and `lineSize` implement the definitions on p. 1. The positive kernel integrates $|f(x-tv)|$ on $[-r,r]$ and divides by $2r$. The complex tail integrates $f(x-tv)/(\pi t)$ over $|t|>r$. The Hilbert output takes the absolute value after the limit as $r\downarrow0$, assigning infinity if the limit fails. The truncated output takes the supremum of absolute tails. Both radius suprema use all positive real radii. For each nonzero direction the $L^p$ fibers give absolutely integrable tails a.e. for all positive radii.
* `Plane k m` is a real linear subspace of dimension $k$. Its induced Euclidean volume in `planeAverage` gives the normalized Hausdorff volume on the plane. The denominator is the volume of the Euclidean unit $k$-ball times $s^k$. The integrand is $|f(x+y)|$. `planeSize` uses every $s\in S$ with no regularity condition on $S$. Section 9 uses intersection lines and a factor $\mathbb R^{k-1}$, specifying the positive-dimensional convention.

## Symbols and common offsets

* In `symbolMax` a map from `Fin q` to vectors represents $q\le N$ labels. Coincident and collinear labels may carry distinct symbols. `multiplierAbs` uses the $L^2$ Fourier transform, multiplication by $m_i(\xi\cdot v_i)$ and the inverse $L^2$ transform. A product failing $L^2$ membership is assigned infinite output. The maximum runs only over labels.
* `smoothSymbols` requires $C^n$ separately on the two open half-lines. `symbolCost` takes the supremum of $|s|^j|m_i^{(j)}(s)|$ over labels, $0\le j\le n$ and $s\ne0$. Sharpness is expressed by unit-ball examples for every $N$ with a positive dimensional lower constant, as in the sign-symbol argument on p. 9.
* `chart` uses the normalization on p. 3, allowing a common coordinate permutation to put the coordinate equal to one first. The remaining coordinates belong to $[-1,1]$. Section 8 keeps these vectors fixed. The threshold is common to all labels. The BV bound uses `limUnder atBot` for the limit at negative infinity and `eVariationOn` on the whole real line. Only the variation term carries the power of $N$.

## Projection telescope

* `Tree` stores the root, parent levels, child sets and label partition from §2. The level index is $t=b^j$, $0\le j\le J$, $b^J\le q<b^{J+1}$. Cells at that level carry at most $2q/t$ labels. The pruning cutoff is $\max(d,2b)$. The branching bound $B$, level base $b$ and overlap constant $D$ are the fixed dimensional data from §2. The constant in the conclusion precedes the tree size, input, operators, extra parameter type and local cost function.
* `isMultiplier` and `isProjection` use one Fourier frame in dimension $d+1$. The latter uses the characteristic function of a measurable mask. Leaves have empty masks and use $L=T$. The equality on $f-P_A f$ is (3.1). The nonroot overlap count is (3.2) with (2.2) substituted, a.e. away from zero. The root is handled separately as on p. 3.
* `familySize` takes the supremum of the $L^2$ norms of finite parameter maxima. This is the norm of the essential supremum of the abstract $L^2$ family on Euclidean space, independent of representatives. The local condition holds for every $m$ at least the node's label count. The same parameter indexes $T$ and $L$ in (3.1).
* With $\alpha=1-1/d$ and $\beta=(\alpha+1-1/(d-1))/2$, `levelCost` is $(t^{\alpha/2}+t^{\beta/2}\sqrt{\log(2+q)})K(\lceil2q/t\rceil)$ as printed in (3.3). The sum includes level zero. Equations (3.4)–(3.6), (4.1)–(4.3), (5.1)–(5.5), (7.1)–(7.2) and (9.1) serve as proof steps, definitions or cited inputs in this version.

## Exact source lock

- Original v1 TeX SHA-256 `8768ac14cf82fd69af33792f11a7c7ea86fd215e173a27e4a07ef869e3c75845` (numbered Theorems 1.1, 1.2, 1.3 and Lemma 3.1; both unnumbered Section 8 bounds).
- The independently accepted full earlier Lean source is commit `451734d37e3afd7b5876ddc6ccdf1a86535c758f` (sub-tree `fd76d627f5acc1efc84c0e8f35a254a64077afb6`). The later public source omits 14 files including the Section 8 implementation and audit; this is not the full accepted baseline.
- Six independent targets retain the exact fixed-common-offset and BV clauses as actual assertions, not hypothesis-based receiver results.
