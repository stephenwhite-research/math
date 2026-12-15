# Contents

## Erdős Problem 1033

**The Butterfly Constant for Triangle Degree Sums.** Let $h(n)$ be the minimum
over all $n$-vertex simple graphs with $e(G)>n^2/4$ of the largest triangle
degree sum $M(G)$. This work determines the exact asymptotic constant $y_0$
(the smallest real root of an explicit irreducible polynomial of degree seven).
The Lean 4.36.0 formalization verifies the finite step graphon exclusion (for
both uniform and arbitrary simplex cell weights), the density-scaled lower
bound, and a uniform additive-$5$ construction for $n\ge100$; the manuscript
also proves on paper fixed-density and integer corollaries, the exact $m$-step
phase transition for all $m\ge1$, the extension to all measurable graphons, the
equality family $\mathcal B_{\mathrm{reg}}$, and tight finite and exact
asymptotic additive bounds ($h(n)<y_0n+5/4$ for $n\ge100$, $h(n)<y_0n+2$ for
$n\ge3$ with $n\ne4$, $\max_{n\ge3}(h(n)-y_0n)=8-4y_0$, $\liminf=0$,
$\limsup=1$, and $h(n)=\lceil y_0n\rceil$ on density $1$).

- [Paper PDF](preprints/the-butterfly-constant-for-triangle-degree-sums/paper.pdf)
- [Paper source](preprints/the-butterfly-constant-for-triangle-degree-sums/paper.tex)
- [Formal proof and verification instructions](lean/erdos-1033/)
- [Formal statement index](lean/erdos-1033/FORMAL-STATEMENT-INDEX.md)
- [Release artifacts and identities](ARTIFACTS.md)
