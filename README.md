# Mathematics

This repository contains the paper and formal proof of:

> **The Butterfly Constant for Triangle Degree Sums**
> *A Formally Verified Solution to Erdős Problem 1033*
> Stephen White

For every finite simple graph $G$ on $n>0$ vertices with
$4e(G)>n^2$, let $M(G)$ be the largest degree sum $d(u)+d(v)+d(w)$ of a
triangle in $G$, and let $h(n)$ be the minimum of $M(G)$ over all $n$-vertex
graphs with $e(G)>n^2/4$. The proof establishes a triangle $(u,v,w)$ with

$$
d(u)+d(v)+d(w)\ge \frac{4e(G)}{n}y_0>y_0n,
$$

where

$$
y_0=1.463877226961325713\ldots
$$

is the smallest real root of an explicit irreducible polynomial of degree
seven, matching Cames van Batenburg's optimized five-part butterfly upper
construction.

**Formally verified in Lean 4.36.0:**

- the finite step graphon exclusion $M_m(\beta)\le 1/2$ for all $\beta < y_0$,
  for both uniform weights (`NoDenseMaximizer`) and arbitrary simplex cell
  weights (`maxDensity hn β ≤ 1/2`);
- the density-scaled finite graph lower bound $M(G)\ge (4e(G)/n)y_0 > y_0 n$
  (`erdos_1033_scaled_lower_bound`);
- a uniform additive-$5$ construction ($h(n) < y_0 n + 5$) for every $n\ge100$;
- the defining polynomial, isolating interval, and $y_0 < 2(\sqrt3-1)$.

**Additional results proved on paper (see Table 4 of the manuscript):**

- fixed-density and integer corollaries, plus the exact value $h(100)=147$;
- exact $m$-step phase transitions for all $m\ge1$ ($3/2$ for $m=1$,
  $2(\sqrt3-1)$ for $m\in\{2,3\}$, $y_0$ for $m\ge4$);
- extension to all measurable graphons and an equality family
  $\mathcal B_{\mathrm{reg}}$ containing uncountably many kernels at positive
  cut distance;
- tight finite and exact asymptotic additive bounds:
  $h(n)<y_0n+5/4$ for all $n\ge100$, $h(n)<y_0n+2$ for all $n\ge3$ with $n\ne4$
  ($\max_{n\ge3}(h(n)-y_0n)=8-4y_0$ at $n=4$), $\liminf=0$, $\limsup=1$, and
  $h(n)=\lceil y_0n\rceil$ on natural density $1$ (with infinitely many
  exceptions).

## Start here

- [Paper](preprints/the-butterfly-constant-for-triangle-degree-sums/paper.pdf)
- [Paper source and citation](preprints/the-butterfly-constant-for-triangle-degree-sums/)
- [Formal proof](lean/erdos-1033/)
- [Release artifacts and identities](ARTIFACTS.md)
- [Repository contents](CONTENTS.md)

## Verification

This repository is source-only and is the single authoritative release
artifact; no precompiled `.olean` caches are bundled. The quick checks require
Bash and either `shasum` or `sha256sum`.

```bash
bash lean/erdos-1033/verify.sh
shasum -a 256 -c --strict --quiet REPOSITORY-MANIFEST.sha256   # or: sha256sum -c --strict --quiet REPOSITORY-MANIFEST.sha256
```

The first command verifies the formal-source manifest; the second verifies the
whole public tree except the repository manifest itself.

Maintainers can regenerate both manifests after intentional source changes:

```bash
bash update-manifests.sh
```

The full source rebuild additionally requires Perl, `nice`, Lean and
`leanchecker` from `leanprover/lean4:v4.36.0`, `mktemp`, Python 3.9+ (when
`JOBS>1`), and at least 4 GiB of temporary disk:

```bash
bash lean/erdos-1033/verify.sh --from-scratch
```

This compiles 541 transitive dependency modules and the entry file
`Erdos1033Proof.lean` (542 Lean files total), checks the axiom footprint of the
headline theorems, and independently replays declarations with `leanchecker`.
The default (`JOBS=1`) runs one low-priority worker duty-cycled to ~30% of one
core (16 GiB Lean memory cap) and monolithic `leanchecker --fresh` (replaying
all transitive declarations including Lean's standard libraries from an empty
environment). On a dedicated multi-core workstation, run
`NO_THROTTLE=1 JOBS=8 bash lean/erdos-1033/verify.sh --from-scratch` (sizing
`JOBS` to available RAM) to compile all 541 dependency modules (plus
`Erdos1033Proof.lean`) and replay all 542 project modules in parallel against
the pinned Lean 4.36.0 toolchain (add `MONOLITHIC_CHECKER=1` for empty-environment
`--fresh` replay). See the [formal-proof README](lean/erdos-1033/README.md) for
runtime and tuning details.

## Public-release scope

This tree contains only the latest public-facing materials:

- the current paper and TeX source;
- the complete Lean source proof;
- verification scripts, toolchain pin, build order, and source manifest;
- a self-excluding repository-wide SHA-256 manifest;
- citation and license metadata.

It does not contain prior manuscript versions, compiled caches, private
reviews, research handoffs, scratch files, or historical QA artifacts.
See [ARTIFACTS.md](ARTIFACTS.md) for deposition status and artifact identities.

## Licensing

- Formal source and verification code: Apache-2.0.
- Supporting documentation: CC BY 4.0.
- Manuscript: copyright retained by the author pending its arXiv and journal
  publication license.

See [LICENSE-SCOPE.md](LICENSE-SCOPE.md).

## Artificial intelligence and tool disclosure

A substantial portion of the mathematical work in this repository, including
proof exploration, intermediate lemmas, rational box decompositions, Lean 4
proof scripts, and manuscript drafting, was generated with the help of frontier
large language models under the author's direction.

Because AI was used to develop many of the proof arguments, nothing was taken
on faith. The main theorem (Theorem 1.1, including the universal lower bound,
the uniform $+5$ upper bound, and the isolating interval for $y_0$) is formally
verified in Lean 4.36.0 using only standard axioms and independently replayed
in a fresh kernel. Therefore, the arguments can be shown to be correct by
checking the definitions in `Erdos1033Proof.lean` and running the verifier. The
remaining results proved only on paper (Table 4, notably Section 4 and
irreducibility over $\mathbb{Q}$ in Proposition 1.4) were checked by the author
to the best of his ability, alongside independent numerical checks. This
preprint and its full Lean source are shared to invite community scrutiny,
corrections, and simpler proofs. See also the *Artificial intelligence and tool
disclosure* section of the paper.
