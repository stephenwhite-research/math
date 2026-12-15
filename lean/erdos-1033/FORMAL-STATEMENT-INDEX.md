# Formal Statement Index

This index maps the mathematical statements in the journal manuscript to the
formal proof package. This source tree is the single authoritative formal
artifact; all current source inputs are listed in
[`MANIFEST.sha256`](MANIFEST.sha256) (see also [`../../ARTIFACTS.md`](../../ARTIFACTS.md)).

## Headline results

| Manuscript statement | Formal statement |
| --- | --- |
| Theorem 1.1 & Proposition 1.5 (finite step graphon exclusion for both uniform weights `NoDenseMaximizer` and arbitrary simplex weights `maxDensity hn β ≤ 1/2`, finite graph lower bound, uniform `+5` construction for `n ≥ 100`, and `h(n)/n → y₀`) | `erdos_1033_full_conjecture`, `erdos_1033_scaled_lower_bound` |
| Theorem 1.1, density-scaled lower bound (`4e(G)y₀/n`) | `erdos_1033_scaled_lower_bound` |
| Proposition 1.4, root specification and isolating interval | `erdos_1033_constant_y0_spec` |
| Proposition 1.4, degree-seven polynomial formula | `erdos_1033_septic_formula` |
| Proposition 1.4, strict improvement over the Erdős–Laskar coefficient | `erdos_1033_strictly_below_erdos_laskar` |
| Core graph semantics | `erdos_1033_semantics_check` |

These six exports are in `Erdos1033Proof.lean`. The first five depend only
on `propext`, `Classical.choice`, and `Quot.sound`; the semantic check has no
axiom dependencies.

Corollaries 1.2 and 1.3, Remark 1.6 (`h(100) = 147`), Propositions 4.1–4.4
(exact `m`-step phase transition for all `m ≥ 1`, all measurable graphons,
`B_reg`, and the tight finite/asymptotic additive bounds, building on
`maxDensity` for arbitrary simplex weights and `erdos_1033_scaled_lower_bound`),
Corollary A.8 (virtual-system equality), and the `ℚ`-irreducibility /
three-root count of `P` in Proposition 1.4 are proved in the manuscript beyond
the Lean core (see Table 4 of the paper).

## Appendix A and Section 1.3 interfaces

| Manuscript interface | Principal formal statements |
| --- | --- |
| Lemma 1.8: attainment, base cap `M_m(1) ≤ 1/2`, monotonicity, scaling, continuity | `Erdos1033.SimplexMassMaximizerRowCost.exists_global_maximizer`, `Erdos1033.HalfDensityMaximizerBridge.mantel_at_small_cap`, `maxDensity_mono`, `maxDensity_scaling`, `maxDensity_right_continuous`, `maxDensity_left_continuous` |
| Lemma A.1: threshold witness | `Erdos1033.HalfDensityMaximizerBridge.half_density_primal` |
| Lemma A.1: positive-mass low cell | `Erdos1033.HalfDensityMaximizerBridge.raw_limit_laws`, `supported_low` |
| Lemma A.1: lexicographic selection | `Erdos1033.WeaklySafeCarrierAndMomentSelection.exists_lex_selected_half_support` |
| Lemma A.1: canonical jointly admissible mask, fresh multipliers and row identities | `Erdos1033.UnconditionalAdmissibleKKT.AdmissibleZero`, `Erdos1033.HalfDensityMaximizerBridge.refresh_on_support` |
| Lemma A.2: pre-quotient `m₀ < t` & canonical bottom cell | `Erdos1033.ExtremalPriceCeilingAndBottomLaws.minDeg_lt_midThreshold_at_14641`, `Erdos1033.WeaklySafeCarrierAndMomentSelection.minimum_twin_reduction` |
| Lemma A.2: price ceiling and bottom-row reverse sign (`β < y₀`) | `Erdos1033.LexSelectedToCutRemainderAndSelected.priceCeiling`, `bottom_allowed`, `allBottomPrices` |
| Lemma A.3: bottom-price interval | `Erdos1033.StepKKTToNonLeaf4Bills.q_ge_half_lt_one` |
| Lemma A.3: `t ≤ D₀` | `Erdos1033.StepKKTToNonLeaf4Bills.t_le_maxDeg` |
| Lemma A.3: `m₀ < t` | `Erdos1033.StepKKTToNonLeaf4Bills.minDeg_lt_t_of_le_14641` |
| Lemma A.3: lower cutoff | `Erdos1033.LowerCutoff263.lowerCutoffOfRawMoment` (`lean/Erdos1033/FarkasAndLowerCutoff.lean`), `Erdos1033.NonStrip.refuteLower` (`lean/NonStripLeafRefutations.lean`) |
| Proposition A.4: complete branch dispatch | `Erdos1033.MasterGlue.pathA_exhaustion` (`lean/Erdos1033/MasterGlueExhaustion.lean`), `Erdos1033.MasterProfileToContradiction.selected_profile_refuted` |
| Proposition A.4: Leaf 3 | `Erdos1033.MasterProfileToContradiction.leaf3_refuted` |
| Proposition A.4: Leaf 4 low and tiny-mass ranges | `Erdos1033.NonStripPart2.lowFromBandBills` (`lean/NonStripLeafRefutationsPart2.lean`), `Erdos1033.MasterProfileToContradiction.leaf4_refuted` |
| Proposition A.4: central strip (108 indexed cases) | `Erdos1033.EndToEndMasterAssemblyV2.band0_of_fork6`, `bands1To8_of_fork42`; remaining Band-0 and 16 upper-band closures supplied in `Erdos1033.EndToEndMasterAssemblyV3` and `lean/Erdos1033/Erdos1033Unconditional.lean` (lines 29–33) |
| Proposition A.4: zero-rate relaxation on Bands 1–8 | `Erdos1033.HalfSupportToBands1To8Complete.forkExtras` and the corresponding emitted-box closure (16 center-role cases, rows R174–R177) |
| Definition A.5 and Lemma A.6: enlarged apex terminal and extraction | `Erdos1033.NonStripPart3.ApexRows`, `avgBounds`, `shortenBottom`, `tinyFromApex` (`lean/NonStripLeafRefutationsPart3.lean`; Lemma A.6 gives a uniform paper derivation) |
| Proposition A.7: sharp quartic | `Erdos1033.NonStripPart3.sharpQuartic` (`lean/NonStripLeafRefutationsPart3.lean`) |
| Proposition A.7: virtual comparison | `Erdos1033.NonStripPart3.virtualScore` (`lean/NonStripLeafRefutationsPart3.lean`) |
| Proposition A.9: Leaf 1 endpoint cut core | `Erdos1033.LeafCore.cutGapPositive`, `cutNotBoth`, `cutSaturation` (`lean/Erdos1033/Leaf1AndLeaf2Core.lean`) |

Private helper names are included only where they are the exact proof term
consumed by a public assembly theorem. The main lower-bound chain is:

`Erdos1033.Erdos1033Unconditional.erdos_1033_unconditional`
→ `Erdos1033.EndToEndMasterAssemblyV3.erdos_1033_end_to_end_master_v3`
→ `Erdos1033.EndToEndMasterAssemblyV2.erdos_1033_end_to_end_master_v2`
→ `Erdos1033.EndToEndMasterAssembly.erdos_1033_end_to_end_master`
→ `Erdos1033.EndToEndMasterAssembly.lex_unique_halfSupportFace_refuted`.

## Verification commands

```bash
bash verify.sh
bash verify.sh --from-scratch
```

The first command checks the source manifest. The second rebuilds all 541
dependency modules and `Erdos1033Proof.lean` (542 Lean files total) with
warnings treated as errors, then performs the axiom checks and fresh transitive
kernel replay. Historical logs are not part of this source-only repository.
