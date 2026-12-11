# Formalization of `arXiv:2101.07108` — *Conditional Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*

> This formalization is of `v3` of the paper on arXiv (`arXiv:2101.07108v3`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication (`DOI: 10.1111/rssb.12544`). Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Conditional Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
- **Author(s)**: Anton Rask Lundborg, Rajen D. Shah, Jonas Peters
- **Copyright**: Copyright © 2021 Anton Rask Lundborg, Rajen D. Shah, Jonas Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07108 (`arXiv:2101.07108v3`); DOI: https://doi.org/10.1111/rssb.12544
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This standalone Lean 4 package (`leanprover/lean4:v4.36.0`, namespace `Papers.arxiv_2101_07108`, built on Mathlib, TauCeti, and PaperLib) provides a complete, 100% `sorry`-free formalization of **Lundborg, Shah, and Peters (2021/2022)**, *Conditional Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All **56 numbered/labeled items** in `article.tex` (**Theorems 1–9**, **Propositions 1–19**, **Lemmas 1–19**, **Corollaries 1–2**, **Definitions 1–5**, **Algorithm 1**, and **Remark 1**) together with the paper's key numbered equations, unconditional infinite-dimensional non-vacuity witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ (`SeqL2`), and machine-checked counterexamples and sharp repairs for minor source-text discrepancies are formalized across 43 modules.

The development covers four interconnected pillars of the paper:

1. **Fundamental Hardness of Conditional Independence Testing in Infinite-Dimensional Hilbert Spaces (§2, §3, Appendix B)**: total-variation and $\chi^2$ minimax testing bounds (Lemmas 1–2), non-singular Gaussian conditional distributions on separable Hilbert spaces (Lemmas 4–7, Propositions 2–7, Remark 1), rotated hypercube null-planting mixtures in finite dimensions (Theorem 6, Lemma 3, Theorem 7), lifting to infinite-dimensional separable Hilbert spaces whenever $\dim(\mathcal{H}_X) + \dim(\mathcal{H}_Y) = \infty$ or $\dim(\mathcal{H}_Z) = \infty$ in the functional linear model (Theorem 1, Proposition 1, Theorem 8), and contrast with pointwise level and power of the finite-projected OLS $t$-test (Equation 11).
2. **Uniform Stochastic Convergence & Uniform Hilbert-Space Limit Theory (§3.2, Appendix C.1, Appendix C.3)**: uniform convergence in distribution ($d_{\mathrm{BL}}$) and in probability over families of probability measures $\{P_\theta\}_{\theta \in \Theta}$ (Definitions 1–5, Propositions 8–15, Corollary 1, Theorem 9), uniform strong/in-probability laws of large numbers in Hilbert and Schauder-basis Banach spaces (Lemma 8, Propositions 16–17), and the uniform Hilbert-space central limit theorem (Propositions 18–19).
3. **Generalised Hilbertian Covariance Measure (GHCM): Asymptotic Normality, Uniform Level, and Local Power (§2, §4.1–4.2, Appendix C.2)**: Hilbert–Schmidt (`HSOp`) and trace-class (`TraceClassOp`) operator spaces, inner-product Gram matrix representation of the GHCM statistic $T_n$ and centered empirical covariance eigenvalues (Equation 7, Lemma 9, Algorithm 1), uniform trace-norm continuity of Gaussian norm-squared quantiles (Lemmas 10–15), uniform asymptotic normality and empirical covariance consistency under Condition (i)–(iv) (Theorem 2), uniform asymptotic Type I error control (Theorem 3), and sample-split uniform level and $n^{-1/2}$-local-alternative power (Theorem 4).
4. **Hilbertian Ridge Regression & Closed-Ray Generalized Cross-Validation (§4.3, Appendix C.4)**: representer theorem and closed-form hat matrix $H_\gamma = K (K + n \gamma I)^{-1}$ for operator-valued ridge regression (Equations 16–22, Lemma 16), closed-ray $[0, \infty)$ GCV regularization selector, conditional MSPE upper bound (Lemma 17), Koltchinskii's expected truncated eigenvalue inequality (Lemma 18), uniform GCV ridge MSPE upper bounds (Lemma 19), uniform asymptotic level of the ridge-GHCM test (Theorem 5), and sharp $O(\log n / n)$ MSPE rate under exponential eigenvalue decay (Corollary 2).

## Module Structure

| Module | Lines | Contents |
| :--- | ---: | :--- |
| `ConditionalAndHilbertGaussian.lean` | 1,498 | Conditional independence (`CondIndepRV`, `IsCondIndepLaw`), null/alternative classes, cross-covariance operators, regular conditional distributions (Lemmas 6–7, Propositions 2–7, Remark 1) |
| `CondIndepAndBasisSplit.lean` | 1,283 | Conditional independence calculus and Hilbert basis head/tail coordinate splittings |
| `GaussianBasisDependence.lean` | 736 | General-mean Gaussian conditional distributions, Lemmas 4–5, and canonical infinite-dimensional space `SeqL2` (`not_finiteDimensional_seqL2`) |
| `GaussianBasisCounterexamples.lean` | 1,460 | Machine-checked counterexamples `lemma4_unbounded_range_counterexample` and `lemma5_unbounded_range_counterexample` on `SeqL2` |
| `MinimaxTVBounds.lean` | 1,197 | Total variation distance `dTV`, convex hulls of laws, and Lemmas 1–2 (`lemma1_size_power_tv_distance`, `lemma2_tv_sq_le_chiSq`) |
| `GaussianChiSqIntegral.lean` | 831 | Hypercube Hamming-sum evaluation of the rotated Gaussian mixture $\chi^2 + 1$ integral |
| `SimpleGaussianPowerBound.lean` | 1,070 | Simple scalar-($X, Y$) / Euclidean-$Z$ Gaussian hardness bound (Theorem 6) |
| `MultivariateGaussianSetup.lean` | 1,321 | Multivariate non-singular Gaussian class, SVD block covariance factorization, and rotated block density |
| `MultivariateGaussianNullPlanting.lean` | 1,493 | Planted marginal-matched null mixture law for Theorem 7 |
| `MultivariateGaussianPowerBound.lean` | 391 | Theorem 7 (`thm7_gaussian_multivariate_power_bound`) and counterexample `thm7_literal_binom_n_radicand_neg_counterexample` |
| `GaussianHardnessFiniteDim.lean` | 1,294 | Triangular affine reduction to simple Gaussian form (Lemma 3) and counterexample `lemma3_all_pos_corr_counterexample` |
| `HilbertNonsingularGaussian.lean` | 977 | Infinite-dimensional non-singular Gaussian class $\mathcal{P}_{\mathcal{N}}$ and randomized test lifting |
| `GaussianZBasisCutoff.lean` | 1,402 | Finite $Z$-basis cutoff lifting for non-singular Hilbertian Gaussians |
| `GaussianHardnessZBasis.lean` | 1,095 | $Z$-tail conditional independence hardness and sparse-basis hardness (Proposition 1) |
| `GaussianHardnessYProjection.lean` | 1,327 | Finite-dimensional $X$ / infinite-dimensional $Y$ Gaussian hardness reduction |
| `GaussianHardnessInfiniteDim.lean` | 999 | Main Gaussian hardness theorem on infinite-dimensional Hilbert spaces (Theorem 1 and `thm1_nonvacuous`) |
| `GaussianFLMClass.lean` | 654 | Functional linear model Gaussian class $\mathcal{P}_{\mathcal{N}, \mathrm{FLM}}$ and infinite-dimensional-$Z$ hardness (Theorem 8) |
| `OLSStudentTDistribution.lean` | 1,150 | Centered OLS design, Helmert orthogonal reduction, and exact Student-$t$ residual pivot |
| `OLSLinearModelBounds.lean` | 1,151 | Exact finite-sample null size and non-asymptotic alternative power bounds for the projected OLS $t$-test |
| `OLSTestPointwise.lean` | 1,454 | Pointwise asymptotic level $\alpha$ and power $1$ of the OLS $t$-test over $\mathcal{P}_{\mathcal{N}, 1}$ (Equation 11) |
| `UniformConvergence.lean` | 1,203 | Bounded-Lipschitz metric `dBL`, Definitions 1–5, Propositions 8–12, Corollary 1, Theorem 9, and tightness counterexamples |
| `UniformCdfAndSlutsky.lean` | 980 | Uniform CDF convergence under uniform Lebesgue absolute continuity and uniform Slutsky theorem (Propositions 13–15) |
| `UniformHilbertLLN.lean` | 986 | Uniform $L^p$ / $(1+\eta)$-moment LLN in Hilbert and Schauder-basis Banach spaces (Lemma 8, Propositions 16–17) |
| `UniformHilbertCLT.lean` | 1,192 | Uniform weak convergence criterion and uniform Hilbert-space CLT (Propositions 18–19) |
| `HSOpSpace.lean` | 540 | Separable real Hilbert space `HSOp H₁ H₂` of Hilbert–Schmidt operators and outer products `hsOuter` |
| `TraceClassSpace.lean` | 1,164 | Banach space `TraceClassOp H` of nuclear/trace-class operators with Schauder basis `traceClassSchauderBasis` |
| `GHCMStatisticAndGram.lean` | 430 | GHCM test statistic $T_n$, empirical covariance $\hat{\mathscr{C}}$, Gram matrix representation (Equation 7, Lemma 9, Algorithm 1) |
| `GHCMPopulationCov.lean` | 1,043 | Population operators $\mathscr{K}_P$, $\mathscr{C}_P$, $\mathscr{C}_P^{\mathrm{cent}}$, MSPE functionals, and `SeqL2` isometric reductions |
| `GHCMAuxiliaryLemmas.lean` | 709 | Conditional expectation pull-out, uniform absolute continuity of scaled $\chi^2_1$ and $\sqrt{\cdot}$, and trace-class tightness (Lemmas 10–11, 13–15) |
| `GHCMQuantileContinuity.lean` | 989 | Uniform trace-norm continuity of Gaussian norm-squared quantiles on $\{\lVert C \rVert_{\mathrm{op}} \ge c\}$ (Lemma 12) |
| `GHCMMasterConditioning.lean` | 1,176 | Sample-conditioning cross-term and residual-product negligible-error bounds for the GHCM operator statistic |
| `GHCMEmpCovConsistency.lean` | 1,328 | Uniform trace-norm consistency $\lVert \hat{\mathscr{C}} - \mathscr{C}_P^{\mathrm{cent}} \rVert_{\mathrm{TR}} \to^P 0$ and general asymptotic normality |
| `GHCMAsymptoticNormality.lean` | 1,448 | Uniform asymptotic normality and covariance consistency under null conditional independence (Theorem 2) |
| `GHCMUniformLevel.lean` | 1,325 | Uniform asymptotic level of the GHCM test over non-degenerate null families (Equations 14–15, Theorem 3) |
| `GHCMSampleSplitPower.lean` | 1,265 | Sample-split GHCM uniform asymptotic normality, level, and $n^{-1/2}$-local-alternative power (Theorem 4) |
| `GHCMUncenteredCounterexample.lean` | 481 | Machine-checked counterexample `thm4_uncentered_cov_counterexample` to the literal uncentered $\mathscr{C}_P$ formula under alternatives |
| `RidgeRegressionEstimator.lean` | 1,400 | Hilbertian linear model (Eqs. 16–19, 21–22), representer theorem (Lemma 16), closed-ray GCV selector `ridgeGCVGamma`, and open-ray counterexample (Eq. 20) |
| `RidgeRegressionConditionalMSPE.lean` | 1,176 | Almost-sure conditional in-sample MSPE bound given $Z^{(n)}$ for fixed and data-driven $\hat{\gamma}(Z^{(n)})$ (Lemma 17) |
| `RidgeRegressionBounds.lean` | 1,117 | Koltchinskii's truncated eigenvalue bound (Lemma 18) and unconditional fixed-$\gamma$ and GCV ridge MSPE bounds (Lemma 19) |
| `RidgeRegressionGHCM.lean` | 783 | Uniform asymptotic level of the GCV ridge-regression GHCM test (Theorem 5) |
| `RidgeExponentialDecay.lean` | 525 | Repaired $O(\log n / n)$ GCV ridge MSPE bound under exponential eigenvalue decay (Corollary 2) and proof-bound refutation |
| `RidgeExponentialDecayCounterexample.lean` | 1,252 | End-to-end probabilistic counterexample `cor2_literal_littleO_counterexample` on `SeqL2` refuting literal $o(\log n / n)$ |
| `HeadlineNonvacuity.lean` | 1,026 | Unconditional infinite-dimensional `SeqL2` non-vacuity witnesses for Theorems 2, 3, 4, and 5 |

*(Note: 43 `.lean` modules total, all strictly under 1,500 lines.)*

## Paper-to-Lean Correspondence

### Main Text (§1–§5)

| Paper Item | Source Location (`article.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Equations (4)–(7) & GHCM Statistic | `338–395` | `ghcmResidualOuter`, `ghcmOpStat`, `ghcmStat`, `ghcmEmpCov`, `eq7_ghcmStat_inner_product_form` | `GHCMStatisticAndGram.lean` |
| Algorithm 1 (GHCM $p$-value & test) | `428–451` | `alg1GhcmCenteredGramMatrix`, `alg1_ghcmEmpCov_nonzero_eigenvalues_eq`, `alg1GhcmPValue`, `ghcmTest`, `alg1_ghcmTest_eq_one_iff_pvalue_le` | `GHCMStatisticAndGram.lean` |
| Theorem 1 (`thm:main_hardness_theorem`) | `508–517, 2327–2466` | `thm1_main_hardness_theorem`, `thm1_main_hardness_theorem_prob`, `thm1_nonvacuous` | `GaussianHardnessInfiniteDim.lean` |
| Proposition 1 (`prop:hardness_sparse_basis_dependence`) | `553–565, 2248–2324` | `prop1_hardness_sparse_basis_dependence`, `prop1_hardness_sparse_basis_dependence_prob` | `GaussianHardnessZBasis.lean` |
| Equation (11) (`eq:t-test`) | `573–580` | `olsTTest`, `eq11_ols_pointwise_level_and_power`, `eq11_ols_pointwise_level_and_power_prob` | `OLSTestPointwise.lean` |
| Definition 1 (`def:unif_conv_dist_prob`, Eqs. 12–13) | `624–639` | `dBL`, `UniformlyConvergesInDistrib`, `UniformlyConvergesInProb` | `UniformConvergence.lean` |
| Theorem 2 (`thm:asymptotic_normality_of_test_statistic`) | `714–748, 2948–3169` | `thm2_ghcm_asymptotic_normality_and_cov` | `GHCMAsymptoticNormality.lean` |
| Equations (14)–(15) & Theorem 3 (`thm:level of test`) | `769–777, 3173–3248` | `thm3_ghcm_uniform_level` | `GHCMUniformLevel.lean` |
| Theorem 4 (`thm:power-with-sample-splitting`) | `812–828, 3250–3316` | `thm4_sample_split_ghcm_power` (see also `thm4_uncentered_cov_counterexample`) | `GHCMSampleSplitPower.lean`, `GHCMUncenteredCounterexample.lean` |
| Equations (16)–(22) (Hilbertian Ridge & GCV) | `840–886` | `eq16_17_condExp_hilbertian_linear_model`, `eq18_hsNorm_sq_double_tsum`, `eq19_ridgeOperator_unique_minimizer`, `ridgeGCVObj`, `ridgeGCVGamma`, `eq21_22_ridgeOperator_fitted_eq`, `eq20_open_ray_argmin_empty_counterexample` | `RidgeRegressionEstimator.lean` |
| Theorem 5 (`thm:kernel-regression-ghcm`) | `890–910, 3601–3629` | `thm5_ridge_regression_ghcm_uniform_level` | `RidgeRegressionGHCM.lean` |

### Appendix A: Conditional Distributions & Gaussian Random Elements

| Paper Item | Source Location (`article.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Lemma 6 (`lem:exists_cond_dist`) | `1719–1724` | `lemma6_exists_condDistrib_polish` | `ConditionalAndHilbertGaussian.lean` |
| Lemma 7 (`lem:measurable_kernel_section`) | `1728–1737` | `lemma7_measurable_kernel_section` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 2 (`prop:existence_integration_measure`) | `1740–1752` | `prop2_existence_integration_measure` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 3 (`prop:substitution_cond_dist`) | `1773–1783` | `prop3_substitution_condDistrib` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 4 (`prop:cond_indep_cond_dist`) | `1804–1812` | `prop4_condIndep_of_condDistrib_factor` | `ConditionalAndHilbertGaussian.lean` |
| Remark 1 (`rem:orthogonal_covariance`) | `1845–1856` | `remark1_orthogonal_block_covariance` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 5 (`prop:gaussian_indep_cov`) | `1860–1868` | `prop5_gaussian_indep_iff_crossCov_zero` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 6 (`prop:gaussian_affine_map`) | `1885–1893` | `prop6_gaussian_affine_map` | `ConditionalAndHilbertGaussian.lean` |
| Proposition 7 (`prop:gaussian_cond_dist`) | `1904–1925` | `prop7_gaussian_condDistrib`, `prop7_gaussian_condDistrib_finDim`, `prop7_gaussian_condDistrib_general` | `ConditionalAndHilbertGaussian.lean`, `GaussianBasisDependence.lean` |
| Lemma 4 (`lem:gaussian-conditional-dependence-basis`) | `1935–1971` | `lemma4_gaussian_cond_dependence_basis`, `lemma4_gaussian_cond_dependence_basis_ge`, `lemma4_unbounded_range_counterexample` | `GaussianBasisDependence.lean`, `GaussianBasisCounterexamples.lean` |
| Lemma 5 (`lem:gaussian-conditional-dependence-basis-variant`) | `2004–2030` | `lemma5_gaussian_cond_dependence_basis_variant`, `lemma5_gaussian_cond_dependence_basis_variant_ge`, `lemma5_unbounded_range_counterexample` | `GaussianBasisDependence.lean`, `GaussianBasisCounterexamples.lean` |

### Appendix B: Proofs for Gaussian Hardness Results

| Paper Item | Source Location (`article.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Lemma 1 (`lem:size_power_tv_distance`) | `2040–2060` | `lemma1_size_power_tv_distance`, `lemma1_power_le_size_add_tv` | `MinimaxTVBounds.lean` |
| Lemma 2 (`lem:tv_chi_sq`) | `2063–2082` | `lemma2_tv_sq_le_chiSq` | `MinimaxTVBounds.lean` |
| Theorem 6 (`thm:gaussian_simple_power_bound`) | `2086–2150` | `thm6_gaussian_simple_power_bound`, `thm6_power_bound_tendsto_size` | `SimpleGaussianPowerBound.lean` |
| Theorem 7 (`thm:gaussian_multivariate_power_bound`) | `2153–2210` | `thm7_gaussian_multivariate_power_bound`, `thm7_gaussian_multivariate_power_bound_semidef`, `thm7_literal_binom_n_radicand_neg_counterexample` | `MultivariateGaussianPowerBound.lean` |
| Lemma 3 (`lem:reduction_to_simple_gaussian`) | `2213–2245` | `lemma3_exists_triangular_reduction`, `lemma3_reduction_to_simple_gaussian`, `lemma3_all_pos_corr_counterexample` | `GaussianHardnessFiniteDim.lean` |
| Theorem 8 (`thm:gaussian_flm_hardness`) | `2469–2504` | `thm8_gaussian_finiteDim_XY_infiniteDim_Z_hard` | `GaussianFLMClass.lean` |

### Appendix C.1 & C.3: Uniform Stochastic Convergence, LLN & Hilbert-Space CLT

| Paper Item | Source Location (`article.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Proposition 8 (`prop:unif_conv_subseq`) | `2516–2545` | `prop8_uniform_conv_distrib_seq_iff`, `prop8_uniform_conv_prob_seq_iff`, `prop8_uniform_conv_seq_iff` | `UniformConvergence.lean` |
| Proposition 9 (`prop:unif_cont_mapping`) | `2548–2567` | `prop9_uniform_continuous_mapping_distrib`, `prop9_uniform_continuous_mapping_prob`, `prop9_uniform_continuous_mapping` | `UniformConvergence.lean` |
| Definition 2 (`def:unif_tight`) & Definition 3 (`def:rel_compact`) | `2570–2585` | `IsTightMeasureFamily`, `IsUniformlyTight`, `IsSequentiallyTight`, `IsRelativelyCompactMeasureFamily` | `UniformConvergence.lean` |
| Proposition 10 (`prop:unif_cont_mapping_tight`) | `2590–2618` | `prop10_uniform_conv_prob_continuous_of_tight` | `UniformConvergence.lean` |
| Definition 4 (`def:unif_abs_cont`) & Definition 5 (`def:unif_int`) | `2622–2640` | `IsUniformlyAbsContMeasure`, `IsUniformlyAbsCont` | `UniformConvergence.lean` |
| Proposition 11 (`prop:unif_abs_cont_unif_int`) | `2644–2672` | `prop11_uniform_abs_cont_iff_uniform_integrable` | `UniformConvergence.lean` |
| Proposition 12 (`prop:unif_abs_cont_dom`) | `2675–2692` | `prop12_uniform_abs_cont_domination`, `prop12_missing_tightness_counterexample` | `UniformConvergence.lean` |
| Corollary 1 (`cor:unif_abs_cont_gauss_leb`) | `2695–2706` | `cor1_uniform_abs_cont_lebesgue_iff_gaussian`, `cor1_missing_tightness_counterexample` | `UniformConvergence.lean` |
| Theorem 9 (`thm:sum_unif_abs_cont`) | `2709–2726` | `thm9_indep_add_preserves_uniform_abs_cont_lebesgue` | `UniformConvergence.lean` |
| Proposition 13 (`prop:unif_conv_cdf`) | `2730–2795` | `prop13_uniform_conv_cdf` | `UniformCdfAndSlutsky.lean` |
| Proposition 14 (`prop:unif_conv_tight`) | `2798–2824` | `prop14_uniform_conv_distrib_implies_seq_tight` | `UniformCdfAndSlutsky.lean` |
| Proposition 15 (`prop:unif_slutsky`) | `2827–2865` | `prop15_uniform_slutsky_add`, `prop15_uniform_slutsky_smul`, `prop15_uniform_slutsky` | `UniformCdfAndSlutsky.lean` |
| Lemma 8 (`lem:hilbert_von_bahr_esseen`) | `3322–3352` | `lemma8_hilbert_expected_sq_norm_sum_finset`, `lemma8_hilbert_expected_sq_norm_sum`, `lemma8_hilbert_expected_sq_norm_sum_range` | `UniformHilbertLLN.lean` |
| Proposition 16 (`prop:unif_lln_hilbert`) | `3355–3369` | `prop16_uniform_hilbert_lln` | `UniformHilbertLLN.lean` |
| Proposition 17 (`prop:unif_lln_banach`) | `3372–3401` | `prop17_uniform_banach_schauder_lln` | `UniformHilbertLLN.lean` |
| Proposition 18 (`prop:unif_weak_conv_hilbert`) | `3405–3424` | `prop18_hilbert_uniform_conv_distrib_of_inner_and_tight` | `UniformHilbertCLT.lean` |
| Proposition 19 (`prop:unif_clt_hilbert`) | `3427–3450` | `prop19_uniform_hilbert_clt_law`, `prop19_uniform_hilbert_clt` | `UniformHilbertCLT.lean` |

### Appendix C.2 & C.4: GHCM Auxiliary Lemmas, Ridge Regression & Headline Non-Vacuity

| Paper Item | Source Location (`article.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Lemma 9 (`lem:gram_matrix_norm_eigenvalues`) | `2870–2895` | `lemma9_hilbert_sum_norm_sq`, `lemma9SumRankOneEigenspaceEquiv`, `lemma9_sum_rankOne_nonzero_eigenvalues` | `GHCMStatisticAndGram.lean` |
| Lemma 10 (`lem:cond_exp_unif_prob_zero`) | `2898–2910` | `lemma10_condExp_abs_unif_prob_zero`, `lemma10_condExp_norm_unif_prob_zero` | `GHCMAuxiliaryLemmas.lean` |
| Lemma 11 (`lem:cond_exp_inner_pull_out`) | `2913–2922` | `lemma11_condExp_inner_pull_out`, `condExp_hsOuter_pull_out_left`, `condExp_hsOuter_pull_out_right` | `GHCMAuxiliaryLemmas.lean` |
| Lemma 12 (`lem:quantile_continuity`) | `3175–3196` | `lemma12_quantile_map_trace_continuous`, `lemma12_quantile_map_trace_uniformContinuousOn` | `GHCMQuantileContinuity.lean` |
| Lemma 13 (`lem:scaled_chisq_unif_abs_cont`) | `3199–3210` | `lemma13_scaled_chisq_measure_uniform_abs_cont`, `lemma13_scaled_chisq_uniform_abs_cont` | `GHCMAuxiliaryLemmas.lean` |
| Lemma 14 (`lem:sqrt_unif_abs_cont`) | `3213–3220` | `lemma14_sqrt_preserves_uniform_abs_cont` | `GHCMAuxiliaryLemmas.lean` |
| Lemma 15 (`lem:trace_class_tight`) | `2925–2945` | `lemma15_outer_self_traceClass_tight` | `GHCMAuxiliaryLemmas.lean` |
| Lemma 16 (`lem:representer`) | `855–866` | `lemma16_representer_theorem` | `RidgeRegressionEstimator.lean` |
| Lemma 17 (`lem:regression-conditional-mspe`) | `3560–3563` | `lemma17_ridge_conditional_mspe_data_driven`, `lemma17_ridge_conditional_mspe_bound` | `RidgeRegressionConditionalMSPE.lean` |
| Lemma 18 (`lem:koltchinskii`, Eq. 23) | `3455–3559` | `lemma18_koltchinskii_expected_min_eigenvalues`, `lemma18_koltchinskii_mercer_nat` | `RidgeRegressionBounds.lean` |
| Lemma 19 (`lem:regression-gamma-hat-upper-bound`, Eqs. 24–25) | `3564–3597` | `lemma19_ridge_gcv_mspe_upper_bound`, `bddAbove_ridge_gcv_inf_of_l2_bound` | `RidgeRegressionBounds.lean` |
| Corollary 2 (`cor:exponential-decay-mse`) | `3631–3650` | `cor2_exponential_decay_mse_bigO`, `cor2_proof_bounds_not_littleO`, `cor2_literal_littleO_counterexample` | `RidgeExponentialDecay.lean`, `RidgeExponentialDecayCounterexample.lean` |
| Infinite-dimensional `SeqL2` headline witnesses | — | `thm1_nonvacuous`, `nonvacuity_thm2_thm3_thm5_ridge_ghcm`, `nonvacuity_thm4_sample_split_power` | `GaussianHardnessInfiniteDim.lean`, `HeadlineNonvacuity.lean` |

## Formalization Notes

All modules compile without `sorry` or custom axioms, relying solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). During formalization of `arXiv:2101.07108v3`, several minor hypothesis omissions and typographical discrepancies in proofs and auxiliary statements were identified; in each case, we formalize both a **machine-checked counterexample** to the literal unamended wording and the **sharp repaired theorem** needed for the paper's main results:

1. **Bounded Regression-Range Condition in Gaussian Basis Lemmas 4 & 5 (`article.tex:1935–1971, 2004–2030`)**: The proofs of Lemmas 4 and 5 invoke Proposition 7 (`prop:gaussian_cond_dist`), which requires $\mathrm{ran}(\mathscr{C}_{Z, (X, Y)}) \subseteq \mathrm{ran}(\mathscr{C}_Z)$ so that a bounded linear conditional-mean operator exists. In infinite dimensions, injective covariance operators $\mathscr{C}_Z$ (`ker = ⊥`) can have dense proper range; `lemma4_unbounded_range_counterexample` and `lemma5_unbounded_range_counterexample` (`GaussianBasisCounterexamples.lean`) construct explicit non-singular Gaussian triples $(X, Y, Z)$ on $\mathbb{R} \times \mathbb{R} \times \mathrm{SeqL2}$ with $X \not\perp\!\!\!\perp Y \mid Z$ such that in *every* orthonormal basis of `SeqL2` and at *every* finite cutoff $m$, $X \perp\!\!\!\perp Y \mid (Z_1, \dots, Z_m)$. Note that Theorem 1, Proposition 1, and Theorem 8 construct their finite-cutoff lifts explicitly with bounded finite-rank couplings (`exists_zBasis_cutoff_lift`), so all main hardness theorems hold unconditionally as stated.
2. **Per-Coordinate Pair Count in Theorem 7 and Nonnegative Singular Correlations in Lemma 3 (`article.tex:2159, 2201, 2224`)**: In Theorem 7, the hypercube $\chi^2$ factor uses the per-coordinate pair count $\binom{n}{2}$ across each of the $d$ independent rotated blocks: $(1 - \rho^2)^{-n d} \sum_{k=0}^d \binom{d}{k} \rho^{2 k} (1 - 2 \rho^2)^{\binom{n}{2} k} = ((1 + (1 - 2 \rho^2)^{\binom{n}{2}} \rho^2 - \rho^2) / (1 - \rho^2)^n)^d$, whereas `article.tex:2159, 2201` writes the typographical exponent $\binom{n}{2 d}$ (refuted for $d \ge 1, n = 2, 2 d > n$, where $\binom{2}{2 d} = 0$ makes the literal radicand negative: `thm7_literal_binom_n_radicand_neg_counterexample`). Similarly, Lemma 3 extracts canonical correlations via SVD (`fullSVD`), which are always $\ge 0$; `lemma3_all_pos_corr_counterexample` shows why the literal quantifier "for *all* $\rho \in (0, 1)^d$" in Lemma 3 requires matching the canonical correlations ($\rho_j \ge 0$) rather than arbitrary larger $\rho$.
3. **Uniform Tightness in Domination Proposition 12 and Corollary 1 (`article.tex:2675–2706`)**: Proposition 12 states that if $\{Q_\theta\}$ is uniformly absolutely continuous with respect to $\{P_\theta\}$ and $P_\theta \ll \mu$ for a single reference measure $\mu$, then $\{Q_\theta\}$ is uniformly absolutely continuous with respect to $\mu$. When $\{P_\theta\}$ is an infinite family without uniform tightness (e.g. shifted Dirac or unit-variance Gaussian measures $P_n = Q_n = \mathcal{N}(n, 1)$ with $\mu = \mathrm{Lebesgue}$ or $\mathcal{N}(0, 1)$), $Q_n = P_n$ is trivially uniformly absolutely continuous with respect to $\{P_n\}$ yet fails uniform absolute continuity with respect to $\mu$ (`prop12_missing_tightness_counterexample`, `cor1_missing_tightness_counterexample`). Adding uniform tightness of $\{P_\theta\}$ (`IsTightMeasureFamily P`, satisfied in every application in Appendix C.2 where $P_\theta$ is either a fixed law or a tight Gaussian family) yields the sharp repaired statements `prop12_uniform_abs_cont_domination` and `cor1_uniform_abs_cont_lebesgue_iff_gaussian`.
4. **Centered Population Covariance Operator $\mathscr{C}_P^{\mathrm{cent}}$ in Theorem 4 (`article.tex:816–818`)**: Under the conditional-independence null $\tilde{\mathcal{P}}_0$, $\mathscr{K}_P = \mathbb{E}_P[\varepsilon_P \otimes \xi_P] = 0$, so the uncentered second-moment operator $\mathscr{C}_P = \mathbb{E}_P[(\varepsilon_P \otimes \xi_P) \otimes_{\mathrm{HS}} (\varepsilon_P \otimes \xi_P)]$ coincides with $\mathrm{Cov}_P(\varepsilon_P \otimes \xi_P)$ (`ghcmCenteredPopCov_eq_popCov_of_expCondCov_zero`). Under non-null alternatives ($\mathscr{K}_P \neq 0$) in Theorem 4, both the centered CLT limit $\tilde{\mathscr{T}}_n \rightsquigarrow \mathcal{N}(0, \mathscr{C}_P^{\mathrm{cent}})$ and the sample covariance $\hat{\mathscr{C}}$ (which subtracts $\overline{\hat{\varepsilon} \otimes \hat{\xi}}$ in Eq. 6) target the **centered** covariance $\mathscr{C}_P^{\mathrm{cent}} = \mathrm{Cov}_P(\varepsilon_P \otimes \xi_P) = \mathscr{C}_P - \mathscr{K}_P \otimes_{\mathrm{HS}} \mathscr{K}_P$; `thm4_uncentered_cov_counterexample` (`GHCMUncenteredCounterexample.lean`) verifies on an explicit model satisfying all hypotheses of Theorem 4 that neither $\tilde{\mathscr{T}}_n$ nor $\hat{\mathscr{C}}$ converges to the uncentered $\mathscr{C}_P$.
5. **Closed-Ray $[0, \infty)$ Extension of the GCV Objective in Equation (20) (`article.tex:870, 874, 3576`)**: On the open ray $(0, \infty)$, the piecewise-smooth GCV objective $G_K(\gamma) = \frac{1}{\gamma n} \sum_{i=1}^n \min(\hat{\mu}_i / 4, \gamma) + \gamma / 4$ can approach its infimum as $\gamma \downarrow 0$ without attaining a minimum on $(0, \infty)$ even when $K \neq 0$ (e.g. $n = 1, K = [8]$, where $G_K(\gamma) = 1 + \gamma / 4 > 1$ for $\gamma \in (0, 2]$: `eq20_open_ray_argmin_empty_counterexample`). Extending $G_K$ continuously to $[0, \infty)$ by $G_K(0) = \lim_{\gamma \downarrow 0} G_K(\gamma) = \mathrm{rank}(K) / n$ (`ridgeGCVObj`, corresponding to the minimum-norm interpolant $H_0 = K K^+$) yields a Borel-measurable global minimizer `ridgeGCVGamma` on $[0, \infty)$ evaluated in closed form over $n + 2$ spectral candidates and satisfying $\hat{\gamma}(0) = 0$.
6. **Typographical Corrections & `Real.sSup` Guard in Lemma 19 (`article.tex:3570, 3580`)**: In Lemma 19 (`lemma19_ridge_gcv_mspe_upper_bound`), $(\mu_{\theta, k})$ are the eigenvalues of $\mathrm{Cov}_\theta(Z_\theta)$ (rather than $\mathrm{Cov}_P(\varepsilon_P)$ at `article.tex:3570`), the uniform prefactor is $\max(\sigma^2, C^2)$ matching $\lVert \mathscr{S}_\theta \rVert_{\mathrm{HS}}^2 \le C^2$ (rather than $\max(\sigma^2, C)$ at `article.tex:3580`), and the supremum inequality over $\theta \in \Theta$ is guarded by `BddAbove` (automatically discharged whenever $\sup_\theta \mathbb{E}_\theta \lVert Z_\theta \rVert^2 \le M_Z < \infty$ via `bddAbove_ridge_gcv_inf_of_l2_bound`, as in Theorem 5 and Corollary 2) to prevent Mathlib's totalized `Real.sSup S = 0` default on unbounded sets.
7. **Sharp $O(\log n / n)$ Rate vs. Literal $o(\log n / n)$ in Corollary 2 (`article.tex:3634, 3640, 3648`)**: Under exponential eigenvalue decay $\mu_{\theta, k} \le a e^{-b(k+1)}$ ($a, b > 0$), balancing $\gamma_n = (n b)^{-1}$ in Lemma 19 gives the explicit non-asymptotic upper bound $\max(\sigma^2, C^2) \frac{\log(a n b) + 2 + b}{n b} = O(\log n / n)$ (`cor2_exponential_decay_mse_bigO` in `RidgeExponentialDecay.lean`). Both the intermediate proof expressions (`cor2_proof_bounds_not_littleO`) and the end-to-end uniform GCV ridge MSPE on an explicit infinite-dimensional `SeqL2` family satisfying every hypothesis of Corollary 2 (`cor2_literal_littleO_counterexample` in `RidgeExponentialDecayCounterexample.lean`) are proved **not** to be $o(\log n / n)$ (note that $\frac{\log n}{n} = o(n^{-1/2})$ still holds, so Theorem 5's MSPE rate requirement $o(n^{-1/2})$ remains fully satisfied).

## Building and Verifying Locally

From this package directory (`arxiv/2101.07108`):

```bash
# 1. Source lint check
python3 -B .lake/packages/PaperLib/scripts/fix_lean_lint.py --check Papers/arxiv_2101_07108

# 2. Full Lean 4 build (0 errors, 0 warnings)
lake build --no-ansi -q

# 3. Mathlib / PaperLib linter suite
lake exe runLinter --no-build Papers.arxiv_2101_07108

# 4. Lean 4 module-system check
lake exe module-system Papers.arxiv_2101_07108

# 5. Axiom audit (verifies standard Lean axioms only: propext, Classical.choice, Quot.sound)
lake exe axioms --root Papers

# 6. Source option & metadata validation
python3 -B .lake/packages/PaperLib/scripts/check_source_options.py Papers/arxiv_2101_07108
python3 -B .lake/packages/PaperLib/scripts/formalization_yaml.py validate formalization.yaml
```
