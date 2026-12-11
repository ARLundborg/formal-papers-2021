module
/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rask Lundborg, Rajen D. Shah, Jonas
   Peters, "Conditional Independence Testing in Hilbert Spaces with Applications to Functional
   Data Analysis", arXiv:2101.07108 (v3), https://arxiv.org/abs/2101.07108, DOI:
   https://doi.org/10.1111/rssb.12544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07108.GHCMQuantileContinuity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# GHCM Auxiliary Lemmas (§C.2.1: Lemmas 10, 11, 13, 14, and 15)

Formalization of **Appendix C.2.1 (`article.tex:2893–3050`)** of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`), re-exporting **Lemma 12** via `GHCMQuantileContinuity`:

- **Lemma 10 (`lem: Convergence to zero if conditional convergence to zero`,
  `article.tex:2896–2931`)**: `lemma10_condExp_abs_unif_prob_zero` and
  `lemma10_condExp_norm_unif_prob_zero`.
- **Lemma 11 (`lem: pulling out whats known`, `article.tex:2933–2952`)**:
  `lemma11_condExp_inner_pull_out`, `condExp_hsOuter_pull_out_left`, and
  `condExp_hsOuter_pull_out_right`.
- **Lemma 13 (`lem:uniform-absolute-continuity-of-gamma-family`, `article.tex:2969–2988`)**:
  `lemma13_scaled_chisq_measure_uniform_abs_cont` and `lemma13_scaled_chisq_uniform_abs_cont`.
- **Lemma 14 (`lem:uniform-absolute-continuity-preserved-under-square-root`,
  `article.tex:2990–3014`)**: `lemma14_sqrt_preserves_uniform_abs_cont`.
- **Lemma 15 (`lem:banachian-tightness-sufficient-condition`, `article.tex:3016–3049`)**:
  `isUniformlyTight_continuous_comp` and `lemma15_outer_self_traceClass_tight`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Lemma 10: Conditional Expectation Convergence to Zero (`article.tex:2896–2931`) -/

/-- **Lemma 10 (`lem: Convergence to zero if conditional convergence to zero`,
`article.tex:2896–2931`)**: let $(X_{n, \theta})_{n \in \mathbb{N}}$ be integrable real-valued
random variables on $(\Omega, \mathcal{F})$ equipped with probability measures
$(\mathbb{P}_\theta)_{\theta \in \Theta}$, and let $(\mathcal{F}_n)_{n \in \mathbb{N}}$ be
sub-$\sigma$-algebras of $\mathcal{F}$. If
$\mathbb{E}_\theta(|X_{n, \theta}| \mid \mathcal{F}_n) \overset{P}{\rightrightarrows} 0$, then
$X_{n, \theta} \overset{P}{\rightrightarrows} 0$. -/
theorem lemma10_condExp_abs_unif_prob_zero {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {mF : ℕ → MeasurableSpace Ω} (hmF : ∀ n, mF n ≤ m₀)
    {X_seq : ℕ → Θ → Ω → ℝ}
    (hX_int : ∀ n θ, Integrable (X_seq n θ) (P θ))
    (hcond : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((P θ)[fun ω' ↦ |X_seq n θ ω'| | mF n]) ω) (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P X_seq (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hcond ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := ε * η
  have hδ2 : 0 < δ / 2 := half_pos (mul_pos hε hη)
  have hlim := (Metric.tendsto_nhds.mp (hcond θ_seq (δ / 2) hδ2)) (η / 2) (half_pos hη)
  filter_upwards [hlim] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn ⊢
  let μ := P (θ_seq n)
  have : IsProbabilityMeasure μ := inferInstance
  let f : Ω → ℝ := fun ω ↦ |X_seq n (θ_seq n) ω|
  let W : Ω → ℝ := fun ω ↦ min (f ω) ε
  let C : Ω → ℝ := μ[f | mF n]
  let Y : Ω → ℝ := fun ω ↦ min (C ω) ε
  have hf_int : Integrable f μ := (hX_int n (θ_seq n)).abs
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ le_min (abs_nonneg _) hε.le
  have hW_int : Integrable W μ :=
    Integrable.mono' (integrable_const ε)
      (hf_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn ω)]
        exact min_le_right _ _)
  have hC_meas : Measurable C := (stronglyMeasurable_condExp.mono (hmF n)).measurable
  have hC_int : Integrable C μ := integrable_condExp
  have hY_int : Integrable Y μ :=
    Integrable.mono' (hC_int.norm.add (integrable_const ε))
      (hC_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Y, Pi.add_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases min_cases (C ω) ε with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · linarith [hε.le]
        · rw [abs_of_pos hε]; linarith [abs_nonneg (C ω)])
  have hmarkov : μ.real {ω | ε ≤ ‖X_seq n (θ_seq n) ω - 0‖} ≤ (∫ ω, W ω ∂μ) / ε := by
    have hset : {ω | ε ≤ ‖X_seq n (θ_seq n) ω - 0‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (W ω)} := by
      ext ω
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, W, f,
        ENNReal.ofReal_le_ofReal_iff (hW_nn ω), le_min_iff, le_refl, and_true]
    have hlin := mul_meas_ge_le_lintegral₀
      (hW_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ε)
    rw [← ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall hW_nn)] at hlin
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal (integral_nonneg hW_nn)] at hreal
    rw [hset, Measure.real_def, le_div_iff₀' hε]
    exact hreal
  have hW_cond_le_Y : μ[W | mF n] ≤ᵐ[μ] Y := by
    have h1 : μ[W | mF n] ≤ᵐ[μ] C :=
      condExp_mono hW_int hf_int (Eventually.of_forall fun _ ↦ min_le_left _ _)
    have h2 : μ[W | mF n] ≤ᵐ[μ] μ[fun _ ↦ ε | mF n] :=
      condExp_mono hW_int (integrable_const ε) (Eventually.of_forall fun _ ↦ min_le_right _ _)
    rw [condExp_const (hmF n) ε] at h2
    filter_upwards [h1, h2] with ω hω1 hω2
    exact le_min hω1 hω2
  have hE_meas : MeasurableSet {ω | δ / 2 ≤ ‖C ω - 0‖} :=
    measurableSet_le measurable_const (by simpa [sub_zero] using hC_meas.norm)
  have hY_dom : ∀ ω,
      Y ω ≤ δ / 2 + ε * ({ω' | δ / 2 ≤ ‖C ω' - 0‖}.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) :=
    fun ω ↦ by
      by_cases hge : δ / 2 ≤ ‖C ω - 0‖
      · simp only [mem_ofPred_eq, hge, indicator_of_mem, mul_one]
        linarith [min_le_right (C ω) ε, hδ2.le]
      · simp only [mem_ofPred_eq, hge, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
        push Not at hge
        rw [sub_zero, Real.norm_eq_abs] at hge
        exact (min_le_left _ _).trans ((le_abs_self _).trans hge.le)
  have hint_dom : Integrable
      (fun ω ↦ δ / 2 + ε * ({ω' | δ / 2 ≤ ‖C ω' - 0‖}.indicator (fun _ : Ω ↦ (1 : ℝ)) ω)) μ :=
    (integrable_const (δ / 2)).fun_add (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul ε)
  have hW_int_le : ∫ ω, W ω ∂μ ≤ δ / 2 + ε * μ.real {ω | δ / 2 ≤ ‖C ω - 0‖} := by
    calc ∫ ω, W ω ∂μ
        = ∫ ω, μ[W | mF n] ω ∂μ := (integral_condExp (hmF n)).symm
      _ ≤ ∫ ω, Y ω ∂μ := integral_mono_ae integrable_condExp hY_int hW_cond_le_Y
      _ ≤ ∫ ω, (δ / 2 + ε * ({ω' | δ / 2 ≤ ‖C ω' - 0‖}.indicator (fun _ : Ω ↦ (1 : ℝ)) ω)) ∂μ :=
          integral_mono hY_int hint_dom hY_dom
      _ = δ / 2 + ε * μ.real {ω | δ / 2 ≤ ‖C ω - 0‖} := by
          rw [integral_add (integrable_const (δ / 2))
            (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul ε),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
            integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  calc μ.real {ω | ε ≤ ‖X_seq n (θ_seq n) ω - 0‖}
      ≤ (∫ ω, W ω ∂μ) / ε := hmarkov
    _ ≤ (δ / 2 + ε * μ.real {ω | δ / 2 ≤ ‖C ω - 0‖}) / ε :=
        div_le_div_of_nonneg_right hW_int_le hε.le
    _ = η / 2 + μ.real {ω | δ / 2 ≤ ‖C ω - 0‖} := by
        dsimp only [δ]; field_simp [hε.ne']
    _ < η / 2 + η / 2 := by dsimp only [μ, C]; linarith [hn]
    _ = η := add_halves η

/-- Normed-space corollary of **Lemma 10**: for Banach/Hilbert-valued random variables
$X_{n, \theta}$ with integrable norms, if
$\mathbb{E}_\theta(\lVert X_{n, \theta} \rVert \mid \mathcal{F}_n) \overset{P}{\rightrightarrows}
0$, then $X_{n, \theta} \overset{P}{\rightrightarrows} 0$. -/
theorem lemma10_condExp_norm_unif_prob_zero {Θ Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {mF : ℕ → MeasurableSpace Ω} (hmF : ∀ n, mF n ≤ m₀)
    {X_seq : ℕ → Θ → Ω → E}
    (hX_int : ∀ n θ, Integrable (fun ω ↦ ‖X_seq n θ ω‖) (P θ))
    (hcond : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((P θ)[fun ω' ↦ ‖X_seq n θ ω'‖ | mF n]) ω) (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P X_seq (fun _ _ ↦ 0) := by
  have hcond_abs : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((P θ)[fun ω' ↦ |‖X_seq n θ ω'‖| | mF n]) ω) (fun _ _ ↦ 0) := by
    simpa only [abs_norm] using hcond
  have hreal := lemma10_condExp_abs_unif_prob_zero P hmF hX_int hcond_abs
  intro ε hε
  simpa only [sub_zero, Real.norm_eq_abs, abs_norm] using hreal ε hε

/-! ## 2. Lemma 11: Conditional Expectation Inner-Product and Outer-Product Pull-Out
    (`article.tex:2933–2952`) -/

/-- **Lemma 11 (`lem: pulling out whats known`, `article.tex:2933–2952`)**: let $X, Y : \Omega \to
\mathcal{H}$ take values in a complete real Hilbert space $\mathcal{H}$, and let $\mathcal{D} \le
\mathcal{F}$ be a sub-$\sigma$-algebra such that $X$ is $\mathcal{D}$-strongly measurable. If
$Y$ and $\lVert X \rVert \lVert Y \rVert$ are integrable under $\mathbb{P}$, then
\[
  \mathbb{E}(\langle X, Y \rangle \mid \mathcal{D}) =^{\mathrm{a.s.}}
    \langle X, \mathbb{E}(Y \mid \mathcal{D}) \rangle.
\] -/
theorem lemma11_condExp_inner_pull_out {Ω H : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Measure Ω) {m_D : MeasurableSpace Ω} (hm_D : m_D ≤ m₀)
    {X Y : Ω → H}
    (hX_meas : StronglyMeasurable[m_D] X)
    (hY_int : Integrable Y P)
    (hXY_int : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) P) :
    P[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | m_D] =ᵐ[P] fun ω ↦ ⟪X ω, (P[Y | m_D]) ω⟫_ℝ := by
  have hX_asm : AEStronglyMeasurable[m₀] X P := (hX_meas.mono hm_D).aestronglyMeasurable
  have h_inner_asm : AEStronglyMeasurable[m₀] (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
    Continuous.comp_aestronglyMeasurable (continuous_inner (𝕜 := ℝ))
      (hX_asm.prodMk hY_int.aestronglyMeasurable)
  have h_inner_int : Integrable (fun ω ↦ (innerSL ℝ (X ω)) (Y ω)) P :=
    Integrable.mono' hXY_int (by simpa only [innerSL_apply_apply] using h_inner_asm)
      (Eventually.of_forall fun ω ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm (X ω) (Y ω))
  have hfn1 : (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) = fun ω ↦ (innerSL ℝ (X ω)) (Y ω) := by ext ω; simp
  have hfn2 : (fun ω ↦ ⟪X ω, (P[Y | m_D]) ω⟫_ℝ) = fun ω ↦ (innerSL ℝ (X ω)) ((P[Y | m_D]) ω) := by
    ext ω; simp
  rw [hfn1, hfn2]
  exact condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas h_inner_int hY_int

/-- Left pull-out property of conditional expectation for the Hilbert–Schmidt outer product
`hsOuter : H_X → H_Y → HSOp H_X H_Y`: if $X$ is $\mathcal{D}$-strongly measurable and $Y$ and
$\lVert X \rVert \lVert Y \rVert$ are integrable, then
$\mathbb{E}(X \otimes Y \mid \mathcal{D}) =^{\mathrm{a.s.}}
X \otimes \mathbb{E}(Y \mid \mathcal{D})$. -/
theorem condExp_hsOuter_pull_out_left {Ω H_X H_Y : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    (P : Measure Ω) {m_D : MeasurableSpace Ω} (hm_D : m_D ≤ m₀)
    {X : Ω → H_X} {Y : Ω → H_Y}
    (hX_meas : StronglyMeasurable[m_D] X)
    (hY_int : Integrable Y P)
    (hXY_int : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) P) :
    P[fun ω ↦ hsOuter (X ω) (Y ω) | m_D] =ᵐ[P]
      fun ω ↦ hsOuter (X ω) ((P[Y | m_D]) ω) := by
  have hX_asm : AEStronglyMeasurable[m₀] X P := (hX_meas.mono hm_D).aestronglyMeasurable
  have h_asm : AEStronglyMeasurable[m₀] (fun ω ↦ hsOuterCLM (X ω) (Y ω)) P :=
    Continuous.comp_aestronglyMeasurable hsOuterCLM.isBoundedBilinearMap.continuous
      (hX_asm.prodMk hY_int.aestronglyMeasurable)
  have h_int : Integrable (fun ω ↦ hsOuterCLM (X ω) (Y ω)) P :=
    Integrable.mono' hXY_int h_asm (Eventually.of_forall fun ω ↦ by simp [norm_hsOuter])
  have hfn1 : (fun ω ↦ hsOuter (X ω) (Y ω)) = fun ω ↦ hsOuterCLM (X ω) (Y ω) := by ext ω; simp
  have hfn2 : (fun ω ↦ hsOuter (X ω) ((P[Y | m_D]) ω)) =
      fun ω ↦ hsOuterCLM (X ω) ((P[Y | m_D]) ω) := by ext ω; simp
  rw [hfn1, hfn2]
  exact condExp_bilin_of_stronglyMeasurable_left hsOuterCLM hX_meas h_int hY_int

/-- Right pull-out property of conditional expectation for `hsOuter`: if $Y$ is
$\mathcal{D}$-strongly measurable and $X$ and $\lVert X \rVert \lVert Y \rVert$ are integrable, then
$\mathbb{E}(X \otimes Y \mid \mathcal{D}) =^{\mathrm{a.s.}}
\mathbb{E}(X \mid \mathcal{D}) \otimes Y$. -/
theorem condExp_hsOuter_pull_out_right {Ω H_X H_Y : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    (P : Measure Ω) {m_D : MeasurableSpace Ω} (hm_D : m_D ≤ m₀)
    {X : Ω → H_X} {Y : Ω → H_Y}
    (hY_meas : StronglyMeasurable[m_D] Y)
    (hX_int : Integrable X P)
    (hXY_int : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) P) :
    P[fun ω ↦ hsOuter (X ω) (Y ω) | m_D] =ᵐ[P]
      fun ω ↦ hsOuter ((P[X | m_D]) ω) (Y ω) := by
  have hY_asm : AEStronglyMeasurable[m₀] Y P := (hY_meas.mono hm_D).aestronglyMeasurable
  have h_asm : AEStronglyMeasurable[m₀] (fun ω ↦ hsOuterCLM (X ω) (Y ω)) P :=
    Continuous.comp_aestronglyMeasurable hsOuterCLM.isBoundedBilinearMap.continuous
      (hX_int.aestronglyMeasurable.prodMk hY_asm)
  have h_int : Integrable (fun ω ↦ hsOuterCLM (X ω) (Y ω)) P :=
    Integrable.mono' hXY_int h_asm (Eventually.of_forall fun ω ↦ by simp [norm_hsOuter])
  have hfn1 : (fun ω ↦ hsOuter (X ω) (Y ω)) = fun ω ↦ hsOuterCLM (X ω) (Y ω) := by ext ω; simp
  have hfn2 : (fun ω ↦ hsOuter ((P[X | m_D]) ω) (Y ω)) =
      fun ω ↦ hsOuterCLM ((P[X | m_D]) ω) (Y ω) := by ext ω; simp
  rw [hfn1, hfn2]
  exact condExp_bilin_of_stronglyMeasurable_right hsOuterCLM hY_meas h_int hX_int


/-! ## 4. Lemma 13: Uniform Absolute Continuity of Scaled $\chi^2_1$ Families
    (`article.tex:2969–2988`) -/

private lemma gaussianReal_zero_one_le_volume (s : Set ℝ) :
    gaussianReal 0 1 s ≤ volume s := by
  rw [gaussianReal_apply 0 one_ne_zero s]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := fun x ↦ by
    rw [gaussianPDF, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      simp only [NNReal.coe_one, mul_one]
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hpi
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
      simp only [NNReal.coe_one, mul_one]
      linarith
    calc (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0)))
        ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
  calc (∫⁻ x in s, gaussianPDF 0 1 x ∂volume)
      ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := lintegral_mono hpdf_le
    _ = volume s := setLIntegral_one s

/-- **Lemma 13, Measure Form (`lem:uniform-absolute-continuity-of-gamma-family`,
`article.tex:2969–2988`)**: if $\vartheta : \Theta \to \mathbb{R}_+$ is bounded away from $0$
($\exists c > 0,\; \forall \theta,\; c \le \vartheta(\theta)$), then the family of scaled
$\chi^2_1$ laws $\mu_\theta := \mathcal{L}(\vartheta(\theta) Z^2)$ ($Z \sim \mathcal{N}(0, 1)$) is
uniformly absolutely continuous with respect to Lebesgue measure `volume : Measure ℝ`. -/
theorem lemma13_scaled_chisq_measure_uniform_abs_cont {Θ : Type*}
    {ϑ : Θ → ℝ} {c : ℝ} (hc : 0 < c) (hϑ : ∀ θ : Θ, c ≤ ϑ θ) :
    IsUniformlyAbsContMeasure
      (fun θ : Θ ↦ (gaussianReal 0 1).map (fun z : ℝ ↦ ϑ θ * z ^ 2)) volume := by
  intro ε hε
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  let δ : ℝ := 2 * c * η * (ε / 8)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun B hB hvolB ↦ ?_⟩
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have hpt_le : ∀ θ : Θ,
        ((gaussianReal 0 1).map (fun z : ℝ ↦ ϑ θ * z ^ 2)).real B ≤ 3 * (ε / 4) := fun θ ↦ by
      have hϑ_pos : 0 < ϑ θ := hc.trans_le (hϑ θ)
      let f : ℝ → ℝ := fun z ↦ ϑ θ * z ^ 2
      have hf_meas : Measurable f := (continuous_const.mul (continuous_pow 2)).measurable
      let A : Set ℝ := f ⁻¹' B
      have hA_meas : MeasurableSet A := hf_meas hB
      let S_pos : Set ℝ := A ∩ Set.Ioi η
      let S_neg : Set ℝ := A ∩ Set.Iio (-η)
      have hSpos_meas : MeasurableSet S_pos := hA_meas.inter measurableSet_Ioi
      have hcov : A ⊆ Set.Icc (-η) η ∪ S_pos ∪ S_neg := fun z hz ↦ by
        rcases lt_trichotomy z (-η) with hlt | rfl | hgt
        · exact Or.inr ⟨hz, hlt⟩
        · exact Or.inl (Or.inl ⟨le_rfl, by linarith⟩)
        · by_cases hle : z ≤ η
          · exact Or.inl (Or.inl ⟨hgt.le, hle⟩)
          · exact Or.inl (Or.inr ⟨hz, not_le.1 hle⟩)
      have hvol_Spos : volume S_pos ≤ ENNReal.ofReal (ε / 8) := by
        have hf_deriv : ∀ z ∈ S_pos, HasDerivWithinAt f (2 * ϑ θ * z) S_pos z := fun z _ ↦ by
          have hd : HasDerivAt f (ϑ θ * (2 * z ^ (2 - 1))) z :=
            (hasDerivAt_pow 2 z).const_mul (ϑ θ)
          have heq : ϑ θ * (2 * z ^ (2 - 1)) = 2 * ϑ θ * z := by ring
          rw [heq] at hd
          exact hd.hasDerivWithinAt
        have hf_inj : Set.InjOn f S_pos := fun z₁ hz₁ z₂ hz₂ hfz ↦ by
          have hz₁_pos : 0 < z₁ := hη.trans hz₁.2
          have hz₂_pos : 0 < z₂ := hη.trans hz₂.2
          have hsq : z₁ ^ 2 = z₂ ^ 2 := mul_left_cancel₀ hϑ_pos.ne' hfz
          nlinarith
        have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
          hSpos_meas hf_deriv hf_inj (fun _ ↦ (1 : ℝ≥0∞))
        simp only [mul_one, setLIntegral_one] at hjac
        have himg_sub : f '' S_pos ⊆ B := by
          rintro _ ⟨z, ⟨hzA, _⟩, rfl⟩; exact hzA
        have hlow : ENNReal.ofReal (2 * c * η) * volume S_pos ≤ volume B := by
          calc ENNReal.ofReal (2 * c * η) * volume S_pos
              = ∫⁻ _ in S_pos, ENNReal.ofReal (2 * c * η) ∂volume := by
                  rw [setLIntegral_const, mul_comm]
            _ ≤ ∫⁻ z in S_pos, ENNReal.ofReal |2 * ϑ θ * z| ∂volume := by
                  refine setLIntegral_mono' hSpos_meas fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
                  have hz_gt : η < z := hz.2
                  have hprod_le : 2 * c * η ≤ 2 * ϑ θ * z := by
                    have h1 : 2 * c ≤ 2 * ϑ θ := by linarith [hϑ θ]
                    exact mul_le_mul h1 hz_gt.le hη.le (by positivity)
                  exact hprod_le.trans (le_abs_self _)
            _ = volume (f '' S_pos) := hjac.symm
            _ ≤ volume B := measure_mono himg_sub
        have hlt_mul : ENNReal.ofReal (2 * c * η) * volume S_pos ≤
            ENNReal.ofReal (2 * c * η) * ENNReal.ofReal (ε / 8) := by
          calc ENNReal.ofReal (2 * c * η) * volume S_pos
              ≤ volume B := hlow
            _ ≤ ENNReal.ofReal δ := hvolB.le
            _ = ENNReal.ofReal (2 * c * η) * ENNReal.ofReal (ε / 8) :=
                ENNReal.ofReal_mul (by positivity)
        have hne0 : ENNReal.ofReal (2 * c * η) ≠ 0 :=
          (ENNReal.ofReal_pos.2 (by positivity)).ne'
        exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).1 hlt_mul
      have hvol_Sneg : volume S_neg ≤ ENNReal.ofReal (ε / 8) := by
        have hneg_eq : S_neg = Neg.neg ⁻¹' S_pos := by
          ext z
          simp only [S_neg, S_pos, A, f, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi,
            even_two.neg_pow]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
        rw [hneg_eq, ← Measure.map_apply measurable_neg hSpos_meas, Measure.map_neg_eq_self]
        exact hvol_Spos
      have hg_mid : (gaussianReal 0 1).real (Set.Icc (-η) η) ≤ 2 * η := by
        have h1 : gaussianReal 0 1 (Set.Icc (-η) η) ≤ ENNReal.ofReal (2 * η) := by
          calc gaussianReal 0 1 (Set.Icc (-η) η)
              ≤ volume (Set.Icc (-η) η) := gaussianReal_zero_one_le_volume _
            _ = ENNReal.ofReal (η - (-η)) := Real.volume_Icc
            _ = ENNReal.ofReal (2 * η) := by ring_nf
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hg_pos : (gaussianReal 0 1).real S_pos ≤ ε / 8 := by
        have h1 := (gaussianReal_zero_one_le_volume S_pos).trans hvol_Spos
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hg_neg : (gaussianReal 0 1).real S_neg ≤ ε / 8 := by
        have h1 := (gaussianReal_zero_one_le_volume S_neg).trans hvol_Sneg
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hmap_real : ((gaussianReal 0 1).map f).real B = (gaussianReal 0 1).real A := by
        rw [Measure.real_def, Measure.real_def, Measure.map_apply hf_meas hB]
      rw [hmap_real]
      calc (gaussianReal 0 1).real A
          ≤ (gaussianReal 0 1).real (Set.Icc (-η) η ∪ S_pos ∪ S_neg) := measureReal_mono hcov
        _ ≤ (gaussianReal 0 1).real (Set.Icc (-η) η ∪ S_pos) + (gaussianReal 0 1).real S_neg :=
            measureReal_union_le _ _
        _ ≤ (gaussianReal 0 1).real (Set.Icc (-η) η) + (gaussianReal 0 1).real S_pos +
              (gaussianReal 0 1).real S_neg := by
            linarith [measureReal_union_le (μ := gaussianReal 0 1) (Set.Icc (-η) η) S_pos]
        _ ≤ 2 * η + ε / 8 + ε / 8 := by linarith
        _ = 3 * (ε / 4) := by dsimp only [η]; ring
    have hsup_le :
        sSup (Set.range fun θ : Θ ↦
          ((gaussianReal 0 1).map (fun z : ℝ ↦ ϑ θ * z ^ 2)).real B) ≤ 3 * (ε / 4) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      exact hpt_le θ
    linarith
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hemp : (Set.range fun θ : Θ ↦
        ((gaussianReal 0 1).map (fun z : ℝ ↦ ϑ θ * z ^ 2)).real B) = ∅ :=
      Set.range_eq_empty _
    rw [hemp, Real.sSup_empty]
    exact hε

/-- **Lemma 13, Random-Variable Form (`lem:uniform-absolute-continuity-of-gamma-family`,
`article.tex:2969–2988`)**: if $(Y_\theta)_{\theta \in \Theta}$ has law
$\mathcal{L}_\theta(Y_\theta) = \mathcal{L}(\vartheta(\theta) Z^2)$ with $Z \sim \mathcal{N}(0, 1)$
and $\vartheta(\theta) \ge c > 0$ for all $\theta \in \Theta$, then $(Y_\theta)_{\theta \in \Theta}$
is uniformly absolutely continuous over $\Theta$ with respect to Lebesgue measure. -/
theorem lemma13_scaled_chisq_uniform_abs_cont {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) {Y : Θ → Ω → ℝ} {ϑ : Θ → ℝ} {c : ℝ}
    (hc : 0 < c) (hϑ : ∀ θ : Θ, c ≤ ϑ θ)
    (hlaw : ∀ θ : Θ, (P θ).map (Y θ) = (gaussianReal 0 1).map (fun z : ℝ ↦ ϑ θ * z ^ 2)) :
    IsUniformlyAbsCont P Y volume := by
  unfold IsUniformlyAbsCont
  simpa only [hlaw] using lemma13_scaled_chisq_measure_uniform_abs_cont hc hϑ

/-! ## 5. Lemma 14: Preservation of Uniform Absolute Continuity Under Square Root
    (`article.tex:2990–3014`) -/

/-- **Lemma 14 (`lem:uniform-absolute-continuity-preserved-under-square-root`,
`article.tex:2990–3014`)**: let $(X_\theta)_{\theta \in \Theta}$ be a uniformly tight family of
a.e.-nonnegative real-valued random variables that is uniformly absolutely continuous with respect
to Lebesgue measure `volume : Measure ℝ`. Then $(\sqrt{X_\theta})_{\theta \in \Theta}$ is also
uniformly absolutely continuous with respect to Lebesgue measure. -/
theorem lemma14_sqrt_preserves_uniform_abs_cont {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → ℝ}
    (hX_aem : ∀ θ, AEMeasurable (X θ) (P θ))
    (hX_nn : ∀ θ, ∀ᵐ ω ∂P θ, 0 ≤ X θ ω)
    (htight : IsUniformlyTight P X)
    (huac : IsUniformlyAbsCont P X volume) :
    IsUniformlyAbsCont P (fun θ ω ↦ Real.sqrt (X θ ω)) volume := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    obtain ⟨K, hK_comp, hK_lt⟩ := htight (ε / 2) (half_pos hε)
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 1
    have hM_ge1 : 1 ≤ M := le_max_right R 1
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
    have hK_sub : K ⊆ Set.Icc (-M) M := fun y hy ↦ by
      have h1 : |y| ≤ M := by
        have h2 := Metric.mem_closedBall.1 (hR hy)
        rw [Real.dist_eq, sub_zero] at h2
        exact h2.trans (le_max_left R 1)
      exact abs_le.1 h1
    have hK_bdd : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real Kᶜ) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        have := isProbabilityMeasure_map_any (P θ) (X θ)
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    obtain ⟨δ', hδ'_pos, hδ'⟩ := huac (ε / 4) (by positivity)
    let δ : ℝ := δ' / (2 * Real.sqrt M)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun B hB hvolB ↦ ?_⟩
    let S : Set ℝ := Set.Icc 0 M ∩ (Real.sqrt ⁻¹' B)
    have hS_meas : MeasurableSet S :=
      measurableSet_Icc.inter (Real.continuous_sqrt.measurable hB)
    have hvol_S : volume S < ENNReal.ofReal δ' := by
      let B₀ : Set ℝ := B ∩ Set.Ioc 0 (Real.sqrt M)
      have hB₀_meas : MeasurableSet B₀ := hB.inter measurableSet_Ioc
      let sq_fun : ℝ → ℝ := fun x ↦ x ^ 2
      have hS_sub : S ⊆ ({0} : Set ℝ) ∪ (sq_fun '' B₀) := fun y ⟨⟨hy0, hyM⟩, hyB⟩ ↦ by
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · exact Or.inl rfl
        · refine Or.inr ⟨Real.sqrt y, ⟨hyB, ⟨Real.sqrt_pos.2 hy_pos, Real.sqrt_le_sqrt hyM⟩⟩, ?_⟩
          exact Real.sq_sqrt hy0
      have hderiv : ∀ x ∈ B₀, HasDerivWithinAt sq_fun (2 * x) B₀ x := fun x _ ↦ by
        have hd : HasDerivAt sq_fun (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
        simpa using hd.hasDerivWithinAt
      have hinj : Set.InjOn sq_fun B₀ := fun x₁ hx₁ x₂ hx₂ hsq ↦ by
        have hx₁_pos : 0 < x₁ := hx₁.2.1
        have hx₂_pos : 0 < x₂ := hx₂.2.1
        nlinarith
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        hB₀_meas hderiv hinj (fun _ ↦ (1 : ℝ≥0∞))
      simp only [mul_one, setLIntegral_one] at hjac
      have himg_le : volume (sq_fun '' B₀) ≤ ENNReal.ofReal (2 * Real.sqrt M) * volume B := by
        rw [hjac]
        calc (∫⁻ x in B₀, ENNReal.ofReal |2 * x| ∂volume)
            ≤ ∫⁻ _ in B₀, ENNReal.ofReal (2 * Real.sqrt M) ∂volume := by
              refine setLIntegral_mono' hB₀_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
              rw [abs_of_pos (by linarith [hx.2.1] : 0 < 2 * x)]
              linarith [hx.2.2]
          _ = ENNReal.ofReal (2 * Real.sqrt M) * volume B₀ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ENNReal.ofReal (2 * Real.sqrt M) * volume B :=
              _root_.mul_le_mul_right (measure_mono Set.inter_subset_left) _
      calc volume S
          ≤ volume (({0} : Set ℝ) ∪ (sq_fun '' B₀)) := measure_mono hS_sub
        _ ≤ volume ({0} : Set ℝ) + volume (sq_fun '' B₀) := measure_union_le _ _
        _ = volume (sq_fun '' B₀) := by simp
        _ ≤ ENNReal.ofReal (2 * Real.sqrt M) * volume B := himg_le
        _ < ENNReal.ofReal (2 * Real.sqrt M) * ENNReal.ofReal δ :=
            (ENNReal.mul_lt_mul_iff_right
              (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).2 hvolB
        _ = ENNReal.ofReal δ' := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            dsimp only [δ]
            have hne : 2 * Real.sqrt M ≠ 0 := by positivity
            congr 1; field_simp [hne]
    have hS_uac := hδ' S hS_meas hvol_S
    have hS_bdd : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real S) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        have := isProbabilityMeasure_map_any (P θ) (X θ)
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hpt_le : ∀ θ : Θ,
        ((P θ).map (fun ω ↦ Real.sqrt (X θ ω))).real B ≤ 3 * (ε / 4) := fun θ ↦ by
      have hsqrt_aem : AEMeasurable (fun ω ↦ Real.sqrt (X θ ω)) (P θ) :=
        Real.continuous_sqrt.measurable.comp_aemeasurable (hX_aem θ)
      have hmap_B : ((P θ).map (fun ω ↦ Real.sqrt (X θ ω))).real B =
          (P θ).real {ω | Real.sqrt (X θ ω) ∈ B} := by
        rw [Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable hsqrt_aem hB]; rfl
      have hmap_S : ((P θ).map (X θ)).real S = (P θ).real (X θ ⁻¹' S) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply_of_aemeasurable (hX_aem θ) hS_meas]
      have hmap_Kc : ((P θ).map (X θ)).real Kᶜ = (P θ).real (X θ ⁻¹' Kᶜ) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply_of_aemeasurable (hX_aem θ) hK_comp.isClosed.measurableSet.compl]
      let N : Set Ω := {ω | X θ ω < 0}
      have hN_zero : P θ N = 0 := by
        have hae := hX_nn θ
        rwa [Filter.Eventually, MeasureTheory.mem_ae_iff,
          show {ω | 0 ≤ X θ ω}ᶜ = N by ext ω; simp [N]] at hae
      have hN_real_zero : (P θ).real N = 0 := by simp [Measure.real_def, hN_zero]
      have hsub_ω : {ω | Real.sqrt (X θ ω) ∈ B} ⊆ N ∪ (X θ ⁻¹' S) ∪ (X θ ⁻¹' Kᶜ) := fun ω hω ↦ by
        by_cases hneg : X θ ω < 0
        · exact Or.inl (Or.inl hneg)
        · have h0 : 0 ≤ X θ ω := not_lt.1 hneg
          by_cases hleM : X θ ω ≤ M
          · exact Or.inl (Or.inr ⟨⟨h0, hleM⟩, hω⟩)
          · refine Or.inr fun hmemK ↦ (not_le.1 hleM).not_ge (hK_sub hmemK).2
      have hS_θ : (P θ).real (X θ ⁻¹' S) ≤ ε / 4 := by
        rw [← hmap_S]
        exact ((le_csSup hS_bdd ⟨θ, rfl⟩).trans_lt hS_uac).le
      have hK_θ : (P θ).real (X θ ⁻¹' Kᶜ) ≤ ε / 2 := by
        rw [← hmap_Kc]
        exact ((le_csSup hK_bdd ⟨θ, rfl⟩).trans_lt hK_lt).le
      rw [hmap_B]
      calc (P θ).real {ω | Real.sqrt (X θ ω) ∈ B}
          ≤ (P θ).real (N ∪ (X θ ⁻¹' S) ∪ (X θ ⁻¹' Kᶜ)) := measureReal_mono hsub_ω
        _ ≤ (P θ).real (N ∪ (X θ ⁻¹' S)) + (P θ).real (X θ ⁻¹' Kᶜ) := measureReal_union_le _ _
        _ ≤ (P θ).real N + (P θ).real (X θ ⁻¹' S) + (P θ).real (X θ ⁻¹' Kᶜ) := by
            linarith [measureReal_union_le (μ := P θ) N (X θ ⁻¹' S)]
        _ ≤ 0 + ε / 4 + ε / 2 := by linarith
        _ = 3 * (ε / 4) := by ring
    have hsup : sSup (Set.range fun θ : Θ ↦
        ((P θ).map (fun ω ↦ Real.sqrt (X θ ω))).real B) ≤ 3 * (ε / 4) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      exact hpt_le θ
    linarith
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    refine ⟨1, zero_lt_one, fun B _ _ ↦ ?_⟩
    have hemp : (Set.range fun θ : Θ ↦
        ((P θ).map (fun ω ↦ Real.sqrt (X θ ω))).real B) = ∅ := Set.range_eq_empty _
    rw [hemp, Real.sSup_empty]
    exact hε

/-! ## 6. Lemma 15: Trace-Class Uniform Tightness of Outer Products (`article.tex:3016–3049`) -/

/-- Continuous pushforward preserves `IsUniformlyTight`. -/
theorem isUniformlyTight_continuous_comp {Θ Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [T2Space F] [MeasurableSpace F] [BorelSpace F]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → E} (hX_aem : ∀ θ, AEMeasurable (X θ) (P θ))
    (htight : IsUniformlyTight P X) {ψ : E → F} (hψ : Continuous ψ) :
    IsUniformlyTight P (fun θ ω ↦ ψ (X θ ω)) := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    obtain ⟨K, hK_comp, hK_lt⟩ := htight ε hε
    let K_F : Set F := ψ '' K
    have hKF_comp : IsCompact K_F := hK_comp.image hψ
    refine ⟨K_F, hKF_comp, ?_⟩
    have hbdd_K : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real Kᶜ) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        have := isProbabilityMeasure_map_any (P θ) (X θ)
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    refine lt_of_le_of_lt ?_ hK_lt
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    dsimp only
    have hmap_eq : (P θ).map (fun ω ↦ ψ (X θ ω)) = ((P θ).map (X θ)).map ψ :=
      (AEMeasurable.map_map_of_aemeasurable hψ.measurable.aemeasurable (hX_aem θ)).symm
    have hKF_compl_meas : MeasurableSet K_Fᶜ := hKF_comp.isClosed.measurableSet.compl
    rw [hmap_eq, Measure.real_def, Measure.map_apply hψ.measurable hKF_compl_meas,
      ← Measure.real_def]
    have hpre_sub : ψ ⁻¹' K_Fᶜ ⊆ Kᶜ := fun x hx hxK ↦ hx ⟨x, hxK, rfl⟩
    exact (measureReal_mono hpre_sub).trans (le_csSup hbdd_K ⟨θ, rfl⟩)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    refine ⟨∅, isCompact_empty, ?_⟩
    have hemp : (Set.range fun θ : Θ ↦ ((P θ).map (fun ω ↦ ψ (X θ ω))).real (∅ : Set F)ᶜ) = ∅ :=
      Set.range_eq_empty _
    rw [hemp, Real.sSup_empty]
    exact hε

/-- **Lemma 15 (`lem:banachian-tightness-sufficient-condition`, `article.tex:3016–3049`)**: let
$(X_\theta)_{\theta \in \Theta}$ be $\mathcal{H}$-valued $L^2$ random variables such that
$\mathbb{E}_\theta(X_\theta) = 0$, $\mathbb{E}_\theta \lVert X_\theta \rVert^2 \le M_2$ for all
$\theta \in \Theta$, and for an orthonormal basis $(e_k)_{k \in \mathbb{N}}$ of $\mathcal{H}$,
\[
  \lim_{K \to \infty} \sup_{\theta \in \Theta}
    \sum_{k = K}^\infty \mathbb{E}_\theta(\langle X_\theta, e_k \rangle^2) = 0.
\]
Then $(X_\theta \otimes_{\mathcal{H}} X_\theta)_{\theta \in \Theta}$ (`tcOuter (X θ ω) (X θ ω)`) is
uniformly tight as a family of random variables in the trace-class Banach space
`TraceClassOp H`. -/
theorem lemma15_outer_self_traceClass_tight {Θ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H} (e : HilbertBasis ℕ ℝ H)
    {M_2 : ℝ} (hM2_nn : 0 ≤ M_2)
    (hX_lp2 : ∀ θ, MemLp (X θ) 2 (P θ))
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    (hM2 : ∀ θ, ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ ≤ M_2)
    (htail : Tendsto (fun K : ℕ ↦
      sSup (Set.range fun θ : Θ ↦ ∑' k : ℕ, ∫ ω, ⟪X θ ω, e (K + k)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    IsUniformlyTight P (fun θ ω ↦ tcOuter (X θ ω) (X θ ω)) := by
  have htight_H : IsUniformlyTight P X := by
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      unfold IsUniformlyTight
      have hcov_diag : ∀ (θ : Θ) (j : ℕ),
          ⟪covOp (P θ) (X θ) (e j), e j⟫_ℝ = ∫ ω, ⟪X θ ω, e j⟫_ℝ ^ 2 ∂P θ := fun θ j ↦ by
        rw [covOp, inner_crossCovOp (hX_lp2 θ) (hX_lp2 θ) (e j) (e j), hmean θ]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp [sq]
      let τ : ℕ → ℝ := fun K ↦
        sSup (Set.range fun θ : Θ ↦ ∑' k : ℕ, ∫ ω, ⟪X θ ω, e (K + k)⟫_ℝ ^ 2 ∂P θ)
      have hτ_bdd : ∀ K : ℕ, BddAbove
          (Set.range fun θ : Θ ↦ ∑' k : ℕ, ∫ ω, ⟪X θ ω, e (K + k)⟫_ℝ ^ 2 ∂P θ) :=
        fun K ↦ ⟨M_2, by
          rintro _ ⟨θ, rfl⟩
          simp_rw [← hcov_diag θ]
          rw [← integral_norm_sub_headProj_sq_eq (hX_lp2 θ) (hmean θ) e K]
          have hle_pt : ∀ ω, ‖X θ ω - basisHeadIncl e K (basisHeadProj e K (X θ ω))‖ ^ 2 ≤
              ‖X θ ω‖ ^ 2 := fun ω ↦ by
            have hall : HasSum (fun k : ℕ ↦ ⟪X θ ω, e k⟫_ℝ ^ 2) (‖X θ ω‖ ^ 2) := by
              simpa only [real_inner_comm (X θ ω) (e _), ← sq, real_inner_self_eq_norm_sq] using
                e.hasSum_inner_mul_inner (X θ ω) (X θ ω)
            have hrem_eq : ‖X θ ω - basisHeadIncl e K (basisHeadProj e K (X θ ω))‖ ^ 2 =
                ∑' k : ℕ, ⟪X θ ω, e (k + K)⟫_ℝ ^ 2 := by
              rw [norm_sub_headProj_sq_eq_tsum e K (X θ ω)]
              exact tsum_congr fun k ↦ by rw [Nat.add_comm]
            rw [hrem_eq, ← hall.tsum_eq, ← hall.summable.sum_add_tsum_nat_add K]
            linarith [Finset.sum_nonneg (s := Finset.range K) (fun k _ ↦ sq_nonneg ⟪X θ ω, e k⟫_ℝ)]
          have hrem_lp2 : MemLp (fun ω ↦ X θ ω - basisHeadIncl e K (basisHeadProj e K (X θ ω)))
              2 (P θ) := (hX_lp2 θ).sub ((basisHeadIncl e K ∘L basisHeadProj e K).comp_memLp'
                (hX_lp2 θ))
          exact (integral_mono (hrem_lp2.integrable_norm_pow (by norm_num))
            ((hX_lp2 θ).integrable_norm_pow (by norm_num)) hle_pt).trans (hM2 θ)⟩
      have hτ_nn : ∀ K : ℕ, 0 ≤ τ K := fun K ↦
        Real.sSup_nonneg (by
          rintro _ ⟨θ, rfl⟩
          exact tsum_nonneg fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      refine isTightMeasureFamily_of_trace_and_tail e (fun θ ↦ (P θ).map (X θ)) hM2_nn hτ_nn htail
        (fun θ ↦ (integrable_map_measure
          (by fun_prop : AEStronglyMeasurable (fun x : H ↦ ‖x‖ ^ 2) ((P θ).map (X θ)))
          (hX_lp2 θ).aemeasurable).2 ((hX_lp2 θ).integrable_norm_pow (by norm_num)))
        (fun θ ↦ by
          rw [integral_map (hX_lp2 θ).aemeasurable
            (by fun_prop : AEStronglyMeasurable (fun x : H ↦ ‖x‖ ^ 2) ((P θ).map (X θ)))]
          exact hM2 θ)
        (fun θ K ↦ by
          let P_K : H →L[ℝ] H := basisHeadIncl e K ∘L basisHeadProj e K
          have hmap_tail := integral_map (hX_lp2 θ).aemeasurable
            (((continuous_pow 2).comp (continuous_id.sub P_K.continuous).norm).aestronglyMeasurable)
          simp only [Function.comp_def, Pi.sub_apply, id_eq, P_K,
            ContinuousLinearMap.comp_apply] at hmap_tail
          rw [hmap_tail, integral_norm_sub_headProj_sq_eq (hX_lp2 θ) (hmean θ) e K]
          simp_rw [hcov_diag θ]
          exact le_csSup (hτ_bdd K) ⟨θ, rfl⟩)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      intro ε hε
      refine ⟨∅, isCompact_empty, ?_⟩
      have hemp : (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real (∅ : Set H)ᶜ) = ∅ :=
        Set.range_eq_empty _
      rw [hemp, Real.sSup_empty]
      exact hε
  exact isUniformlyTight_continuous_comp P (fun θ ↦ (hX_lp2 θ).aemeasurable) htight_H
    continuous_tcOuter_self

end Papers.arxiv_2101_07108

