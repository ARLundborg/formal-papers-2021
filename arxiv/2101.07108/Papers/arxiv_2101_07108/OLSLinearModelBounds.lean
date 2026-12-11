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

public import Papers.arxiv_2101_07108.OLSStudentTDistribution

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.StudentT.ChiSquared
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Marginal

/-!
# Finite-Sample Level and Type II Error Bounds for the Gaussian OLS $t$-Test

Supporting finite-sample Gaussian linear-model results for **Equation (11)** (`eq:OLStest`,
`article.tex:655–660`, Appendix C.2 `article.tex:2866–2889`) of Lundborg, Shah, and Peters
(2021/2022) (`arXiv:2101.07108v3`):

1. `olsLinearModelObsLaw`, exact finite-sample null level `olsFiniteTTest_null_exact`, and
   quantitative finite-sample Type II error bound `olsFiniteTTest_alt_error_le` via Wishart /
   Inverse-Gamma marginals.
2. Schur-complement linear-model decomposition `olsLinearModelObsLaw_eq_map_multivariateGaussian`
   for joint non-singular multivariate Gaussian laws.
3. Infinite-dimensional sparse-basis OLS Student-$t$ test `olsTTest` and Hilbert projection helpers.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix MatrixOrder ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Exact Finite-Sample Null Level and Quantitative Alternative Error Bound -/

/-- Single-observation law of $(X, U) \in \mathbb{R} \times \mathbb{R}^p$ in the Gaussian linear
regression model $X = \mu_0 + \langle \beta, U \rangle + \sigma \eta$ with
$U \sim \mathcal{N}(\mu_U, S_U)$ independent of $\eta \sim \mathcal{N}(0, 1)$. -/
noncomputable def olsLinearModelObsLaw {p : ℕ}
    (μ_U : EuclideanSpace ℝ (Fin p)) (S_U : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin p)) :=
  ((multivariateGaussian μ_U S_U).prod (gaussianReal 0 1)).map
    (fun q ↦ (μ₀ + ⟪β, q.1⟫_ℝ + σ * q.2, q.1))

instance isProbabilityMeasure_olsLinearModelObsLaw {p : ℕ}
    (μ_U : EuclideanSpace ℝ (Fin p)) (S_U : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    IsProbabilityMeasure (olsLinearModelObsLaw μ_U S_U μ₀ β σ) := by
  dsimp only [olsLinearModelObsLaw]
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      (μ₀ + ⟪β, q.1⟫_ℝ + σ * q.2, q.1)) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private noncomputable def olsReducedIndicator {m k : ℕ} (α β₀ σ ν : ℝ)
    (w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ)) : ℝ :=
  let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (TauCeti.Probability.wishartGram w.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let s₀ : ℝ := (G⁻¹) 0 0
  by classical exact
    if 0 < G.det then
      if olsStudentTQuantile ν α * Real.sqrt s₀ * (|σ| * Real.sqrt w.2.2) / Real.sqrt ν ≤
          |β₀ + σ * Real.sqrt s₀ * w.2.1| then 1 else 0
    else 0

private lemma measurable_olsReducedIndicator {m k : ℕ} (α β₀ σ ν : ℝ) :
    Measurable (olsReducedIndicator (m := m) (k := k) α β₀ σ ν) := by
  let Gf : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun w ↦ (TauCeti.Probability.wishartGram w.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  have hG_cont : Continuous Gf :=
    continuous_subtype_val.comp (continuous_wishartGram.comp continuous_fst)
  have h00 : Measurable (fun w ↦ ((Gf w)⁻¹) 0 0) :=
    (measurable_matrix_entry 0 0).comp (measurable_matrix_inv_real.comp hG_cont.measurable)
  have hS₁ : MeasurableSet
      {w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) | 0 < (Gf w).det} :=
    measurableSet_lt measurable_const hG_cont.matrix_det.measurable
  have hLHS : Measurable (fun w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ↦
      olsStudentTQuantile ν α * Real.sqrt (((Gf w)⁻¹) 0 0) *
        (|σ| * Real.sqrt w.2.2) / Real.sqrt ν) :=
    ((measurable_const.mul (Real.continuous_sqrt.measurable.comp h00)).mul
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_snd.comp measurable_snd)))).div_const _
  have hRHS : Measurable (fun w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ↦
      |β₀ + σ * Real.sqrt (((Gf w)⁻¹) 0 0) * w.2.1|) :=
    continuous_abs.measurable.comp (measurable_const.add
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp h00)).mul
        (measurable_fst.comp measurable_snd)))
  exact Measurable.ite hS₁
    (Measurable.ite (measurableSet_le hLHS hRHS) measurable_const measurable_const)
    measurable_const

private lemma olsFiniteTTest_integral_eq_reduced {m k : ℕ} (hkm : k + 1 < m) (α : ℝ)
    (μ_U : EuclideanSpace ℝ (Fin (k + 1)))
    {S_U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S_U.PosDef)
    (μ₀ : ℝ) (β : EuclideanSpace ℝ (Fin (k + 1))) (σ : ℝ) :
    let μ_V : Measure (Fin m → EuclideanSpace ℝ (Fin (k + 1))) :=
      Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U
    let μ_ZS : Measure (ℝ × ℝ) :=
      (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((m - (k + 1) : ℕ) : ℝ))
    let ν : ℝ := ((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1
    ∫ ω, olsFiniteTTest α ω
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) =
      ∫ w, olsReducedIndicator α (β 0) σ ν w ∂(μ_V.prod μ_ZS) := by
  intro μ_V μ_ZS ν
  let f_obs : EuclideanSpace ℝ (Fin (k + 1)) × ℝ → ℝ × EuclideanSpace ℝ (Fin (k + 1)) :=
    fun q ↦ (μ₀ + ⟪β, q.1⟫_ℝ + σ * q.2, q.1)
  have hf_obs : Measurable f_obs := by fun_prop
  have : ∀ _ : Fin (m + 1),
      SigmaFinite (((multivariateGaussian μ_U S_U).prod (gaussianReal 0 1)).map f_obs) :=
    fun _ ↦ by
      change SigmaFinite (olsLinearModelObsLaw μ_U S_U μ₀ β σ)
      infer_instance
  have hPn_eq : (Measure.pi fun _ : Fin (m + 1) ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) =
      (Measure.pi fun _ : Fin (m + 1) ↦
        (multivariateGaussian μ_U S_U).prod (gaussianReal 0 1)).map (fun z i ↦ f_obs (z i)) := by
    dsimp only [olsLinearModelObsLaw]
    exact (Measure.pi_map_pi fun _ ↦ hf_obs.aemeasurable).symm
  let μ_E : Measure (EuclideanSpace ℝ (Fin m)) :=
    multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)
  let H_E : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ (helmertMat m).toEuclideanLin (WithLp.toLp 2 x)
  have hHE_meas : Measurable H_E :=
    ((helmertMat m).toEuclideanLin.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable
  have hHE_law : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map H_E = μ_E := by
    have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin (m + 1)))
    have h2 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin (m + 1))) Matrix.PosSemidef.one (helmertMat m) 0
    rw [Matrix.mul_one, helmertMat_mul_transpose, map_zero, add_zero] at h2
    simp only [PiLp.zero_apply] at h1
    have hHE_comp : H_E = (fun x ↦ (helmertMat m).toEuclideanLin x + 0) ∘ WithLp.toLp 2 := by
      ext x r
      simp [H_E]
    have hHm : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (helmertMat m).toEuclideanLin x + 0) :=
      ((helmertMat m).toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const).measurable
    rw [hHE_comp, ← Measure.map_map hHm (PiLp.continuous_toLp 2 _).measurable, ← h1, h2]
  let Ψ : (Fin (m + 1) → EuclideanSpace ℝ (Fin (k + 1)) × ℝ) →
      (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) :=
    (fun p ↦ (p.1, (olsNoiseZ p.1 p.2, olsNoiseS p.1 p.2))) ∘
      Prod.map helmertTransformDesign H_E ∘
      (MeasurableEquiv.arrowProdEquivProdArrow
        (EuclideanSpace ℝ (Fin (k + 1))) ℝ (Fin (m + 1)))
  have hΨ_meas : Measurable Ψ :=
    (measurable_fst.prodMk measurable_olsNoiseZS).comp
      ((measurable_helmertTransformDesign.prodMap hHE_meas).comp
        (MeasurableEquiv.arrowProdEquivProdArrow
          (EuclideanSpace ℝ (Fin (k + 1))) ℝ (Fin (m + 1))).measurable)
  have hΨ_law :
      (Measure.pi fun _ : Fin (m + 1) ↦
        (multivariateGaussian μ_U S_U).prod (gaussianReal 0 1)).map Ψ =
      μ_V.prod μ_ZS := by
    have hsplit := (measurePreserving_arrowProdEquivProdArrow
      (EuclideanSpace ℝ (Fin (k + 1))) ℝ (Fin (m + 1))
      (fun _ ↦ multivariateGaussian μ_U S_U) (fun _ ↦ gaussianReal 0 1)).map_eq
    let eArrow := MeasurableEquiv.arrowProdEquivProdArrow
      (EuclideanSpace ℝ (Fin (k + 1))) ℝ (Fin (m + 1))
    dsimp only [Ψ]
    rw [← Measure.map_map (measurable_fst.prodMk measurable_olsNoiseZS)
      ((measurable_helmertTransformDesign.prodMap hHE_meas).comp eArrow.measurable),
      ← Measure.map_map (measurable_helmertTransformDesign.prodMap hHE_meas) eArrow.measurable,
      hsplit, ← Measure.map_prod_map _ _ measurable_helmertTransformDesign hHE_meas,
      helmertTransformDesign_map_pi_multivariateGaussian, hHE_law,
      olsNoise_joint_law hkm hS]
  have hpt : ∀ z : Fin (m + 1) → EuclideanSpace ℝ (Fin (k + 1)) × ℝ,
      olsFiniteTTest α (fun i ↦ f_obs (z i)) =
        olsReducedIndicator α (β 0) σ ν (Ψ z) := fun z ↦ by
    let U : Fin (m + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦ (z i).1
    let η : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ (z i).2)
    let V : Fin m → EuclideanSpace ℝ (Fin (k + 1)) := helmertTransformDesign U
    let E : EuclideanSpace ℝ (Fin m) := (helmertMat m).toEuclideanLin η
    let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (TauCeti.Probability.wishartGram V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    have hG_eq : olsGram U = G := (helmert_wishartGram_eq_olsGram U).symm
    have hkn : k + 2 < m + 1 := by omega
    let Xz : Fin (m + 1) → ℝ := fun i ↦ μ₀ + ⟪β, U i⟫_ℝ + σ * η i
    let b0 : ℝ := β 0
    change (by classical exact
        if k + 2 < m + 1 ∧ 0 < (olsGram U).det then
          if olsStudentTQuantile ν α * Real.sqrt (((olsGram U)⁻¹) 0 0) *
              ‖olsResidVec U Xz‖ / Real.sqrt ν ≤ |olsBetaHat U Xz 0| then (1 : ℝ) else 0
        else 0) =
      (by classical exact
        if 0 < G.det then
          if olsStudentTQuantile ν α * Real.sqrt ((G⁻¹) 0 0) *
              (|σ| * Real.sqrt (olsNoiseS V E)) / Real.sqrt ν ≤
              |b0 + σ * Real.sqrt ((G⁻¹) 0 0) * olsNoiseZ V E| then (1 : ℝ) else 0
        else 0)
    rw [hG_eq]
    by_cases hG_det : 0 < G.det
    · rw [ite_eq_left ⟨hkn, hG_det⟩, ite_eq_left hG_det]
      obtain ⟨hBeta, hResid⟩ := helmert_linear_model_betaHat_and_residNorm U η μ₀ σ β hG_det
      have hG_psd : G.PosSemidef := TauCeti.Probability.posSemidef_coe_wishartGram V
      have hG_pd : G.PosDef := hG_psd.posDef_iff_det_ne_zero.mpr hG_det.ne'
      have hs0_pos : 0 < (G⁻¹) 0 0 := hG_pd.inv.diag_pos
      have hBeta0 : olsBetaHat U Xz 0 = b0 + σ * Real.sqrt ((G⁻¹) 0 0) * olsNoiseZ V E := by
        have h0 := congrArg (fun b : EuclideanSpace ℝ (Fin (k + 1)) ↦ b 0) hBeta
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        change olsBetaHat U Xz 0 = b0 + σ * ((G⁻¹).toEuclideanLin _) 0 at h0
        rw [h0]
        dsimp only [olsNoiseZ]
        rw [ite_eq_left hG_det, ← mul_assoc _ (Real.sqrt ((G⁻¹) 0 0))⁻¹,
          mul_assoc σ (Real.sqrt ((G⁻¹) 0 0)),
          mul_inv_cancel₀ (Real.sqrt_pos.2 hs0_pos).ne', mul_one]
      have hResid' : ‖olsResidVec U Xz‖ = |σ| * Real.sqrt (olsNoiseS V E) := by
        change ‖olsResidVec U Xz‖ = _ at hResid
        rw [hResid]
        dsimp only [olsNoiseS]
        rw [ite_eq_left hG_det, Real.sqrt_sq (norm_nonneg _)]
      rw [hBeta0, hResid']
    · rw [ite_eq_right (fun h ↦ hG_det h.2), ite_eq_right hG_det]
  have hm_f : Measurable (fun (z : Fin (m + 1) → EuclideanSpace ℝ (Fin (k + 1)) × ℝ) i ↦
      f_obs (z i)) :=
    Measurable.of_eval fun i ↦ hf_obs.comp (measurable_pi_apply i)
  have htest_meas := ((isTestFunction_iff _).1
    (isTestFunction_olsFiniteTTest (n := m + 1) (k := k) α)).1
  rw [hPn_eq, integral_map hm_f.aemeasurable htest_meas.aestronglyMeasurable,
    ← hΨ_law, integral_map hΨ_meas.aemeasurable
      (measurable_olsReducedIndicator α (β 0) σ ν).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- **Exact finite-sample null level of the OLS $t$-test** (`article.tex:655–660, 2872`):
under $n$ i.i.d. Gaussian linear-model draws
$X_i = \mu_0 + \langle \beta, U_i \rangle + \sigma \eta_i$ with $\beta_0 = 0$, $\sigma > 0$,
$S_U \succ 0$, and $k + 2 < n$, the rejection probability of `olsFiniteTTest α` equals $\alpha$
identically for every $\alpha \in (0, 1)$. -/
theorem olsFiniteTTest_null_exact {n k : ℕ} (hkn : k + 2 < n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (μ_U : EuclideanSpace ℝ (Fin (k + 1)))
    {S_U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S_U.PosDef)
    (μ₀ : ℝ) {β : EuclideanSpace ℝ (Fin (k + 1))} (hβ0 : β 0 = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ ω, olsFiniteTTest α ω
      ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) = α := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k + 1 < m := by omega
  rw [olsFiniteTTest_integral_eq_reduced hkm α μ_U hS μ₀ β σ, hβ0]
  let d : ℕ := m - (k + 1)
  let ν : ℝ := ((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1
  have hd_eq : (d : ℝ) = ν := by
    dsimp only [d, ν]
    have hle : k + 1 ≤ m := hkm.le
    push_cast [hle]
    ring
  have hν_pos : 0 < ν := by
    rw [← hd_eq]
    exact Nat.cast_pos.2 (by dsimp only [d]; omega)
  let μ_V : Measure (Fin m → EuclideanSpace ℝ (Fin (k + 1))) :=
    Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U
  let μ_ZS : Measure (ℝ × ℝ) :=
    (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure (d : ℝ))
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  have : IsProbabilityMeasure μ_ZS := by dsimp only [μ_ZS]; infer_instance
  have hae_S : ∀ᵐ zs : ℝ × ℝ ∂μ_ZS, 0 < zs.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_chiSquaredMeasure (hd_eq.symm ▸ hν_pos))
  have hae_prod : ∀ᵐ w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ∂(μ_V.prod μ_ZS),
      (TauCeti.Probability.wishartGram w.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).PosDef ∧
      0 < w.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_posDef_wishartGram_pi hkm.le hS)).and
      (Measure.quasiMeasurePreserving_snd.ae hae_S)
  let T : ℝ × ℝ → ℝ := fun zs ↦ zs.1 / Real.sqrt (zs.2 / ν)
  let R : Set ((Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ)) :=
    Set.univ ×ˢ {zs : ℝ × ℝ | olsStudentTQuantile ν α ≤ |T zs|}
  have hR_meas : MeasurableSet R :=
    MeasurableSet.univ.prod (measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          (measurable_snd.div_const ν)))))
  have hae_ind : olsReducedIndicator (m := m) (k := k) α 0 σ ν =ᵐ[μ_V.prod μ_ZS]
      R.indicator (1 : ((Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ)) → ℝ) := by
    filter_upwards [hae_prod] with w ⟨hG, hs_pos⟩
    have hG_det : 0 < (TauCeti.Probability.wishartGram w.1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det := hG.det_pos
    have hs0_pos : 0 < ((TauCeti.Probability.wishartGram w.1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0 := hG.inv.diag_pos
    let c : ℝ := σ * Real.sqrt (((TauCeti.Probability.wishartGram w.1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0)
    have hc_pos : 0 < c := mul_pos hσ (Real.sqrt_pos.2 hs0_pos)
    have hdenom_pos : 0 < Real.sqrt (w.2.2 / ν) := Real.sqrt_pos.2 (div_pos hs_pos hν_pos)
    have hiff :
        olsStudentTQuantile ν α *
            Real.sqrt (((TauCeti.Probability.wishartGram w.1 :
              Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0) *
            (|σ| * Real.sqrt w.2.2) / Real.sqrt ν ≤
          |0 + σ * Real.sqrt (((TauCeti.Probability.wishartGram w.1 :
              Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0) * w.2.1| ↔
        olsStudentTQuantile ν α ≤ |w.2.1 / Real.sqrt (w.2.2 / ν)| := by
      rw [zero_add, abs_of_pos hσ,
        show σ * Real.sqrt (((TauCeti.Probability.wishartGram w.1 :
            Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0) * w.2.1 = c * w.2.1 from rfl,
        abs_mul, abs_of_pos hc_pos,
        show olsStudentTQuantile ν α *
            Real.sqrt (((TauCeti.Probability.wishartGram w.1 :
              Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0) *
            (σ * Real.sqrt w.2.2) / Real.sqrt ν =
          c * (olsStudentTQuantile ν α * Real.sqrt (w.2.2 / ν)) by
          rw [Real.sqrt_div hs_pos.le]; dsimp only [c]; ring,
        mul_le_mul_iff_right₀ hc_pos, abs_div, abs_of_pos hdenom_pos,
        le_div_iff₀ hdenom_pos]
    dsimp only [olsReducedIndicator]
    rw [ite_eq_left hG_det]
    by_cases hcond : olsStudentTQuantile ν α ≤ |w.2.1 / Real.sqrt (w.2.2 / ν)|
    · have hwR : w ∈ R := ⟨Set.mem_univ w.1, hcond⟩
      rw [ite_eq_left (hiff.2 hcond), Set.indicator_of_mem hwR, Pi.one_apply]
    · have hwR : w ∉ R := fun h ↦ hcond h.2
      rw [ite_eq_right (fun h ↦ hcond (hiff.1 h)), Set.indicator_of_notMem hwR]
  rw [integral_congr_ae hae_ind, integral_indicator_one hR_meas,
    Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
  have hT_law : μ_ZS.map T = TauCeti.Probability.studentTMeasure ν := by
    dsimp only [μ_ZS, T]
    rw [hd_eq]
    exact TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hν_pos
  have hT_meas : Measurable T :=
    measurable_fst.div (Real.continuous_sqrt.measurable.comp (measurable_snd.div_const ν))
  have hpre : {zs : ℝ × ℝ | olsStudentTQuantile ν α ≤ |T zs|} =
      T ⁻¹' {t : ℝ | olsStudentTQuantile ν α ≤ |t|} := rfl
  rw [hpre, ← map_measureReal_apply hT_meas
    (measurableSet_le measurable_const continuous_abs.measurable), hT_law]
  exact studentTMeasure_real_abs_ge_quantile hν_pos hα

/-- **Quantitative finite-sample Type II error bound for the OLS $t$-test**
(`article.tex:655–660, 2875–2888`): under $n$ i.i.d. Gaussian linear-model draws
$X_i = \mu_0 + \langle \beta, U_i \rangle + \sigma \eta_i$ with $\beta_0 \ne 0$, $\sigma > 0$,
$S_U \succ 0$, and $k + 4 < n$ (so $\nu = n - (1 + k) - 1 \ge 3$),
$$0 \le 1 - \mathbb{E}[\psi_n^{\mathrm{OLS}}] \le
  \frac{2 \sigma^2 (1 + 6 / \alpha) (S_U^{-1})_{0,0}}{\beta_0^2 (\nu - 1)}.$$ -/
theorem olsFiniteTTest_alt_error_le {n k : ℕ} (hkn : k + 4 < n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (μ_U : EuclideanSpace ℝ (Fin (k + 1)))
    {S_U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S_U.PosDef)
    (μ₀ : ℝ) {β : EuclideanSpace ℝ (Fin (k + 1))} (hβ0 : β 0 ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    let ν : ℝ := (n : ℝ) - ((k + 1 : ℕ) : ℝ) - 1
    0 ≤ 1 - ∫ ω, olsFiniteTTest α ω
        ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) ∧
    1 - ∫ ω, olsFiniteTTest α ω
        ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) ≤
      2 * σ ^ 2 * (1 + 6 / α) * ((S_U⁻¹) 0 0) / ((β 0) ^ 2 * (ν - 1)) := by
  intro ν
  have htest := (isTestFunction_iff _).1 (isTestFunction_olsFiniteTTest (n := n) (k := k) α)
  have hnonneg : 0 ≤ 1 - ∫ ω, olsFiniteTTest α ω
      ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) := by
    have hle1 : ∫ ω, olsFiniteTTest α ω
        ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) ≤ 1 := by
      calc ∫ ω, olsFiniteTTest α ω
            ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ)
          ≤ ∫ _, (1 : ℝ)
            ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) :=
            integral_mono
              (Integrable.of_mem_Icc 0 1 htest.1.aemeasurable
                (Filter.Eventually.of_forall htest.2))
              (integrable_const 1) fun ω ↦ (htest.2 ω).2
        _ = 1 := by simp
    linarith
  refine ⟨hnonneg, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k + 1 < m := by omega
  rw [olsFiniteTTest_integral_eq_reduced hkm α μ_U hS μ₀ β σ]
  let d : ℕ := m - (k + 1)
  have hd_eq : (d : ℝ) = ν := by
    dsimp only [d, ν]
    have hle : k + 1 ≤ m := hkm.le
    push_cast [hle]
    ring
  have hν3 : 3 ≤ ν := by
    rw [← hd_eq]
    exact_mod_cast (show 3 ≤ d by dsimp only [d]; omega)
  have hν_pos : 0 < ν := by linarith
  let μ_V : Measure (Fin m → EuclideanSpace ℝ (Fin (k + 1))) :=
    Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U
  let μ_ZS : Measure (ℝ × ℝ) :=
    (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure (d : ℝ))
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  have : IsProbabilityMeasure μ_ZS := by dsimp only [μ_ZS]; infer_instance
  let q := olsStudentTQuantile ν α
  let entry00 : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) → ℝ :=
    fun B ↦ (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) 0 0
  let fV : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) → ℝ :=
    fun v ↦ entry00 (TauCeti.symmetricInv (TauCeti.Probability.wishartGram v))
  let gZS : ℝ × ℝ → ℝ := fun zs ↦ zs.1 ^ 2 + q ^ 2 * (|zs.2| / ν)
  have hindep_V : iIndepFun (fun (r : Fin m) (v : Fin m → EuclideanSpace ℝ (Fin (k + 1))) ↦ v r)
      μ_V := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_Vr : ∀ r : Fin m,
      HasLaw (fun v : Fin m → EuclideanSpace ℝ (Fin (k + 1)) ↦ v r)
        (multivariateGaussian 0 S_U) μ_V := fun r ↦
    ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
  have hGram_ns : HasLaw TauCeti.Probability.wishartGram
      (TauCeti.Probability.nonsingularWishartMeasure (m : ℝ) S_U) μ_V :=
    TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
      hS hkm.le hlaw_Vr hindep_V
  have hS_inv_inv : (S_U⁻¹)⁻¹ = S_U :=
    Matrix.nonsing_inv_nonsing_inv _ hS.det_pos.ne'.isUnit
  have hentry_meas : Measurable entry00 := selfAdjoint.measurable_coe_apply 0 0
  have hfV_meas : Measurable fV :=
    hentry_meas.comp (TauCeti.measurable_symmetricInv.comp continuous_wishartGram.measurable)
  let a_ig : ℝ := ((m : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / 2
  let r_ig : ℝ := ((S_U⁻¹) 0 0) / 2
  have ha_ig_eq : a_ig = (ν + 1) / 2 := by
    dsimp only [a_ig, ν]
    push_cast
    ring
  have ha_ig_gt1 : 1 < a_ig := by rw [ha_ig_eq]; linarith
  have hr_ig_pos : 0 < r_ig := div_pos hS.inv.diag_pos two_pos
  have hfV_law : μ_V.map fV = TauCeti.Probability.inverseGammaMeasure a_ig r_ig := by
    have hcomp : fV = (entry00 ∘ TauCeti.symmetricInv) ∘ TauCeti.Probability.wishartGram := rfl
    rw [hcomp, ← Measure.map_map (hentry_meas.comp TauCeti.measurable_symmetricInv)
      continuous_wishartGram.measurable, hGram_ns.map_eq, ← hS_inv_inv,
      ← Measure.map_map hentry_meas TauCeti.measurable_symmetricInv,
      ← TauCeti.Probability.inverseWishartMeasure_def]
    exact TauCeti.Probability.map_coe_apply_inverseWishartMeasure hS.inv 0
  have hfV_int : Integrable fV μ_V := by
    have hid := (TauCeti.Probability.integrable_id_inverseGammaMeasure_iff
      (lt_trans zero_lt_one ha_ig_gt1) hr_ig_pos).2 ha_ig_gt1
    rwa [← hfV_law, integrable_map_measure aestronglyMeasurable_id hfV_meas.aemeasurable] at hid
  have hfV_mean : ∫ v, fV v ∂μ_V = ((S_U⁻¹) 0 0) / (ν - 1) := by
    have hid := TauCeti.Probability.integral_id_inverseGammaMeasure hr_ig_pos ha_ig_gt1
    change ∫ x : ℝ, id x ∂_ = _ at hid
    rw [← hfV_law, integral_map hfV_meas.aemeasurable aestronglyMeasurable_id] at hid
    dsimp only [id_eq] at hid
    rw [hid, ha_ig_eq]
    dsimp only [r_ig]
    have hν1 : (ν + 1) / 2 - 1 = (ν - 1) / 2 := by ring
    rw [hν1]
    field_simp [(by linarith : ν - 1 ≠ 0)]
  have hchi1_int : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure 1) := by
    have h := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
      (k := (1 : ℝ)) zero_lt_one (1 : ℝ)).2 (by norm_num)
    simpa only [Real.rpow_one] using h
  have hz_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    have h : Integrable (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1) := hchi1_int
    rw [← TauCeti.Probability.gaussianReal_map_sq,
      integrable_map_measure aestronglyMeasurable_id
        (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable] at h
    exact h
  have hz_sq_mean : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := TauCeti.Probability.integral_id_chiSquaredMeasure (k := 1) zero_le_one
    change ∫ x : ℝ, id x ∂_ = 1 at h
    rw [← TauCeti.Probability.gaussianReal_map_sq,
      integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable
        aestronglyMeasurable_id] at h
    exact h
  have hd_pos : 0 < (d : ℝ) := hd_eq.symm ▸ hν_pos
  have hs_pos_ae : ∀ᵐ s : ℝ ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)), 0 < s :=
    TauCeti.Probability.ae_pos_chiSquaredMeasure hd_pos
  have hs_int : Integrable (fun s : ℝ ↦ |s| / ν)
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
    have h := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos (1 : ℝ)).2
      (by linarith)
    have hid : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
      simpa only [Real.rpow_one] using h
    exact hid.norm.div_const ν
  have hs_mean : ∫ s : ℝ, |s| / ν ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)) = 1 := by
    have hae_eq : (fun s : ℝ ↦ |s| / ν) =ᵐ[TauCeti.Probability.chiSquaredMeasure (d : ℝ)]
        fun s ↦ s / ν := by
      filter_upwards [hs_pos_ae] with s hs using by rw [abs_of_pos hs]
    rw [integral_congr_ae hae_eq, integral_div,
      TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d), hd_eq,
      div_self hν_pos.ne']
  have hgZS_int : Integrable gZS μ_ZS := by
    dsimp only [gZS, μ_ZS]
    exact (hz_sq_int.comp_fst _).add ((hs_int.comp_snd _).const_mul (q ^ 2))
  have hgZS_mean : ∫ zs, gZS zs ∂μ_ZS = 1 + q ^ 2 := by
    dsimp only [gZS]
    rw [integral_add (hz_sq_int.comp_fst _) ((hs_int.comp_snd _).const_mul (q ^ 2)),
      integral_const_mul]
    have h1 : (∫ zs : ℝ × ℝ, zs.1 ^ 2 ∂μ_ZS) = ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) := by
      simpa [μ_ZS, mul_one] using integral_prod_mul (μ := gaussianReal 0 1)
        (ν := TauCeti.Probability.chiSquaredMeasure (d : ℝ)) (fun z ↦ z ^ 2) (fun _ ↦ (1 : ℝ))
    have h2 : (∫ zs : ℝ × ℝ, |zs.2| / ν ∂μ_ZS) =
        ∫ s : ℝ, |s| / ν ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
      simpa [μ_ZS, one_mul] using integral_prod_mul (μ := gaussianReal 0 1)
        (ν := TauCeti.Probability.chiSquaredMeasure (d : ℝ)) (fun _ ↦ (1 : ℝ)) (fun s ↦ |s| / ν)
    rw [h1, h2, hz_sq_mean, hs_mean, mul_one]
  let Φ : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) → ℝ :=
    fun w ↦ (2 * σ ^ 2 / (β 0) ^ 2) * (fV w.1 * gZS w.2)
  have hprod_int : Integrable (fun w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ↦
      fV w.1 * gZS w.2) (μ_V.prod μ_ZS) := by
    have hgZS_meas : Measurable gZS := by dsimp only [gZS]; fun_prop
    have hm : AEStronglyMeasurable
        (fun w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ↦ fV w.1 * gZS w.2)
        (μ_V.prod μ_ZS) :=
      ((hfV_meas.comp measurable_fst).mul (hgZS_meas.comp measurable_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨Filter.Eventually.of_forall fun v ↦ hgZS_int.const_mul (fV v), ?_⟩
    have hnorm : (fun v ↦ ∫ zs, ‖fV v * gZS zs‖ ∂μ_ZS) =
        fun v ↦ ‖fV v‖ * ∫ zs, ‖gZS zs‖ ∂μ_ZS := by
      ext v
      simp_rw [norm_mul, integral_const_mul]
    rw [hnorm]
    exact hfV_int.norm.mul_const _
  have hΦ_int : Integrable Φ (μ_V.prod μ_ZS) := hprod_int.const_mul _
  have hae_prod : ∀ᵐ w : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) ∂(μ_V.prod μ_ZS),
      (TauCeti.Probability.wishartGram w.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).PosDef ∧
      0 < w.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_posDef_wishartGram_pi hkm.le hS)).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hs_pos_ae))
  have hβ_sq_pos : 0 < (β 0) ^ 2 := sq_pos_of_ne_zero hβ0
  have hae_dom : (fun w ↦ 1 - olsReducedIndicator α (β 0) σ ν w) ≤ᵐ[μ_V.prod μ_ZS] Φ := by
    filter_upwards [hae_prod] with w ⟨hG, hs_pos⟩
    have hG_det : 0 < (TauCeti.Probability.wishartGram w.1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det := hG.det_pos
    let s₀ := ((TauCeti.Probability.wishartGram w.1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹) 0 0
    have hs0_eq : fV w.1 = s₀ := by
      dsimp only [fV, entry00]
      rw [TauCeti.coe_symmetricInv]
    have hs0_pos : 0 < fV w.1 := by rw [hs0_eq]; exact hG.inv.diag_pos
    have hg_nonneg : 0 ≤ gZS w.2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (div_nonneg (abs_nonneg _) hν_pos.le))
    have hΦ_nonneg : 0 ≤ Φ w :=
      mul_nonneg (div_nonneg (by positivity) hβ_sq_pos.le) (mul_nonneg hs0_pos.le hg_nonneg)
    dsimp only [olsReducedIndicator]
    rw [ite_eq_left hG_det]
    split_ifs with hrej
    · rw [sub_self]
      exact hΦ_nonneg
    · rw [sub_zero]
      push Not at hrej
      have htri : |β 0| - σ * Real.sqrt s₀ * |w.2.1| ≤ |β 0 + σ * Real.sqrt s₀ * w.2.1| := by
        have h1 := abs_sub_abs_le_abs_sub (β 0) (-(σ * Real.sqrt s₀ * w.2.1))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos hσ,
          abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        exact h1
      have hlt : |β 0| ≤ σ * Real.sqrt s₀ * (|w.2.1| + q * Real.sqrt (w.2.2 / ν)) := by
        have hrej' : |β 0 + σ * Real.sqrt s₀ * w.2.1| <
            σ * Real.sqrt s₀ * (q * Real.sqrt (w.2.2 / ν)) := by
          calc |β 0 + σ * Real.sqrt s₀ * w.2.1|
              < q * Real.sqrt s₀ * (|σ| * Real.sqrt w.2.2) / Real.sqrt ν := hrej
            _ = σ * Real.sqrt s₀ * (q * Real.sqrt (w.2.2 / ν)) := by
                rw [abs_of_pos hσ, Real.sqrt_div hs_pos.le]
                ring
        linarith
      have hsq1 : (β 0) ^ 2 ≤
          (σ * Real.sqrt s₀ * (|w.2.1| + q * Real.sqrt (w.2.2 / ν))) ^ 2 := by
        rw [← sq_abs (β 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlt 2
      have h2ab : (|w.2.1| + q * Real.sqrt (w.2.2 / ν)) ^ 2 ≤ 2 * gZS w.2 := by
        dsimp only [gZS]
        have h_diff : 0 ≤ (|w.2.1| - q * Real.sqrt (w.2.2 / ν)) ^ 2 := sq_nonneg _
        have h_sq_s : (Real.sqrt (w.2.2 / ν)) ^ 2 = |w.2.2| / ν := by
          rw [Real.sq_sqrt (div_pos hs_pos hν_pos).le, abs_of_pos hs_pos]
        have h_sq_z : |w.2.1| ^ 2 = w.2.1 ^ 2 := sq_abs _
        nlinarith [h_diff, h_sq_s, h_sq_z]
      have hsq2 : (β 0) ^ 2 ≤ 2 * σ ^ 2 * fV w.1 * gZS w.2 := by
        calc (β 0) ^ 2
            ≤ σ ^ 2 * (Real.sqrt s₀) ^ 2 * (|w.2.1| + q * Real.sqrt (w.2.2 / ν)) ^ 2 := by
              nlinarith [hsq1]
          _ = σ ^ 2 * fV w.1 * (|w.2.1| + q * Real.sqrt (w.2.2 / ν)) ^ 2 := by
              rw [← hs0_eq, Real.sq_sqrt hs0_pos.le]
          _ ≤ σ ^ 2 * fV w.1 * (2 * gZS w.2) :=
              mul_le_mul_of_nonneg_left h2ab (mul_nonneg (sq_nonneg _) hs0_pos.le)
          _ = 2 * σ ^ 2 * fV w.1 * gZS w.2 := by ring
      dsimp only [Φ]
      rw [div_mul_eq_mul_div, one_le_div hβ_sq_pos]
      simpa only [mul_assoc] using hsq2
  have hred_int : Integrable (olsReducedIndicator (m := m) (k := k) α (β 0) σ ν)
      (μ_V.prod μ_ZS) := by
    refine Integrable.of_mem_Icc 0 1
      (measurable_olsReducedIndicator α (β 0) σ ν).aemeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [olsReducedIndicator]
    split_ifs <;> constructor <;> norm_num
  have h1_sub_eq : 1 - ∫ w, olsReducedIndicator α (β 0) σ ν w ∂(μ_V.prod μ_ZS) =
      ∫ w, (1 - olsReducedIndicator α (β 0) σ ν w) ∂(μ_V.prod μ_ZS) := by
    rw [integral_sub (integrable_const 1) hred_int, integral_const]
    simp
  rw [h1_sub_eq]
  have h_int_le := integral_mono_ae ((integrable_const 1).sub hred_int) hΦ_int hae_dom
  have hΦ_mean : ∫ w, Φ w ∂(μ_V.prod μ_ZS) =
      (2 * σ ^ 2 / (β 0) ^ 2) * ((((S_U⁻¹) 0 0) / (ν - 1)) * (1 + q ^ 2)) := by
    dsimp only [Φ]
    rw [integral_const_mul, integral_prod_mul, hfV_mean, hgZS_mean]
  have hq_le : q ^ 2 ≤ 6 / α := olsStudentTQuantile_sq_le hν3 hα
  calc ∫ w, (1 - olsReducedIndicator α (β 0) σ ν w) ∂(μ_V.prod μ_ZS)
      ≤ ∫ w, Φ w ∂(μ_V.prod μ_ZS) := h_int_le
    _ = (2 * σ ^ 2 / (β 0) ^ 2) * ((((S_U⁻¹) 0 0) / (ν - 1)) * (1 + q ^ 2)) := hΦ_mean
    _ ≤ (2 * σ ^ 2 / (β 0) ^ 2) * ((((S_U⁻¹) 0 0) / (ν - 1)) * (1 + 6 / α)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg hS.inv.diag_pos.le (by linarith))
    _ = 2 * σ ^ 2 * (1 + 6 / α) * ((S_U⁻¹) 0 0) / ((β 0) ^ 2 * (ν - 1)) := by
        field_simp [hβ_sq_pos.ne', (by linarith : ν - 1 ≠ 0), hα.1.ne']

/-! ## 2. Schur-Complement Linear-Model Decomposition of `multivariateGaussian` -/

lemma posDef_submatrix_succ {p : ℕ}
    {S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hS : S.PosDef) :
    (S.submatrix Fin.succ Fin.succ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hS ⊢
  refine ⟨hS.1.submatrix Fin.succ, fun x hx ↦ ?_⟩
  let y : Fin (p + 1) → ℝ := fun u ↦ Fin.cases 0 x u
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    ext j
    have hj := congrFun hy0 j.succ
    simpa [y] using hj
  have hquad : star x ⬝ᵥ (S.submatrix Fin.succ Fin.succ) *ᵥ x = star y ⬝ᵥ S *ᵥ y := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    symm
    rw [Fin.sum_univ_succ]
    simp only [y, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l₁ _ ↦ congrArg (x l₁ * ·) ?_
    rw [Fin.sum_univ_succ]
    simp
  rw [hquad]
  exact hS.2 hy_ne

lemma schur_residual_var_pos {p : ℕ}
    {S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hS : S.PosDef) :
    let S_U : Matrix (Fin p) (Fin p) ℝ := S.submatrix Fin.succ Fin.succ
    let c : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ S 0 l.succ)
    let β : EuclideanSpace ℝ (Fin p) := ((S_U)⁻¹).toEuclideanLin c
    0 < S 0 0 - ⟪c, β⟫_ℝ := by
  intro S_U c β
  have hSU : S_U.PosDef := posDef_submatrix_succ hS
  let w : Fin (p + 1) → ℝ := fun u ↦ Fin.cases 1 (fun l ↦ -β l) u
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    simp [w] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hS).2 hw_ne
  simp only [star_trivial] at hpos
  have hSU_β : S_U *ᵥ β.ofLp = c.ofLp := by
    change S_U *ᵥ (S_U⁻¹ *ᵥ c.ofLp) = c.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSU.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hquad : w ⬝ᵥ S *ᵥ w = S 0 0 - ⟪c, β⟫_ℝ := by
    have hS_symm : Sᵀ = S := hS.isHermitian
    have hsym0 : ∀ l : Fin p, S l.succ 0 = c l := fun l ↦ by
      have := congrArg (fun A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ ↦ A l.succ 0) hS_symm
      simpa [Matrix.transpose_apply, c] using this.symm
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ, one_mul, Matrix.mulVec, dotProduct]
    simp_rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_one, mul_neg]
    have htail : ∑ l : Fin p, -β l * (S l.succ 0 + ∑ l' : Fin p, -(S l.succ l'.succ * β l')) =
        0 := by
      have h1 : ∀ l : Fin p, ∑ l' : Fin p, -(S l.succ l'.succ * β l') = -((S_U *ᵥ β.ofLp) l) :=
        fun l ↦ by simp [S_U, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      simp_rw [h1, hSU_β, hsym0]
      simp
    rw [htail, add_zero, Finset.sum_neg_distrib]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, c]
    rw [sub_eq_add_neg]
    congr 2
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rwa [hquad] at hpos

lemma olsLinearModelObsLaw_eq_map_multivariateGaussian {p : ℕ}
    (m : EuclideanSpace ℝ (Fin (p + 1)))
    {S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hS : S.PosDef) :
    let μ_U : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ m l.succ)
    let S_U : Matrix (Fin p) (Fin p) ℝ := S.submatrix Fin.succ Fin.succ
    let c : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ S 0 l.succ)
    let β : EuclideanSpace ℝ (Fin p) := ((S_U)⁻¹).toEuclideanLin c
    let σ : ℝ := Real.sqrt (S 0 0 - ⟪c, β⟫_ℝ)
    let μ₀ : ℝ := m 0 - ⟪β, μ_U⟫_ℝ
    (multivariateGaussian m S).map
        (fun w : EuclideanSpace ℝ (Fin (p + 1)) ↦
          (w 0, WithLp.toLp 2 (fun l : Fin p ↦ w l.succ))) =
      olsLinearModelObsLaw μ_U S_U μ₀ β σ := by
  intro μ_U S_U c β σ μ₀
  have hSU : S_U.PosDef := posDef_submatrix_succ hS
  have hvar_pos : 0 < S 0 0 - ⟪c, β⟫_ℝ := schur_residual_var_pos hS
  let unpack : EuclideanSpace ℝ (Fin (p + 1)) → ℝ × EuclideanSpace ℝ (Fin p) :=
    fun w ↦ (w 0, WithLp.toLp 2 (fun l : Fin p ↦ w l.succ))
  let pack : ℝ × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun q ↦ WithLp.toLp 2 (fun u : Fin (p + 1) ↦ Fin.cases q.1 (fun l ↦ q.2 l) u)
  have hunpack_meas : Measurable unpack := by unfold unpack; fun_prop
  have hpack_meas : Measurable pack := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (p + 1) ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun u ↦ ?_)
    refine Fin.cases ?_ (fun l ↦ ?_) u
    · dsimp only [Fin.cases_zero]
      exact measurable_fst
    · dsimp only [Fin.cases_succ]
      exact ((continuous_apply l).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))).measurable.comp measurable_snd
  have hunpack_pack : unpack ∘ pack = id := by
    ext q : 1
    rcases q with ⟨x, u⟩
    refine Prod.ext ?_ ?_
    · simp [unpack, pack]
    · ext l; simp [unpack, pack]
  suffices hpack_law : (olsLinearModelObsLaw μ_U S_U μ₀ β σ).map pack = multivariateGaussian m S by
    rw [← hpack_law, Measure.map_map hunpack_meas hpack_meas, hunpack_pack, Measure.map_id]
  let R_sqrt : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S_U
  have hRR : R_sqrt * R_sqrtᵀ = S_U := hSU.posSemidef.sqrt_mul_transpose_sqrt
  have hSU_β : S_U *ᵥ β.ofLp = c.ofLp := by
    change S_U *ᵥ (S_U⁻¹ *ᵥ c.ofLp) = c.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSU.det_pos.ne'.isUnit, Matrix.one_mulVec]
  let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of (fun u v ↦
      Fin.cases
        (Fin.cases σ (fun l' ↦ ∑ l : Fin p, β l * R_sqrt l l') v)
        (fun l ↦ Fin.cases 0 (fun l' ↦ R_sqrt l l') v) u)
  have hBBT : B * Bᵀ = S := by
    have hS_symm : Sᵀ = S := hS.isHermitian
    ext u₁ u₂
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun l₁ ↦ ?_) u₁ <;> refine Fin.cases ?_ (fun l₂ ↦ ?_) u₂
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ]
      have h1 : σ * σ = S 0 0 - ⟪c, β⟫_ℝ := by
        dsimp only [σ]
        rw [← sq, Real.sq_sqrt hvar_pos.le]
      have h2 : ∑ j : Fin p, (∑ l : Fin p, β l * R_sqrt l j) * (∑ l' : Fin p, β l' * R_sqrt l' j) =
          ⟪c, β⟫_ℝ := by
        calc ∑ j : Fin p, (∑ l : Fin p, β l * R_sqrt l j) * (∑ l' : Fin p, β l' * R_sqrt l' j)
            = ∑ l : Fin p, β l * ∑ l' : Fin p, (∑ j : Fin p, R_sqrt l j * R_sqrt l' j) * β l' := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l' _ ↦ ?_
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ l : Fin p, β l * (S_U *ᵥ β.ofLp) l := by
              refine Finset.sum_congr rfl fun l _ ↦ congrArg (β l * ·) ?_
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun l' _ ↦ congrArg (· * β l') ?_
              have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M l l') hRR
              simpa [Matrix.mul_apply] using hij
          _ = ⟪c, β⟫_ℝ := by
              simp_rw [hSU_β]
              simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [h1, h2, sub_add_cancel]
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_add]
      calc ∑ j : Fin p, (∑ l : Fin p, β l * R_sqrt l j) * R_sqrt l₂ j
          = ∑ l : Fin p, (∑ j : Fin p, R_sqrt l₂ j * R_sqrt l j) * β l := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (S_U *ᵥ β.ofLp) l₂ := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * β l) ?_
            have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M l₂ l) hRR
            simpa [Matrix.mul_apply] using hij
        _ = S 0 l₂.succ := by rw [hSU_β]
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ,
        zero_mul, zero_add]
      have hsym : S l₁.succ 0 = S 0 l₁.succ := by
        have := congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ ↦ M l₁.succ 0) hS_symm
        simpa [Matrix.transpose_apply] using this.symm
      rw [hsym]
      calc ∑ j : Fin p, R_sqrt l₁ j * (∑ l : Fin p, β l * R_sqrt l j)
          = ∑ l : Fin p, (∑ j : Fin p, R_sqrt l₁ j * R_sqrt l j) * β l := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (S_U *ᵥ β.ofLp) l₁ := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * β l) ?_
            have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M l₁ l) hRR
            simpa [Matrix.mul_apply] using hij
        _ = S 0 l₁.succ := by rw [hSU_β]
    · rw [Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ,
        zero_mul, zero_add]
      have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M l₁ l₂) hRR
      simpa [Matrix.mul_apply, S_U] using hij
  have hlaw_U := TauCeti.Probability.multivariateGaussian_eq_map_pi μ_U S_U
  let g_U : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun y ↦ μ_U + Matrix.toEuclideanCLM (𝕜 := ℝ) R_sqrt ((EuclideanSpace.equiv (Fin p) ℝ).symm y)
  have hgU_meas : Measurable g_U := by fun_prop
  change multivariateGaussian μ_U S_U = (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g_U
    at hlaw_U
  have hsplit := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (p + 1) ↦ gaussianReal 0 1) 0).map_eq
  have hswap := (Measure.prod_swap (μ := gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))
  have hstd := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin (p + 1)))
  simp only [PiLp.zero_apply] at hstd
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (p + 1))) Matrix.PosSemidef.one B m
  rw [Matrix.mul_one, hBBT, map_zero, zero_add] at haff
  have hprod_gU : ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g_U).prod (gaussianReal 0 1) =
      ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map g_U (id : ℝ → ℝ)) := by
    have h1 := Measure.map_prod_map (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
      (gaussianReal 0 1) hgU_meas (measurable_id : Measurable (id : ℝ → ℝ))
    rwa [Measure.map_id] at h1
  have hobs_map : (olsLinearModelObsLaw μ_U S_U μ₀ β σ).map pack =
      (((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)).map
        (Prod.map g_U (id : ℝ → ℝ) ∘ Prod.swap)).map
        (pack ∘ fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (μ₀ + ⟪β, q.1⟫_ℝ + σ * q.2, q.1)) := by
    dsimp only [olsLinearModelObsLaw]
    rw [Measure.map_map hpack_meas (by fun_prop), hlaw_U, hprod_gU,
      ← hswap, ← Measure.map_map (hgU_meas.prodMap measurable_id) measurable_swap]
  rw [hobs_map, ← hsplit, ← haff, hstd,
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
    Measure.map_map (hpack_meas.comp (by fun_prop)) ((hgU_meas.prodMap measurable_id).comp
      measurable_swap),
    Measure.map_map ((hpack_meas.comp (by fun_prop)).comp
      ((hgU_meas.prodMap measurable_id).comp measurable_swap))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).measurable]
  congr 1
  ext z u
  have hpi0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0) z =
      (z 0, fun j : Fin p ↦ z j.succ) :=
    Prod.ext rfl (funext fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  rw [hpi0, PiLp.add_apply, toEuclideanLin_apply_coord]
  dsimp only [Prod.swap_prod_mk, Prod.map_apply, id_eq]
  refine Fin.cases ?_ (fun l ↦ ?_) u
  · rw [Fin.sum_univ_succ]
    simp only [pack, Fin.cases_zero, Fin.cases_succ, g_U, B, Matrix.of_apply, μ₀]
    rw [inner_add_right]
    have hinner : ⟪β, Matrix.toEuclideanCLM (𝕜 := ℝ) R_sqrt
        ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ z j.succ))⟫_ℝ =
        ∑ j : Fin p, (∑ l : Fin p, β l * R_sqrt l j) * z j.succ := by
      rw [PiLp.inner_apply]
      have h1 : ∑ l : Fin p,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) R_sqrt
            ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ z j.succ))) l * β l =
          ∑ l : Fin p, ∑ j : Fin p, (β l * R_sqrt l j) * z j.succ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hRl : (Matrix.toEuclideanCLM (𝕜 := ℝ) R_sqrt
            ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ z j.succ))) l =
            ∑ j : Fin p, R_sqrt l j * z j.succ :=
          toEuclideanLin_apply_coord R_sqrt (WithLp.toLp 2 fun j ↦ z j.succ) l
        rw [hRl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hinner]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [pack, Fin.cases_zero, Fin.cases_succ, g_U, B, Matrix.of_apply, zero_mul, zero_add,
      PiLp.add_apply, μ_U]
    have hR : (Matrix.toEuclideanCLM (𝕜 := ℝ) R_sqrt
        ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ z j.succ))) l =
        ∑ j : Fin p, R_sqrt l j * z j.succ :=
      toEuclideanLin_apply_coord R_sqrt (WithLp.toLp 2 fun j ↦ z j.succ) l
    rw [hR, add_comm]

/-! ## 3. Sparse-Basis OLS Test Definition and Finite-Dimensional Gaussian Projection Helpers -/

/-- Covariate projection $(X, Y, Z) \mapsto (Y, \langle e_0, Z \rangle, \dots,
\langle e_{k-1}, Z \rangle) \in \mathbb{R}^{k+1}$ (`article.tex:2870`). -/
@[expose]
noncomputable def olsPackCovariates {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) (p : ℝ × ℝ × H_Z) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (fun l : Fin (k + 1) ↦
    Fin.cases p.2.1 (fun j : Fin k ↦ ⟪e j, p.2.2⟫_ℝ) l)

/-- Nominal $\alpha$-level OLS $t$-test $\psi_n^{\mathrm{OLS}}$ (`article.tex:655–660, 2872`) on
$n$ observations $(X_i, Y_i, Z_i) \in \mathbb{R} \times \mathbb{R} \times H_Z$, regressing $X$ on an
intercept, $Y$, and $Z_1, \dots, Z_{a(n)}$ where $Z_j = \langle e_j, Z \rangle$. -/
@[expose]
noncomputable def olsTTest {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (a : ℕ → ℕ) (α : ℝ) (n : ℕ)
    (ω : Fin n → ℝ × ℝ × H_Z) : ℝ :=
  olsFiniteTTest α (fun i ↦ ((ω i).1, olsPackCovariates e (a n) (ω i)))

lemma continuous_olsPackCovariates {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    Continuous (olsPackCovariates e k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
  exact Fin.cases (continuous_fst.comp continuous_snd)
    (fun j ↦ continuous_const.inner (continuous_snd.comp continuous_snd)) l

/-- `olsTTest e a α n` is a `[0, 1]`-valued measurable test function for every `n : ℕ`. -/
theorem isTestFunction_olsTTest {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [MeasurableSpace H_Z] [OpensMeasurableSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (a : ℕ → ℕ) (α : ℝ) (n : ℕ) :
    IsTestFunction (olsTTest e a α n) := by
  rw [isTestFunction_iff]
  have hfin := (isTestFunction_iff _).1 (isTestFunction_olsFiniteTTest (n := n) (k := a n) α)
  let proj : (Fin n → ℝ × ℝ × H_Z) → (Fin n → ℝ × EuclideanSpace ℝ (Fin (a n + 1))) :=
    fun ω i ↦ ((ω i).1, olsPackCovariates e (a n) (ω i))
  have hproj : Measurable proj :=
    Measurable.of_eval fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((continuous_olsPackCovariates e (a n)).measurable.comp (measurable_pi_apply i))
  exact ⟨hfin.1.comp hproj, fun ω ↦ hfin.2 (proj ω)⟩

/-- Orthonormal basis vectors $(e_X, e_Y, e_{Z, 0}, \dots, e_{Z, k-1})$ spanning the $(k+2)$
projected OLS coordinates inside $\mathbb{R} \oplus_2 (\mathbb{R} \oplus_2 H_Z)$. -/
@[expose]
noncomputable def olsBasisVec {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) (u : Fin (k + 2)) :
    WithLp 2 (ℝ × WithLp 2 (ℝ × H_Z)) :=
  Fin.cases (inlL2 (1 : ℝ))
    (fun l : Fin (k + 1) ↦
      Fin.cases (inrL2 (inlL2 (1 : ℝ)))
        (fun j : Fin k ↦ inrL2 (inrL2 (e j))) l) u

private lemma olsBasisVec_zero {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    olsBasisVec e k 0 = inlL2 (1 : ℝ) := rfl

private lemma olsBasisVec_one {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    olsBasisVec e k (0 : Fin (k + 1)).succ = inrL2 (inlL2 (1 : ℝ)) := rfl

private lemma olsBasisVec_succ_succ {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) (j : Fin k) :
    olsBasisVec e k j.succ.succ = inrL2 (inrL2 (e j)) := rfl

lemma orthonormal_olsBasisVec {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    Orthonormal ℝ (olsBasisVec e k) := by
  rw [orthonormal_iff_ite]
  intro u₁ u₂
  refine Fin.cases ?_ (fun l₁ ↦ ?_) u₁ <;> refine Fin.cases ?_ (fun l₂ ↦ ?_) u₂
  · rw [olsBasisVec_zero]
    simp [inlL2]
  · rw [ite_eq_right (Fin.succ_ne_zero l₂).symm, olsBasisVec_zero]
    refine Fin.cases ?_ (fun j₂ ↦ ?_) l₂
    · rw [olsBasisVec_one]; simp [inlL2, inrL2]
    · rw [olsBasisVec_succ_succ]; simp [inlL2, inrL2]
  · rw [ite_eq_right (Fin.succ_ne_zero l₁), olsBasisVec_zero]
    refine Fin.cases ?_ (fun j₁ ↦ ?_) l₁
    · rw [olsBasisVec_one]; simp [inlL2, inrL2]
    · rw [olsBasisVec_succ_succ]; simp [inlL2, inrL2]
  · simp only [Fin.succ_inj]
    refine Fin.cases ?_ (fun j₁ ↦ ?_) l₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) l₂
    · rw [olsBasisVec_one]; simp [inlL2, inrL2]
    · rw [ite_eq_right (Fin.succ_ne_zero j₂).symm, olsBasisVec_one, olsBasisVec_succ_succ]
      simp [inlL2, inrL2]
    · rw [ite_eq_right (Fin.succ_ne_zero j₁), olsBasisVec_succ_succ, olsBasisVec_one]
      simp [inlL2, inrL2]
    · rw [olsBasisVec_succ_succ, olsBasisVec_succ_succ]
      simp only [Fin.succ_inj]
      have he := orthonormal_iff_ite.1 e.orthonormal j₁ j₂
      simp only [Fin.val_inj] at he
      simpa [inlL2, inrL2] using he

/-- Bounded linear projection from $\mathbb{R} \oplus_2 (\mathbb{R} \oplus_2 H_Z)$ onto
$\mathbb{R}^{k+2}$ extracting $(X, Y, \langle Z, e_0 \rangle, \dots, \langle Z, e_{k-1} \rangle)$.
-/
noncomputable def olsJointProj {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    WithLp 2 (ℝ × WithLp 2 (ℝ × H_Z)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
  ∑ u : Fin (k + 2), (innerSL ℝ (olsBasisVec e k u)).smulRight (EuclideanSpace.single u (1 : ℝ))

lemma olsJointProj_apply {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ)
    (w : WithLp 2 (ℝ × WithLp 2 (ℝ × H_Z))) (u : Fin (k + 2)) :
    (olsJointProj e k w) u = ⟪olsBasisVec e k u, w⟫_ℝ := by
  simp only [olsJointProj, sum_apply, smulRight_apply, innerSL_apply_apply]
  change (∑ v : Fin (k + 2),
    ⟪olsBasisVec e k v, w⟫_ℝ • EuclideanSpace.single v (1 : ℝ)).ofLp u = _
  simp [EuclideanSpace.single, Pi.single_apply]

lemma olsJointProj_packJointHilbert {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) (p : ℝ × ℝ × H_Z) :
    (olsJointProj e k (packJointHilbert p) 0,
      WithLp.toLp 2 (fun l : Fin (k + 1) ↦ olsJointProj e k (packJointHilbert p) l.succ)) =
      (p.1, olsPackCovariates e k p) := by
  refine Prod.ext ?_ ?_
  · rw [olsJointProj_apply, olsBasisVec_zero]
    simp [packJointHilbert, inlL2, inrL2]
  · ext l
    change olsJointProj e k (packJointHilbert p) l.succ = (olsPackCovariates e k p) l
    rw [olsJointProj_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · rw [olsBasisVec_one]
      simp [olsPackCovariates, packJointHilbert, inlL2, inrL2]
    · rw [olsBasisVec_succ_succ]
      simp [olsPackCovariates, packJointHilbert, inlL2, inrL2]

lemma olsJointProj_comp_adjoint {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (k : ℕ) :
    olsJointProj e k ∘L adjoint (olsJointProj e k) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 2))) := by
  let incl : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × H_Z)) :=
    ∑ u : Fin (k + 2),
      (EuclideanSpace.proj u : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).smulRight
        (olsBasisVec e k u)
  have hadj : adjoint (olsJointProj e k) = incl := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℝ; intro w
    rw [adjoint_inner_right]
    simp only [incl, sum_apply, smulRight_apply, inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [olsJointProj_apply, inner_smul_right, RCLike.inner_apply, RCLike.conj_to_real,
      real_inner_comm (olsBasisVec e k u) w]
    simp only [EuclideanSpace.proj, PiLp.proj_apply]
  rw [hadj]
  ext x u
  change (olsJointProj e k (incl x)) u = x u
  rw [olsJointProj_apply]
  simp only [incl, sum_apply, smulRight_apply, inner_sum]
  have horth := orthonormal_iff_ite.1 (orthonormal_olsBasisVec e k)
  have hterm : ∀ v : Fin (k + 2),
      ⟪olsBasisVec e k u, (EuclideanSpace.proj v x) • olsBasisVec e k v⟫_ℝ =
        if u = v then x v else 0 := fun v ↦ by
    rw [inner_smul_right, horth u v]
    simp [EuclideanSpace.proj]
  simp_rw [hterm]
  simp

lemma indepFun_linear_scalar_vec_multivariateGaussian {d q : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ) (L : Matrix (Fin q) (Fin d) ℝ)
    (horth : L *ᵥ (S *ᵥ u.ofLp) = 0) :
    IndepFun (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪u, w⟫_ℝ + c₀)
      (fun w : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin w)
      (multivariateGaussian m S) := by
  let M : Matrix (Fin 1 ⊕ Fin q) (Fin d) ℝ :=
    Matrix.of (fun idx i ↦ Sum.casesOn idx (fun _ ↦ u i) (fun j ↦ L j i))
  let cVec : EuclideanSpace ℝ (Fin 1 ⊕ Fin q) :=
    WithLp.toLp 2 (fun idx ↦ Sum.casesOn idx (fun _ ↦ c₀) (fun _ ↦ 0))
  have hMSMT_psd : (M * S * Mᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same M
  have hsub0 : (M * S * Mᵀ).submatrix Sum.inl Sum.inr = 0 := by
    have hS_symm : Sᵀ = S := hS.isHermitian
    ext i₀ j
    fin_cases i₀
    change ((M * S) * Mᵀ) (Sum.inl 0) (Sum.inr j) = 0
    rw [Matrix.mul_apply]
    have hrow : ∀ i : Fin d, (M * S) (Sum.inl 0) i = (S *ᵥ u.ofLp) i := fun i ↦ by
      rw [Matrix.mul_apply]
      simp only [M, Matrix.of_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hsym : S i' i = S i i' := by
        have := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i' i) hS_symm
        simpa [Matrix.transpose_apply] using this.symm
      rw [hsym, mul_comm]
    simp_rw [hrow]
    have hLj : ∑ i : Fin d, (S *ᵥ u.ofLp) i * Mᵀ i (Sum.inr j) =
        (L *ᵥ (S *ᵥ u.ofLp)) j := by
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hLj, horth, Pi.zero_apply]
  have hind_sum := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (M.toEuclideanLin m + cVec) hMSMT_psd).2 hsub0
  have haff := TauCeti.Probability.map_affine_multivariateGaussian m hS M cVec
  rw [← haff] at hind_sum
  have hM_meas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin w + cVec) :=
    (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hf1_m : Measurable (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin q) ↦
      (EuclideanSpace.sumEquivProd x).1) := by fun_prop
  have hf2_m : Measurable (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin q) ↦
      (EuclideanSpace.sumEquivProd x).2) := by fun_prop
  have hind_pull : IndepFun
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.sumEquivProd (M.toEuclideanLin w + cVec)).1)
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.sumEquivProd (M.toEuclideanLin w + cVec)).2)
      (multivariateGaussian m S) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_sum ⊢
    intro s t hs ht
    have h := hind_sum s t hs ht
    rw [Measure.map_apply hM_meas ((hf1_m hs).inter (hf2_m ht)),
      Measure.map_apply hM_meas (hf1_m hs),
      Measure.map_apply hM_meas (hf2_m ht)] at h
    exact h
  have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪u, w⟫_ℝ + c₀) =
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
        fun w ↦ (EuclideanSpace.sumEquivProd (M.toEuclideanLin w + cVec)).1 := by
    ext w
    change ⟪u, w⟫_ℝ + c₀ = (M.toEuclideanLin w) (Sum.inl 0) + cVec (Sum.inl 0)
    have hcoord : (M.toEuclideanLin w) (Sum.inl 0) = ∑ i : Fin d, u i * w i := by
      change (M *ᵥ w.ofLp) (Sum.inl 0) = _
      simp [M, Matrix.mulVec, dotProduct]
    rw [hcoord]
    simp only [cVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : (fun w : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin w) =
      fun w ↦ (EuclideanSpace.sumEquivProd (M.toEuclideanLin w + cVec)).2 := by
    ext w j
    rw [toEuclideanLin_apply_coord]
    change ∑ i : Fin d, L j i * w i = (M *ᵥ w.ofLp) (Sum.inr j) + 0
    simp [M, Matrix.mulVec, dotProduct]
  rw [h1, h2]
  exact hind_pull.comp ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).measurable
    measurable_id

lemma cov_linear_forms_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {W : Ω → EuclideanSpace ℝ (Fin d)} (hW : Measurable W)
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hlaw : P.map W = multivariateGaussian m S)
    (u v : EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℝ) :
    cov[fun ω ↦ ⟪u, W ω⟫_ℝ + c₁, fun ω ↦ ⟪v, W ω⟫_ℝ + c₂; P] =
      u.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
  have : IsProbabilityMeasure P := by
    have h1 : P Set.univ = (P.map W) Set.univ :=
      (Measure.map_apply hW MeasurableSet.univ).symm
    exact ⟨by rw [h1, hlaw]; exact measure_univ⟩
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪u, x⟫_ℝ + c₁
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪v, x⟫_ℝ + c₂
  have hc_map : cov[fun ω ↦ f₁ (W ω), fun ω ↦ f₂ (W ω); P] =
      cov[f₁, f₂; multivariateGaussian m S] := by
    rw [← hlaw, covariance_map (by fun_prop) (by fun_prop) hW.aemeasurable]
    rfl
  rw [hc_map]
  dsimp only [f₁, f₂]
  have hu_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ)
      (multivariateGaussian m S) :=
    ((innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id).integrable one_le_two
  have hv_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫_ℝ)
      (multivariateGaussian m S) :=
    ((innerSL ℝ v).comp_memLp' IsGaussian.memLp_two_id).integrable one_le_two
  rw [covariance_add_const_right, covariance_add_const_left]
  · change cov[fun x ↦ ⟪u, x⟫_ℝ, fun x ↦ ⟪v, x⟫_ℝ; multivariateGaussian m S] =
      u.ofLp ⬝ᵥ (S *ᵥ v.ofLp)
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS u v]
  · exact hu_int
  · exact hv_int

end Papers.arxiv_2101_07108
