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

public import Papers.arxiv_2101_07108.GaussianBasisDependence

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Unbounded-Range Counterexamples to Gaussian Basis Dependence Lemmas (Lemmas 4 & 5)

Machine-checked counterexamples (`lemma4_unbounded_range_counterexample` and
`lemma5_unbounded_range_counterexample`) on `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$) showing
that without the bounded regression extension of Proposition 7
($\mathrm{ran}(\mathscr{C}_{12}^*) \subseteq \mathrm{ran}(\mathscr{C}_{22})$), Lemmas 4 and 5 of
Lundborg, Shah, and Peters (2021/2022) (`arXiv:2101.07108v3`) fail at **every** finite cutoff
$r \in \mathbb{N}$ and in **every** orthonormal basis $(e_k)_{k \in \mathbb{N}}$, even when the
joint covariance operator of $(X, Y, Z)$ is injective.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## Orthogonal Direct-Sum Covariance Helpers and Counterexamples to Lemmas 4 and 5 -/

/-- Direct-sum $L^p$ membership on $H_1 \oplus_2 H_2$ without unassigned codomain metavariables. -/
theorem memLp_inl_add_inr {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {P : Measure Ω} {X₁ : Ω → H₁} {X₂ : Ω → H₂} {p : ℝ≥0∞}
    (hX₁ : MemLp X₁ p P) (hX₂ : MemLp X₂ p P) :
    MemLp (fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂))) p P :=
  ((inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂)).comp_memLp' hX₁).add
    ((inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp_memLp' hX₂)

/-- Block-diagonal covariance formula and injectivity on $H_1 \oplus_2 H_2$ whenever
$\mathrm{Cov}_P(X_1, X_2) = 0$. -/
theorem covOp_inl_add_inr_of_crossCov_zero {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hcc : crossCovOp P X₁ X₂ = 0) :
    covOp P (fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂))) =
      inlL2 ∘L covOp P X₁ ∘L WithLp.fstL 2 ℝ H₁ H₂ +
        inrL2 ∘L covOp P X₂ ∘L WithLp.sndL 2 ℝ H₁ H₂ := by
  let S : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (X₁ ω) + inrL2 (X₂ ω)
  have hS : MemLp S 2 P := memLp_inl_add_inr hX₁ hX₂
  have hπ₁ : (fun ω ↦ WithLp.fstL 2 ℝ H₁ H₂ (S ω) + 0) = X₁ := by
    ext ω; simp [S, inlL2, inrL2]
  have hπ₂ : (fun ω ↦ WithLp.sndL 2 ℝ H₁ H₂ (S ω) + 0) = X₂ := by
    ext ω; simp [S, inlL2, inrL2]
  have hb11 : WithLp.fstL 2 ℝ H₁ H₂ ∘L covOp P S ∘L inlL2 = covOp P X₁ := by
    have h := crossCovOp_affine hS hS (WithLp.fstL 2 ℝ H₁ H₂) (WithLp.fstL 2 ℝ H₁ H₂) 0 0
    rw [hπ₁, adjoint_fstL2] at h; exact h.symm
  have hb22 : WithLp.sndL 2 ℝ H₁ H₂ ∘L covOp P S ∘L inrL2 = covOp P X₂ := by
    have h := crossCovOp_affine hS hS (WithLp.sndL 2 ℝ H₁ H₂) (WithLp.sndL 2 ℝ H₁ H₂) 0 0
    rw [hπ₂, adjoint_sndL2] at h; exact h.symm
  have hb12 : WithLp.fstL 2 ℝ H₁ H₂ ∘L covOp P S ∘L inrL2 = 0 := by
    have h := crossCovOp_affine hS hS (WithLp.fstL 2 ℝ H₁ H₂) (WithLp.sndL 2 ℝ H₁ H₂) 0 0
    rw [hπ₁, hπ₂, adjoint_sndL2, hcc] at h; exact h.symm
  have hb21 : WithLp.sndL 2 ℝ H₁ H₂ ∘L covOp P S ∘L inlL2 = 0 := by
    have h := crossCovOp_affine hS hS (WithLp.sndL 2 ℝ H₁ H₂) (WithLp.fstL 2 ℝ H₁ H₂) 0 0
    have h21 : crossCovOp P X₂ X₁ = 0 := by
      rw [← adjoint_crossCovOp hX₂ hX₁, hcc, map_zero]
    rw [hπ₁, hπ₂, adjoint_fstL2, h21] at h; exact h.symm
  apply ContinuousLinearMap.ext; intro p
  have hp : p = inlL2 (WithLp.fstL 2 ℝ H₁ H₂ p) + inrL2 (WithLp.sndL 2 ℝ H₁ H₂ p) := by
    apply (WithLp.equiv 2 _).injective; ext <;> simp [inlL2, inrL2]
  have hq : covOp P S p =
      inlL2 (WithLp.fstL 2 ℝ H₁ H₂ (covOp P S p)) +
        inrL2 (WithLp.sndL 2 ℝ H₁ H₂ (covOp P S p)) := by
    apply (WithLp.equiv 2 _).injective; ext <;> simp [inlL2, inrL2]
  change covOp P S p = _
  rw [hq]
  conv_lhs =>
    arg 1; arg 2; arg 2; rw [hp]
  conv_lhs =>
    arg 2; arg 2; arg 2; rw [hp]
  have e11 := congrArg (fun T ↦ T (WithLp.fstL 2 ℝ H₁ H₂ p)) hb11
  have e12 := congrArg (fun T ↦ T (WithLp.sndL 2 ℝ H₁ H₂ p)) hb12
  have e21 := congrArg (fun T ↦ T (WithLp.fstL 2 ℝ H₁ H₂ p)) hb21
  have e22 := congrArg (fun T ↦ T (WithLp.sndL 2 ℝ H₁ H₂ p)) hb22
  dsimp at e11 e12 e21 e22 ⊢
  rw [map_add, map_add, map_add, map_add, e11, e12, e21, e22]
  simp

theorem ker_covOp_inl_add_inr_of_crossCov_zero {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hcc : crossCovOp P X₁ X₂ = 0)
    (hker₁ : LinearMap.ker (covOp P X₁).toLinearMap = ⊥)
    (hker₂ : LinearMap.ker (covOp P X₂).toLinearMap = ⊥) :
    LinearMap.ker
      (covOp P (fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))).toLinearMap = ⊥ := by
  rw [covOp_inl_add_inr_of_crossCov_zero hX₁ hX₂ hcc, LinearMap.ker_eq_bot']
  intro p hp
  change ((inlL2 ∘L covOp P X₁ ∘L WithLp.fstL 2 ℝ H₁ H₂ +
    inrL2 ∘L covOp P X₂ ∘L WithLp.sndL 2 ℝ H₁ H₂ :
      WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂))) p = 0 at hp
  have hp1 : covOp P X₁ (WithLp.fstL 2 ℝ H₁ H₂ p) = 0 := by
    have := congrArg (WithLp.fstL 2 ℝ H₁ H₂) hp; simpa [inlL2, inrL2] using this
  have hp2 : covOp P X₂ (WithLp.sndL 2 ℝ H₁ H₂ p) = 0 := by
    have := congrArg (WithLp.sndL 2 ℝ H₁ H₂) hp; simpa [inlL2, inrL2] using this
  apply (WithLp.equiv 2 _).injective; ext1
  · exact (LinearMap.ker_eq_bot'.1 hker₁) _ hp1
  · exact (LinearMap.ker_eq_bot'.1 hker₂) _ hp2

section UnboundedRangeCounterexamples

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private noncomputable def e1Vec : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma idE1_pos_and_traceClass :
    (ContinuousLinearMap.id ℝ E1).IsPositive ∧
    (ContinuousLinearMap.id ℝ E1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E1 E1).finiteSubmodule := by
  refine ⟨ContinuousLinearMap.isPositive_id, ?_⟩
  let b1 : HilbertBasis (Fin 1) ℝ E1 := (EuclideanSpace.basisFun (Fin 1) ℝ).toHilbertBasis
  have hEq : ContinuousLinearMap.id ℝ E1 = hilbertBasisDiagCLM b1 (fun _ ↦ (1 : ℝ)) := by
    apply ContinuousLinearMap.ext; intro x
    have hx : x = (x.ofLp 0) • b1 0 := by
      apply WithLp.ofLp_injective
      ext i; fin_cases i
      simp [b1, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [hx, map_smul, map_smul]
    have hbdd : Memℓp (fun _ : Fin 1 ↦ (1 : ℝ)) ∞ :=
      memℓp_infty (Set.finite_range _).bddAbove
    rw [hilbertBasisDiagCLM_apply_basis b1 hbdd 0, one_smul]; rfl
  rw [hEq]
  exact hilbertBasisDiagCLM_mem_traceClass b1 (Summable.of_finite)

private lemma prod_hilbertGaussian_props {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure H₁) [IsGaussian μ₁] (μ₂ : Measure H₂) [IsGaussian μ₂]
    (hm₁ : ∫ x, x ∂μ₁ = 0) (hm₂ : ∫ y, y ∂μ₂ = 0) :
    MemLp (Prod.fst : H₁ × H₂ → H₁) 2 (μ₁.prod μ₂) ∧
    MemLp (Prod.snd : H₁ × H₂ → H₂) 2 (μ₁.prod μ₂) ∧
    (μ₁.prod μ₂)[Prod.fst] = 0 ∧
    (μ₁.prod μ₂)[Prod.snd] = 0 ∧
    covOp (μ₁.prod μ₂) (Prod.fst : H₁ × H₂ → H₁) = centeredCovarianceOperator μ₁ ∧
    covOp (μ₁.prod μ₂) (Prod.snd : H₁ × H₂ → H₂) = centeredCovarianceOperator μ₂ ∧
    ∫ z, z ∂((μ₁.prod μ₂).map
      fun p : H₁ × H₂ ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) = 0 ∧
    centeredCovarianceOperator ((μ₁.prod μ₂).map
      fun p : H₁ × H₂ ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) =
      inlL2 ∘L centeredCovarianceOperator μ₁ ∘L WithLp.fstL 2 ℝ H₁ H₂ +
        inrL2 ∘L centeredCovarianceOperator μ₂ ∘L WithLp.sndL 2 ℝ H₁ H₂ := by
  have hmap1 : (μ₁.prod μ₂).map Prod.fst = μ₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap2 : (μ₁.prod μ₂).map Prod.snd = μ₂ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h1_lp : MemLp (Prod.fst : H₁ × H₂ → H₁) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
      (by rw [hmap1]; exact IsGaussian.memLp_two_id)
  have h2_lp : MemLp (Prod.snd : H₁ × H₂ → H₂) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [hmap2]; exact IsGaussian.memLp_two_id)
  have hm_fst : (μ₁.prod μ₂)[Prod.fst] = 0 := by
    have h := integral_map (μ := μ₁.prod μ₂) measurable_fst.aemeasurable
      (hmap1 ▸ (aestronglyMeasurable_id : AEStronglyMeasurable (id : H₁ → H₁) μ₁))
    simpa [hmap1, hm₁] using h.symm
  have hm_snd : (μ₁.prod μ₂)[Prod.snd] = 0 := by
    have h := integral_map (μ := μ₁.prod μ₂) measurable_snd.aemeasurable
      (hmap2 ▸ (aestronglyMeasurable_id : AEStronglyMeasurable (id : H₂ → H₂) μ₂))
    simpa [hmap2, hm₂] using h.symm
  have hc1 : covOp (μ₁.prod μ₂) (Prod.fst : H₁ × H₂ → H₁) = centeredCovarianceOperator μ₁ := by
    rw [covOp_eq_centeredCovarianceOperator h1_lp, hmap1]
  have hc2 : covOp (μ₁.prod μ₂) (Prod.snd : H₁ × H₂ → H₂) = centeredCovarianceOperator μ₂ := by
    rw [covOp_eq_centeredCovarianceOperator h2_lp, hmap2]
  have hL_lp : MemLp (fun p : H₁ × H₂ ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) 2
      (μ₁.prod μ₂) :=
    memLp_inl_add_inr h1_lp h2_lp
  have hPG := isGaussian_prod_hilbert μ₁ μ₂
  refine ⟨h1_lp, h2_lp, hm_fst, hm_snd, hc1, hc2, ?_, ?_⟩
  · have hφ_m : Measurable (fun p : H₁ × H₂ ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) :=
      (inlL2.continuous.measurable.comp measurable_fst).add
        (inrL2.continuous.measurable.comp measurable_snd)
    rw [show (fun z : WithLp 2 (H₁ × H₂) ↦ z) = id from rfl,
      integral_map hφ_m.aemeasurable aestronglyMeasurable_id]
    change ∫ p : H₁ × H₂, (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂)) ∂(μ₁.prod μ₂) = 0
    have hi1 : Integrable (fun p : H₁ × H₂ ↦ (inlL2 p.1 : WithLp 2 (H₁ × H₂))) (μ₁.prod μ₂) :=
      ((inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂)).comp_memLp' h1_lp).integrable one_le_two
    have hi2 : Integrable (fun p : H₁ × H₂ ↦ (inrL2 p.2 : WithLp 2 (H₁ × H₂))) (μ₁.prod μ₂) :=
      ((inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp_memLp' h2_lp).integrable one_le_two
    rw [integral_add hi1 hi2,
      (inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂)).integral_comp_comm (h1_lp.integrable one_le_two),
      (inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).integral_comp_comm (h2_lp.integrable one_le_two),
      hm_fst, hm_snd, map_zero, map_zero, add_zero]
  · rw [← covOp_eq_centeredCovarianceOperator hL_lp,
      covOp_inl_add_inr_of_crossCov_zero h1_lp h2_lp hPG.2.2.1, hc1, hc2]

private lemma condExp_mul_of_condIndepRV_real {Ω W₀ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [mW : MeasurableSpace W₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} {W : Ω → W₀}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hU_int : Integrable U P) (hV_int : Integrable V P)
    (hUV_int : Integrable (fun ω ↦ U ω * V ω) P)
    (hCI : CondIndepRV P U V W) :
    P[(fun ω ↦ U ω * V ω) | mW.comap W] =ᵐ[P]
      fun ω ↦ P[U | mW.comap W] ω * P[V | mW.comap W] ω := by
  have hCF : U ⟂ᵢ[W, hW; P] V := (condIndepRV_iff_condIndepFun hU hV hW).1 hCI
  have hker_trim := (condIndepFun_iff_map_prod_eq_prod_map_map hU hV).1 hCF
  have hker_ae : ∀ᵐ ω ∂P,
      (condExpKernel P (mW.comap W) ω).map (fun ω' ↦ (U ω', V ω')) =
        ((condExpKernel P (mW.comap W) ω).map U).prod
          ((condExpKernel P (mW.comap W) ω).map V) := by
    filter_upwards [ae_of_ae_trim hW.comap_le hker_trim] with ω hω
    rw [Kernel.map_apply _ (hU.prodMk hV), Kernel.prod_apply,
      Kernel.map_apply _ hU, Kernel.map_apply _ hV] at hω
    exact hω
  filter_upwards [hker_ae,
    condExp_ae_eq_integral_condExpKernel hW.comap_le hUV_int,
    condExp_ae_eq_integral_condExpKernel hW.comap_le hU_int,
    condExp_ae_eq_integral_condExpKernel hW.comap_le hV_int] with ω hprod h1 h2 h3
  have hind : IndepFun U V (condExpKernel P (mW.comap W) ω) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).2 hprod
  rw [h1, h2, h3]
  exact hind.integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable

/-- Finite-dimensional head conditional expectation representation used in
`mem_range_covOp_of_condIndep_basis`. -/
private lemma exists_condExp_basisHead_of_orthog {Ω H H_W : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H_W] [InnerProductSpace ℝ H_W] [CompleteSpace H_W]
    [SecondCountableTopology H_W] [MeasurableSpace H_W] [BorelSpace H_W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U₀ : Ω → ℝ} {V : Ω → H} {W : Ω → H_W}
    (hU₀ : Measurable U₀) (hV : Measurable V) (hW : Measurable W)
    [hGZ : IsGaussian (P.map fun ω ↦
      (inlL2 (U₀ ω) + inrL2 (inlL2 (V ω) + inrL2 (W ω) : WithLp 2 (H × H_W)) :
        WithLp 2 (ℝ × WithLp 2 (H × H_W))))]
    (hmU : P[U₀] = 0) (hmV : P[V] = 0) (hmW : P[W] = 0)
    (hkerV : LinearMap.ker (covOp P V).toLinearMap = ⊥)
    (hkerW : LinearMap.ker (covOp P W).toLinearMap = ⊥)
    (hUW : crossCovOp P U₀ W = 0) (hVW : crossCovOp P V W = 0)
    (e : HilbertBasis ℕ ℝ H) (r : ℕ) :
    MemLp U₀ 2 P ∧ MemLp V 2 P ∧
    ∃ v_r : H,
      (P[U₀ | MeasurableSpace.comap
        (fun ω ↦ (inlL2 (basisHeadProj e r (V ω)) + inrL2 (W ω) :
          WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W))) inferInstance] =ᵐ[P]
        fun ω ↦ ⟪V ω, v_r⟫_ℝ) ∧
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (inlL2 (basisHeadProj e r (V ω)) + inrL2 (W ω) :
          WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W))) inferInstance]
        (fun ω ↦ ⟪V ω, v_r⟫_ℝ) := by
  let Z_all : Ω → WithLp 2 (ℝ × WithLp 2 (H × H_W)) :=
    fun ω ↦ inlL2 (U₀ ω) + inrL2 (inlL2 (V ω) + inrL2 (W ω))
  have : IsGaussian (P.map Z_all) := hGZ
  have hZ_all_m : Measurable Z_all :=
    (inlL2.continuous.measurable.comp hU₀).add
      (inrL2.continuous.measurable.comp
        ((inlL2.continuous.measurable.comp hV).add (inrL2.continuous.measurable.comp hW)))
  have : IsGaussian (P.map U₀) := by
    have heq : U₀ = fun ω ↦ WithLp.fstL 2 ℝ ℝ (WithLp 2 (H × H_W)) (Z_all ω) := by
      ext ω; simp [Z_all, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp hZ_all_m (WithLp.fstL 2 ℝ ℝ _)
  have : IsGaussian (P.map V) := by
    have heq : V = fun ω ↦
        (WithLp.fstL 2 ℝ H H_W ∘L WithLp.sndL 2 ℝ ℝ (WithLp 2 (H × H_W))) (Z_all ω) := by
      ext ω; simp [Z_all, inlL2, inrL2]
    rw [heq]
    exact isGaussian_map_clm_comp hZ_all_m (WithLp.fstL 2 ℝ H H_W ∘L WithLp.sndL 2 ℝ ℝ _)
  have : IsGaussian (P.map W) := by
    have heq : W = fun ω ↦
        (WithLp.sndL 2 ℝ H H_W ∘L WithLp.sndL 2 ℝ ℝ (WithLp 2 (H × H_W))) (Z_all ω) := by
      ext ω; simp [Z_all, inlL2, inrL2]
    rw [heq]
    exact isGaussian_map_clm_comp hZ_all_m (WithLp.sndL 2 ℝ H H_W ∘L WithLp.sndL 2 ℝ ℝ _)
  have hU₀_lp : MemLp U₀ 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hU₀.aemeasurable).1 IsGaussian.memLp_two_id
  have hV_lp : MemLp V 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hV.aemeasurable).1 IsGaussian.memLp_two_id
  have hW_lp : MemLp W 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable).1 IsGaussian.memLp_two_id
  let V_head : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦ basisHeadProj e r (V ω)
  have hVh_m : Measurable V_head := (basisHeadProj e r).continuous.measurable.comp hV
  have hVh_lp : MemLp V_head 2 P := (basisHeadProj e r).comp_memLp' hV_lp
  have hmVh : P[V_head] = 0 := by
    dsimp only [V_head]
    rw [(basisHeadProj e r).integral_comp_comm (hV_lp.integrable one_le_two), hmV, map_zero]
  have hcov_Vh : covOp P V_head = basisHeadProj e r ∘L covOp P V ∘L basisHeadIncl e r := by
    unfold covOp
    have := crossCovOp_affine hV_lp hV_lp (basisHeadProj e r) (basisHeadProj e r) 0 0
    simpa [V_head, adjoint_basisHeadProj] using this
  have hker_Vh : LinearMap.ker (covOp P V_head).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change covOp P V_head u = 0 at hu
    have hquad : ⟪covOp P V (basisHeadIncl e r u), basisHeadIncl e r u⟫_ℝ = 0 := by
      have h1 : ⟪covOp P V_head u, u⟫_ℝ = 0 := by rw [hu, inner_zero_left]
      rw [hcov_Vh, comp_apply, comp_apply] at h1
      rw [← adjoint_inner_right, adjoint_basisHeadProj] at h1
      exact h1
    have hcent : covOp P V = centeredCovarianceOperator (P.map V) :=
      covOp_eq_centeredCovarianceOperator hV_lp
    have hker_cent : LinearMap.ker (centeredCovarianceOperator (P.map V)).toLinearMap = ⊥ := by
      rwa [← hcent]
    have hiu_zero : basisHeadIncl e r u = 0 := by
      by_contra hne
      have hpos := (ker_centeredCovarianceOperator_eq_bot_iff (P.map V)).1 hker_cent _ hne
      rw [← hcent] at hpos
      linarith
    have hu_eq := congrArg (basisHeadProj e r) hiu_zero
    have hcomp := congrArg (fun T ↦ T u) (basisHeadProj_comp_basisHeadIncl e r)
    dsimp at hcomp
    rw [map_zero] at hu_eq
    exact hcomp.symm.trans hu_eq
  let L_UVh : WithLp 2 (ℝ × WithLp 2 (H × H_W)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)) :=
    inlL2 ∘L WithLp.fstL 2 ℝ ℝ _ +
      inrL2 ∘L basisHeadProj e r ∘L WithLp.fstL 2 ℝ H H_W ∘L WithLp.sndL 2 ℝ ℝ _
  have : IsGaussian (P.map fun ω ↦
      (inlL2 (U₀ ω) + inrL2 (V_head ω) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))) := by
    have heq : (fun ω ↦ (inlL2 (U₀ ω) + inrL2 (V_head ω) :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin r)))) = fun ω ↦ L_UVh (Z_all ω) := by
      ext ω; apply (WithLp.equiv 2 _).injective
      ext <;> simp [L_UVh, Z_all, V_head, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp hZ_all_m L_UVh
  obtain ⟨Ar, ⟨hAr, _, _⟩, _⟩ := prop7_gaussian_condDistrib_finDim P hU₀ hVh_m hmU hmVh hker_Vh
  let VW : Ω → WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) :=
    fun ω ↦ inlL2 (V_head ω) + inrL2 (W ω)
  have hVW_m : Measurable VW :=
    (inlL2.continuous.measurable.comp hVh_m).add (inrL2.continuous.measurable.comp hW)
  have hVW_lp : MemLp VW 2 P :=
    ((inlL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).comp_memLp' hVh_lp).add
      ((inrL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).comp_memLp' hW_lp)
  have hmVW : P[VW] = 0 := by
    dsimp only [VW]
    have h1 : Integrable (fun ω ↦ (inlL2 (V_head ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W))) P :=
      ((inlL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).comp_memLp' hVh_lp).integrable
        one_le_two
    have h2 : Integrable (fun ω ↦ (inrL2 (W ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W))) P :=
      ((inrL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).comp_memLp' hW_lp).integrable
        one_le_two
    rw [integral_add h1 h2,
      (inlL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).integral_comp_comm
        (hVh_lp.integrable one_le_two),
      (inrL2 : _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)).integral_comp_comm
        (hW_lp.integrable one_le_two),
      hmVh, hmW, map_zero, map_zero, add_zero]
  let L_UVW : WithLp 2 (ℝ × WithLp 2 (H × H_W)) →L[ℝ]
      WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)) :=
    inlL2 ∘L WithLp.fstL 2 ℝ ℝ _ +
      inrL2 ∘L (inlL2 ∘L basisHeadProj e r ∘L WithLp.fstL 2 ℝ H H_W +
        inrL2 ∘L WithLp.sndL 2 ℝ H H_W) ∘L WithLp.sndL 2 ℝ ℝ _
  have : IsGaussian (P.map fun ω ↦
      (inlL2 (U₀ ω) + inrL2 (VW ω) :
        WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)))) := by
    have heq : (fun ω ↦ (inlL2 (U₀ ω) + inrL2 (VW ω) :
        WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W)))) =
        fun ω ↦ L_UVW (Z_all ω) := by
      ext ω; apply (WithLp.equiv 2 _).injective
      ext <;> simp [L_UVW, Z_all, VW, V_head, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp hZ_all_m L_UVW
  have hcc_VhW : crossCovOp P V_head W = 0 := by
    have := crossCovOp_affine hV_lp hW_lp (basisHeadProj e r) (ContinuousLinearMap.id ℝ H_W) 0 0
    simpa [V_head, hVW, ContinuousLinearMap.adjoint_id] using this
  have hker_VW : LinearMap.ker (covOp P VW).toLinearMap = ⊥ :=
    ker_covOp_inl_add_inr_of_crossCov_zero hVh_lp hW_lp hcc_VhW hker_Vh hkerW
  let A_VW : WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) →L[ℝ] ℝ :=
    Ar ∘L WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W
  have hA_VW : A_VW ∘L covOp P VW = crossCovOp P U₀ VW := by
    have hcov_VW : covOp P VW =
        inlL2 ∘L covOp P V_head ∘L WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W +
          inrL2 ∘L covOp P W ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W :=
      covOp_inl_add_inr_of_crossCov_zero hVh_lp hW_lp hcc_VhW
    have hcc1 : crossCovOp P U₀ VW ∘L inlL2 = crossCovOp P U₀ V_head := by
      have h := crossCovOp_affine hU₀_lp hVW_lp (ContinuousLinearMap.id ℝ ℝ)
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W) 0 0
      have hfst_VW : (fun ω ↦ WithLp.fstL 2 ℝ _ _ (VW ω) + 0) = V_head := by
        ext ω; simp [VW, inlL2, inrL2]
      have hu : (fun ω ↦ ContinuousLinearMap.id ℝ ℝ (U₀ ω) + 0) = U₀ := by ext ω; simp
      rw [hfst_VW, hu, adjoint_fstL2, ContinuousLinearMap.id_comp] at h; exact h.symm
    have hcc2 : crossCovOp P U₀ VW ∘L inrL2 = crossCovOp P U₀ W := by
      have h := crossCovOp_affine hU₀_lp hVW_lp (ContinuousLinearMap.id ℝ ℝ)
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W) 0 0
      have hsnd_VW : (fun ω ↦ WithLp.sndL 2 ℝ _ _ (VW ω) + 0) = W := by
        ext ω; simp [VW, inlL2, inrL2]
      have hu : (fun ω ↦ ContinuousLinearMap.id ℝ ℝ (U₀ ω) + 0) = U₀ := by ext ω; simp
      rw [hsnd_VW, hu, adjoint_sndL2, ContinuousLinearMap.id_comp] at h; exact h.symm
    apply ContinuousLinearMap.ext; intro p
    have hp_split : p = inlL2 (WithLp.fstL 2 ℝ _ _ p) + inrL2 (WithLp.sndL 2 ℝ _ _ p) := by
      apply (WithLp.equiv 2 _).injective; ext <;> simp [inlL2, inrL2]
    have hr1 := congrArg (fun T ↦ T (WithLp.fstL 2 ℝ _ _ p)) hcc1
    have hr2 := congrArg (fun T ↦ T (WithLp.sndL 2 ℝ _ _ p)) hcc2
    dsimp at hr1 hr2
    conv_rhs => rw [hp_split]
    rw [map_add, hr1, hr2, hUW, zero_apply, add_zero, hcov_VW]
    dsimp [A_VW]
    simp [inlL2, inrL2, ← comp_apply Ar (covOp P V_head), hAr]
  have hce_VW := (prop7_gaussian_condDistrib P hU₀ hVW_m hmU hmVW hker_VW A_VW hA_VW).2.1
  let v_r : H := basisHeadIncl e r (adjoint Ar (1 : ℝ))
  have hAVW_eq : ∀ ω : Ω, A_VW (VW ω) = ⟪V ω, v_r⟫_ℝ := fun ω ↦ by
    have hfst : WithLp.fstL 2 ℝ _ _ (VW ω) = V_head ω := by simp [VW, inlL2, inrL2]
    change Ar (WithLp.fstL 2 ℝ _ _ (VW ω)) = ⟪V ω, v_r⟫_ℝ
    rw [hfst]
    have h1 : Ar (V_head ω) = ⟪Ar (V_head ω), (1 : ℝ)⟫_ℝ := by simp [RCLike.inner_apply]
    rw [h1, ← adjoint_inner_right]
    dsimp only [V_head, v_r]
    rw [← adjoint_basisHeadProj]
    exact (adjoint_inner_right (basisHeadProj e r) (V ω) (adjoint Ar 1)).symm
  refine ⟨hU₀_lp, hV_lp, v_r, hce_VW.trans (Eventually.of_forall hAVW_eq), ?_⟩
  have hrw : (fun ω ↦ ⟪V ω, v_r⟫_ℝ) = A_VW ∘ VW := funext fun ω ↦ (hAVW_eq ω).symm
  rw [hrw]
  exact A_VW.continuous.measurable.stronglyMeasurable.comp_measurable (comap_measurable VW)

/-- Core obstruction: if $(U_0, V, W)$ is mean-zero jointly Gaussian on
$\mathbb{R} \times H \times H_W$ with injective $\mathrm{Cov}(V)$ and
$\mathrm{Cov}(U_0, W) = 0$, $\mathrm{Cov}(V, W) = 0$, then whenever
$U_0 \perp\!\!\!\perp (V_{r+k})_{k \in \mathbb{N}} \mid ((V_i)_{i < r}, W)$ holds in some
`e : HilbertBasis ℕ ℝ H`, the cross-covariance vector $\mathrm{Cov}(V, U_0)(1)$ must lie in the
range of $\mathrm{Cov}(V)$. -/
private theorem mem_range_covOp_of_condIndep_basis {Ω H H_W : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H_W] [InnerProductSpace ℝ H_W] [CompleteSpace H_W]
    [SecondCountableTopology H_W] [MeasurableSpace H_W] [BorelSpace H_W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U₀ : Ω → ℝ} {V : Ω → H} {W : Ω → H_W}
    (hU₀ : Measurable U₀) (hV : Measurable V) (hW : Measurable W)
    [hGZ : IsGaussian (P.map fun ω ↦
      (inlL2 (U₀ ω) + inrL2 (inlL2 (V ω) + inrL2 (W ω) : WithLp 2 (H × H_W)) :
        WithLp 2 (ℝ × WithLp 2 (H × H_W))))]
    (hmU : P[U₀] = 0) (hmV : P[V] = 0) (hmW : P[W] = 0)
    (hkerV : LinearMap.ker (covOp P V).toLinearMap = ⊥)
    (hkerW : LinearMap.ker (covOp P W).toLinearMap = ⊥)
    (hUW : crossCovOp P U₀ W = 0) (hVW : crossCovOp P V W = 0)
    (e : HilbertBasis ℕ ℝ H) (r : ℕ)
    (hCI : CondIndepRV P U₀ (fun ω (k : ℕ) ↦ ⟪V ω, e (r + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin r ↦ ⟪V ω, e i⟫_ℝ, W ω))) :
    ∃ v : H, covOp P V v = crossCovOp P V U₀ (1 : ℝ) := by
  obtain ⟨hU₀_lp, hV_lp, v_r, hce_vr, hvr_sm⟩ :=
    exists_condExp_basisHead_of_orthog hU₀ hV hW hmU hmV hmW hkerV hkerW hUW hVW e r
  let VW : Ω → WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) :=
    fun ω ↦ inlL2 (basisHeadProj e r (V ω)) + inrL2 (W ω)
  have hVW_m : Measurable VW :=
    (inlL2.continuous.measurable.comp ((basisHeadProj e r).continuous.measurable.comp hV)).add
      (inrL2.continuous.measurable.comp hW)
  refine ⟨v_r, ?_⟩
  apply e.repr.injective
  ext n
  rw [e.repr_apply_apply, e.repr_apply_apply, real_inner_comm _ (e n), real_inner_comm _ (e n)]
  unfold covOp
  rw [inner_crossCovOp hV_lp hU₀_lp (e n) (1 : ℝ),
    inner_crossCovOp hV_lp hV_lp (e n) v_r]
  simp only [hmV, hmU, sub_zero, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
  let Vn : Ω → ℝ := fun ω ↦ ⟪V ω, e n⟫_ℝ
  have hVn_m : Measurable Vn := ((continuous_id.inner continuous_const).measurable).comp hV
  have hVn_lp : MemLp Vn 2 P := (innerSLFlip ℝ (e n)).comp_memLp' hV_lp
  have hvr_lp : MemLp (fun ω ↦ ⟪V ω, v_r⟫_ℝ) 2 P := (innerSLFlip ℝ v_r).comp_memLp' hV_lp
  by_cases hn : n < r
  · have hVn_sm : StronglyMeasurable[MeasurableSpace.comap VW inferInstance] Vn := by
      let L_n : WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) →L[ℝ] ℝ :=
        (EuclideanSpace.proj ⟨n, hn⟩ : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) ∘L
          WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin r)) H_W
      have hrw : Vn = L_n ∘ VW := by
        ext ω
        dsimp [Vn, L_n, VW]
        have hfst : WithLp.fstL 2 ℝ _ _ (inlL2 (basisHeadProj e r (V ω)) + inrL2 (W ω)) =
            basisHeadProj e r (V ω) := by simp [inlL2, inrL2]
        rw [hfst]
        exact (basisHeadProj_apply_ofLp e r (V ω) ⟨n, hn⟩).symm
      rw [hrw]
      exact L_n.continuous.measurable.stronglyMeasurable.comp_measurable (comap_measurable VW)
    have hpull := condExp_mul_of_stronglyMeasurable_left hVn_sm
      (hVn_lp.integrable_mul hU₀_lp) (hU₀_lp.integrable one_le_two)
    have hrhs_v : ∫ ω, ⟪V ω, e n⟫_ℝ * U₀ ω ∂P = ∫ ω, (Vn * U₀) ω ∂P := rfl
    rw [hrhs_v, ← integral_condExp hVW_m.comap_le (f := Vn * U₀),
      integral_congr_ae hpull]
    refine integral_congr_ae (hce_vr.mono fun ω hω ↦ ?_)
    dsimp only [Vn, Pi.mul_apply] at hω ⊢
    rw [hω]
  · have hle : r ≤ n := le_of_not_gt hn
    let k : ℕ := n - r
    have hCI_k : CondIndepRV P U₀ Vn VW := by
      have h1 := hCI.comp_right (measurable_pi_apply k)
      have hrk : r + k = n := Nat.add_sub_of_le hle
      have hVn_eq : (fun ω ↦ ⟪V ω, e (r + k)⟫_ℝ) = Vn := by simp [Vn, hrk]
      rw [hVn_eq] at h1
      let φ : (Fin r → ℝ) × H_W → WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) :=
        fun p ↦ inlL2 ((EuclideanSpace.equiv (Fin r) ℝ).symm p.1) + inrL2 p.2
      let ψ : WithLp 2 (EuclideanSpace ℝ (Fin r) × H_W) → (Fin r → ℝ) × H_W :=
        fun q ↦ ((EuclideanSpace.equiv (Fin r) ℝ) (WithLp.fstL 2 ℝ _ _ q), WithLp.sndL 2 ℝ _ _ q)
      have hφ : Measurable φ :=
        (inlL2.continuous.measurable.comp
          ((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp measurable_fst)).add
          (inrL2.continuous.measurable.comp measurable_snd)
      have hψ : Measurable ψ :=
        (((EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable.comp
          (WithLp.fstL 2 ℝ _ _).continuous.measurable).prodMk
          (WithLp.sndL 2 ℝ _ _).continuous.measurable)
      exact h1.of_mutual_cond hφ hψ
        (fun ω ↦ by
          dsimp [φ, VW]
          congr 2; apply WithLp.ofLp_injective; ext i; simp [basisHeadProj_apply_ofLp])
        (fun ω ↦ by
          refine Prod.ext (funext fun i ↦ ?_) ?_
          · dsimp [ψ, VW]
            have hfst : WithLp.fstL 2 ℝ _ _ (inlL2 (basisHeadProj e r (V ω)) + inrL2 (W ω)) =
                basisHeadProj e r (V ω) := by simp [inlL2, inrL2]
            rw [hfst]; simp [basisHeadProj_apply_ofLp]
          · dsimp [ψ, VW]; simp [inlL2, inrL2])
    have hmul_ce := condExp_mul_of_condIndepRV_real hU₀ hVn_m hVW_m
      (hU₀_lp.integrable one_le_two) (hVn_lp.integrable one_le_two)
      (hU₀_lp.integrable_mul hVn_lp) hCI_k
    have hpull_vr := condExp_mul_of_stronglyMeasurable_left hvr_sm
      (hvr_lp.integrable_mul hVn_lp) (hVn_lp.integrable one_le_two)
    have hrhs_eq : ∫ ω, ⟪V ω, e n⟫_ℝ * U₀ ω ∂P = ∫ ω, U₀ ω * Vn ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hlhs_eq : ∫ ω, ⟪V ω, e n⟫_ℝ * ⟪V ω, v_r⟫_ℝ ∂P =
        ∫ ω, ((fun ω' ↦ ⟪V ω', v_r⟫_ℝ) * Vn) ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hrhs_eq, hlhs_eq,
      ← integral_condExp hVW_m.comap_le (f := fun ω ↦ U₀ ω * Vn ω),
      ← integral_condExp hVW_m.comap_le (f := (fun ω ↦ ⟪V ω, v_r⟫_ℝ) * Vn),
      integral_congr_ae hmul_ce, integral_congr_ae hpull_vr]
    refine integral_congr_ae (hce_vr.mono fun ω hω ↦ ?_)
    dsimp only [Pi.mul_apply] at hω ⊢
    rw [hω]

/-- Concrete sequence $v_0 \in \ell^2(\mathbb{N}, \mathbb{R})$ with $(v_0)_k = (k + 1)^{-1}$. -/
private noncomputable def invSuccSeqL2 : SeqL2 :=
  seqL2Basis.repr.symm ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, by
    change Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
    have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.2 one_lt_two
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).2 hp2
    refine hshift.congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, Real.rpow_two, sq_abs, inv_pow]⟩

/-- Diagonal covariance operator $C_W = \mathrm{diag}((k+1)^{-2})$ on `SeqL2`. -/
private noncomputable def ceBaseCovCLM : SeqL2 →L[ℝ] SeqL2 :=
  hilbertBasisDiagCLM seqL2Basis (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹)

/-- Exponentially decaying diagonal operator $D = \mathrm{diag}(2^{-(k+1)})$ on `SeqL2`. -/
private noncomputable def ceDecayCLM : SeqL2 →L[ℝ] SeqL2 :=
  hilbertBasisDiagCLM seqL2Basis (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1))

private lemma ceBaseCov_props :
    ceBaseCovCLM.IsPositive ∧
    ceBaseCovCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      SeqL2 SeqL2).finiteSubmodule ∧
    LinearMap.ker ceBaseCovCLM.toLinearMap = ⊥ ∧
    ∀ k : ℕ, ceBaseCovCLM (seqL2Basis k) = (((k : ℝ) + 1) ^ 2)⁻¹ • seqL2Basis k := by
  let lam : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) ^ 2)⁻¹
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
  have hsum_abs : Summable (fun k : ℕ ↦ |lam k|) := by
    have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.2 one_lt_two
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).2 hp2
    refine hshift.congr fun k ↦ ?_
    rw [abs_of_pos (hlam_pos k)]
    dsimp [lam]; push_cast; rfl
  have hbdd : Memℓp lam ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (hlam_pos k)]
    dsimp [lam]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact inv_le_one_of_one_le₀ (by nlinarith)
  exact ⟨isPositive_hilbertBasisDiagCLM seqL2Basis fun k ↦ (hlam_pos k).le,
    hilbertBasisDiagCLM_mem_traceClass seqL2Basis hsum_abs,
    (ker_hilbertBasisDiagCLM_eq_bot_iff seqL2Basis hbdd).2 fun k ↦ (hlam_pos k).ne',
    fun k ↦ hilbertBasisDiagCLM_apply_basis seqL2Basis hbdd k⟩

private lemma ceDecay_props :
    IsSelfAdjoint ceDecayCLM ∧
    LinearMap.ker ceDecayCLM.toLinearMap = ⊥ ∧
    ∀ k : ℕ, ceDecayCLM (seqL2Basis k) = (((2 : ℝ)⁻¹) ^ (k + 1)) • seqL2Basis k := by
  let mu : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 1)
  have hmu_pos : ∀ k, 0 < mu k := fun k ↦ by dsimp [mu]; positivity
  have hbdd : Memℓp mu ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (hmu_pos k)]
    dsimp [mu]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨isSelfAdjoint_hilbertBasisDiagCLM seqL2Basis mu,
    (ker_hilbertBasisDiagCLM_eq_bot_iff seqL2Basis hbdd).2 fun k ↦ (hmu_pos k).ne',
    fun k ↦ hilbertBasisDiagCLM_apply_basis seqL2Basis hbdd k⟩

/-- No vector $v \in \mathrm{SeqL2}$ satisfies
$(D \circ C_W \circ D) v = (D \circ C_W) v_0$, because the $k$-th coordinate of $v$ would have to
equal $2^{k+1} / (k + 1) \ge 1$, violating square-summability. -/
private theorem not_exists_seqL2_cov_eq :
    ¬ ∃ v : SeqL2, (ceDecayCLM ∘L ceBaseCovCLM ∘L ceDecayCLM) v =
      (ceDecayCLM ∘L ceBaseCovCLM) invSuccSeqL2 := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, _, hCW_eig⟩ := ceBaseCov_props
  obtain ⟨hD_sa, _, hD_eig⟩ := ceDecay_props
  have hCW_sa : IsSelfAdjoint ceBaseCovCLM :=
    isSelfAdjoint_hilbertBasisDiagCLM seqL2Basis _
  have hcoord : ∀ k : ℕ, 1 ≤ ⟪v, seqL2Basis k⟫_ℝ ^ 2 := fun k ↦ by
    have hin := congrArg (fun u ↦ ⟪u, seqL2Basis k⟫_ℝ) hv
    dsimp only [comp_apply] at hin
    have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
    have hCW_adj : adjoint ceBaseCovCLM = ceBaseCovCLM := hCW_sa
    rw [← adjoint_inner_right, hD_adj, hD_eig k, inner_smul_right,
      ← adjoint_inner_right, hCW_adj, hCW_eig k, inner_smul_right,
      ← adjoint_inner_right, hD_adj, hD_eig k, inner_smul_right] at hin
    rw [← adjoint_inner_right, hD_adj, hD_eig k, inner_smul_right,
      ← adjoint_inner_right, hCW_adj, hCW_eig k, inner_smul_right] at hin
    have hv0_k : ⟪invSuccSeqL2, seqL2Basis k⟫_ℝ = ((k : ℝ) + 1)⁻¹ := by
      rw [real_inner_comm, ← seqL2Basis.repr_apply_apply]
      unfold invSuccSeqL2
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hv0_k] at hin
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hvk : ⟪v, seqL2Basis k⟫_ℝ = (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
      have h2 : ((2 : ℝ)⁻¹) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hk2 : (((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1) ^ 2 = 1 :=
        inv_mul_cancel₀ (pow_ne_zero 2 hk_pos.ne')
      have hcancel : (((2 : ℝ)⁻¹) ^ (k + 1) * ((((k : ℝ) + 1) ^ 2)⁻¹ *
          (((2 : ℝ)⁻¹) ^ (k + 1) * ⟪v, seqL2Basis k⟫_ℝ))) *
          ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2)) =
          ⟪v, seqL2Basis k⟫_ℝ := by
        calc (((2 : ℝ)⁻¹) ^ (k + 1) * ((((k : ℝ) + 1) ^ 2)⁻¹ *
              (((2 : ℝ)⁻¹) ^ (k + 1) * ⟪v, seqL2Basis k⟫_ℝ))) *
              ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2))
            = (((2 : ℝ)⁻¹) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) *
              (((2 : ℝ)⁻¹) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) *
              ((((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1) ^ 2) * ⟪v, seqL2Basis k⟫_ℝ := by ring
          _ = ⟪v, seqL2Basis k⟫_ℝ := by rw [h2, hk2]; ring
      have hrhs_mul : (((2 : ℝ)⁻¹) ^ (k + 1) * ((((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1)⁻¹)) *
          ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2)) =
          (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
        calc (((2 : ℝ)⁻¹) ^ (k + 1) * ((((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1)⁻¹)) *
              ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2))
            = (((2 : ℝ)⁻¹) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) *
              ((((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1) ^ 2) *
              ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1)⁻¹) := by ring
          _ = (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by rw [h2, hk2, div_eq_mul_inv]; ring
      rw [← hcancel, hin, hrhs_mul]
    rw [hvk]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk_pos, one_mul]
      have hnat : k + 1 ≤ 2 ^ (k + 1) :=
        (Nat.succ_le_of_lt k.lt_two_pow_self).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      exact_mod_cast hnat
    nlinarith
  have hsum : Summable (fun k : ℕ ↦ ⟪v, seqL2Basis k⟫_ℝ ^ 2) := by
    have h := (seqL2Basis.hasSum_inner_mul_inner v v).summable
    refine h.congr fun k ↦ ?_
    rw [real_inner_comm v (seqL2Basis k)]; ring
  have hlim := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 2 : ℝ) (by norm_num)
  have hdist := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
  linarith [hcoord N]

/-! ### Top-Level Construction for Lemma 4 Counterexample -/

private abbrev CE4Space : Type := WithLp 2 (E1 × E1) × SeqL2

private noncomputable def ce4Measure : Measure CE4Space :=
  (((hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1)).prod
    (hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1))).map
      (fun p : E1 × E1 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (E1 × E1)))).prod
    (hilbertGaussian 0 ceBaseCovCLM)

private noncomputable def ce4X (ω : CE4Space) : E1 :=
  WithLp.fstL 2 ℝ E1 E1 ω.1 + (innerSL ℝ invSuccSeqL2 ω.2) • e1Vec

private noncomputable def ce4Y (ω : CE4Space) : E1 :=
  WithLp.sndL 2 ℝ E1 E1 ω.1

private noncomputable def ce4Z (ω : CE4Space) : SeqL2 :=
  ceDecayCLM ω.2

private noncomputable def ce4JointCLM :
    WithLp 2 (WithLp 2 (E1 × E1) × SeqL2) →L[ℝ] WithLp 2 (WithLp 2 (E1 × E1) × SeqL2) :=
  inlL2 ∘L (inlL2 ∘L (WithLp.fstL 2 ℝ E1 E1 ∘L WithLp.fstL 2 ℝ _ _ +
      ((innerSL ℝ invSuccSeqL2).smulRight e1Vec) ∘L WithLp.sndL 2 ℝ _ _) +
    inrL2 ∘L WithLp.sndL 2 ℝ E1 E1 ∘L WithLp.fstL 2 ℝ _ _) +
    inrL2 ∘L ceDecayCLM ∘L WithLp.sndL 2 ℝ _ _

private lemma ce4JointCLM_ker_adjoint :
    LinearMap.ker (adjoint ce4JointCLM).toLinearMap = ⊥ := by
  obtain ⟨hD_sa, hD_ker, _⟩ := ceDecay_props
  rw [LinearMap.ker_eq_bot']
  intro q hq
  change adjoint ce4JointCLM q = 0 at hq
  let uX : E1 := WithLp.fstL 2 ℝ E1 E1 (WithLp.fstL 2 ℝ _ _ q)
  let uY : E1 := WithLp.sndL 2 ℝ E1 E1 (WithLp.fstL 2 ℝ _ _ q)
  let uZ : SeqL2 := WithLp.sndL 2 ℝ _ _ q
  have huXY : uX = 0 ∧ uY = 0 := by
    have hx : ∀ v : E1, ⟪uX, v⟫_ℝ = 0 := fun v ↦ by
      have hv : ⟪adjoint ce4JointCLM q, inlL2 (inlL2 v)⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hv
      have hTv : ce4JointCLM (inlL2 (inlL2 v)) = inlL2 (inlL2 v) := by
        apply (WithLp.equiv 2 _).injective; ext1
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce4JointCLM, inlL2, inrL2]
        · simp [ce4JointCLM, inlL2, inrL2]
      rw [hTv, ← adjoint_inner_left, adjoint_inlL2,
        ← adjoint_inner_left, adjoint_inlL2] at hv
      exact hv
    have hy : ∀ v : E1, ⟪uY, v⟫_ℝ = 0 := fun v ↦ by
      have hv : ⟪adjoint ce4JointCLM q, inlL2 (inrL2 v)⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hv
      have hTv : ce4JointCLM (inlL2 (inrL2 v)) = inlL2 (inrL2 v) := by
        apply (WithLp.equiv 2 _).injective; ext1
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce4JointCLM, inlL2, inrL2]
        · simp [ce4JointCLM, inlL2, inrL2]
      rw [hTv, ← adjoint_inner_left, adjoint_inlL2,
        ← adjoint_inner_left, adjoint_inrL2] at hv
      exact hv
    exact ⟨ext_inner_right ℝ fun v ↦ by rw [hx v, inner_zero_left],
      ext_inner_right ℝ fun v ↦ by rw [hy v, inner_zero_left]⟩
  have huZ : uZ = 0 := by
    have hz : ∀ w : SeqL2, ⟪ceDecayCLM uZ, w⟫_ℝ = 0 := fun w ↦ by
      have hw : ⟪adjoint ce4JointCLM q, inrL2 w⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hw
      have hTw : ce4JointCLM (inrL2 w) =
          inlL2 (inlL2 ((innerSL ℝ invSuccSeqL2 w) • e1Vec)) + inrL2 (ceDecayCLM w) := by
        apply (WithLp.equiv 2 _).injective; ext1
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce4JointCLM, inlL2, inrL2]
        · simp [ce4JointCLM, inlL2, inrL2]
      rw [hTw, inner_add_right, ← adjoint_inner_left, adjoint_inlL2,
        ← adjoint_inner_left, adjoint_inlL2] at hw
      change ⟪uX, (innerSL ℝ invSuccSeqL2 w) • e1Vec⟫_ℝ + ⟪q, inrL2 (ceDecayCLM w)⟫_ℝ = 0 at hw
      rw [huXY.1, inner_zero_left, zero_add, ← adjoint_inner_left, adjoint_inrL2] at hw
      change ⟪uZ, ceDecayCLM w⟫_ℝ = 0 at hw
      have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
      rwa [← hD_adj, adjoint_inner_right] at hw
    have hDuZ : ceDecayCLM uZ = 0 := ext_inner_right ℝ fun w ↦ by rw [hz w, inner_zero_left]
    exact (LinearMap.ker_eq_bot'.1 hD_ker) uZ hDuZ
  apply (WithLp.equiv 2 _).injective; ext1
  · apply (WithLp.equiv 2 _).injective; ext1
    · exact huXY.1
    · exact huXY.2
  · exact huZ

private lemma ce4_props :
    IsProbabilityMeasure ce4Measure ∧
    Measurable ce4X ∧ Measurable ce4Y ∧ Measurable ce4Z ∧
    IsGaussian (ce4Measure.map fun ω ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) ∧
    LinearMap.ker (covOp ce4Measure (fun ω ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2)))).toLinearMap = ⊥ ∧
    covOp ce4Measure ce4Z = ceDecayCLM ∘L ceBaseCovCLM ∘L ceDecayCLM ∧
    LinearMap.ker (covOp ce4Measure ce4Z).toLinearMap = ⊥ ∧
    ce4Measure[Prod.fst] = 0 ∧ ce4Measure[Prod.snd] = 0 ∧
    MemLp (Prod.fst : CE4Space → WithLp 2 (E1 × E1)) 2 ce4Measure ∧
    MemLp (Prod.snd : CE4Space → SeqL2) 2 ce4Measure ∧
    covOp ce4Measure (Prod.snd : CE4Space → SeqL2) = ceBaseCovCLM ∧
    crossCovOp ce4Measure (Prod.snd : CE4Space → SeqL2) (Prod.fst : CE4Space → WithLp 2 (E1 × E1)) =
      0 := by
  obtain ⟨hC1_pos, hC1_tc⟩ := idE1_pos_and_traceClass
  obtain ⟨hCW_pos, hCW_tc, hCW_ker, _⟩ := ceBaseCov_props
  obtain ⟨hD_sa, hD_ker, _⟩ := ceDecay_props
  let μ1 : Measure E1 := hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1)
  let μW : Measure SeqL2 := hilbertGaussian 0 ceBaseCovCLM
  have h12_G := isGaussian_prod_hilbert μ1 μ1
  let μ12 : Measure (WithLp 2 (E1 × E1)) :=
    (μ1.prod μ1).map (fun p : E1 × E1 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (E1 × E1)))
  have : IsGaussian μ12 := h12_G.1
  have h12_p := prod_hilbertGaussian_props μ1 μ1
    (integral_id_hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1))
    (integral_id_hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1))
  have hP_def : ce4Measure = μ12.prod μW := rfl
  have : IsProbabilityMeasure ce4Measure := by rw [hP_def]; infer_instance
  have hP_G := isGaussian_prod_hilbert μ12 μW
  have hP_p := prod_hilbertGaussian_props μ12 μW h12_p.2.2.2.2.2.2.1
    (integral_id_hilbertGaussian 0 ceBaseCovCLM)
  have hX : Measurable ce4X :=
    ((WithLp.fstL 2 ℝ E1 E1).continuous.measurable.comp measurable_fst).add
      (((innerSL ℝ invSuccSeqL2).continuous.measurable.comp measurable_snd).smul measurable_const)
  have hY : Measurable ce4Y := (WithLp.sndL 2 ℝ E1 E1).continuous.measurable.comp measurable_fst
  have hZ : Measurable ce4Z := ceDecayCLM.continuous.measurable.comp measurable_snd
  let B_raw : CE4Space → WithLp 2 (WithLp 2 (E1 × E1) × SeqL2) := fun ω ↦ inlL2 ω.1 + inrL2 ω.2
  have hB_m : Measurable B_raw :=
    (inlL2.continuous.measurable.comp measurable_fst).add
      (inrL2.continuous.measurable.comp measurable_snd)
  have : IsGaussian (ce4Measure.map B_raw) := by rw [hP_def]; exact hP_G.1
  have hJoint_eq : (fun ω : CE4Space ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) = fun ω ↦ ce4JointCLM (B_raw ω) + 0 := by
    ext ω; apply (WithLp.equiv 2 _).injective; ext1
    · apply (WithLp.equiv 2 _).injective
      ext <;> simp [ce4JointCLM, B_raw, ce4X, ce4Y, inlL2, inrL2]
    · simp [ce4JointCLM, B_raw, ce4Z, inlL2, inrL2]
  have hJoint_G : IsGaussian (ce4Measure.map fun ω ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) := by
    have h0 : (fun ω : CE4Space ↦
        (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
          WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) = fun ω ↦ ce4JointCLM (B_raw ω) := by
      simpa using hJoint_eq
    rw [h0]; exact isGaussian_map_clm_comp hB_m ce4JointCLM
  have hω1_lp : MemLp (Prod.fst : CE4Space → WithLp 2 (E1 × E1)) 2 ce4Measure := by
    rw [hP_def]; exact hP_p.1
  have hω2_lp : MemLp (Prod.snd : CE4Space → SeqL2) 2 ce4Measure := by
    rw [hP_def]; exact hP_p.2.1
  have hmω1 : ce4Measure[Prod.fst] = 0 := by rw [hP_def]; exact hP_p.2.2.1
  have hmω2 : ce4Measure[Prod.snd] = 0 := by rw [hP_def]; exact hP_p.2.2.2.1
  have hcov_ω2 : covOp ce4Measure (Prod.snd : CE4Space → SeqL2) = ceBaseCovCLM := by
    rw [hP_def, hP_p.2.2.2.2.2.1]
    exact centeredCovarianceOperator_hilbertGaussian 0 hCW_pos hCW_tc
  have hcov_ω1 : covOp ce4Measure (Prod.fst : CE4Space → WithLp 2 (E1 × E1)) =
      ContinuousLinearMap.id ℝ (WithLp 2 (E1 × E1)) := by
    rw [hP_def, hP_p.2.2.2.2.1, h12_p.2.2.2.2.2.2.2]
    have hc1 : centeredCovarianceOperator μ1 = ContinuousLinearMap.id ℝ E1 :=
      centeredCovarianceOperator_hilbertGaussian 0 hC1_pos hC1_tc
    rw [hc1]
    apply ContinuousLinearMap.ext; intro q
    apply (WithLp.equiv 2 _).injective; ext <;> simp [inlL2, inrL2]
  have hcc_12 : crossCovOp ce4Measure (Prod.fst : CE4Space → WithLp 2 (E1 × E1)) Prod.snd = 0 := by
    rw [hP_def]; exact hP_G.2.2.1
  have hcc_21 : crossCovOp ce4Measure (Prod.snd : CE4Space → SeqL2) Prod.fst = 0 := by
    rw [hP_def]; exact hP_G.2.2.2
  have hker_ω1 : LinearMap.ker
      (covOp ce4Measure (Prod.fst : CE4Space → WithLp 2 (E1 × E1))).toLinearMap = ⊥ := by
    rw [hcov_ω1, LinearMap.ker_eq_bot']; intro u hu; exact hu
  have hker_ω2 : LinearMap.ker
      (covOp ce4Measure (Prod.snd : CE4Space → SeqL2)).toLinearMap = ⊥ := by
    rwa [hcov_ω2]
  have hker_Braw : LinearMap.ker (covOp ce4Measure B_raw).toLinearMap = ⊥ :=
    ker_covOp_inl_add_inr_of_crossCov_zero hω1_lp hω2_lp hcc_12 hker_ω1 hker_ω2
  have hB_lp : MemLp B_raw 2 ce4Measure := memLp_inl_add_inr hω1_lp hω2_lp
  have hcov_joint : covOp ce4Measure (fun ω ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) =
      ce4JointCLM ∘L covOp ce4Measure B_raw ∘L adjoint ce4JointCLM := by
    unfold covOp; rw [hJoint_eq]; exact crossCovOp_affine hB_lp hB_lp ce4JointCLM ce4JointCLM 0 0
  have hker_joint : LinearMap.ker (covOp ce4Measure (fun ω ↦
      (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
        WithLp 2 (WithLp 2 (E1 × E1) × SeqL2)))).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    change covOp ce4Measure _ q = 0 at hq
    have hquad : ⟪covOp ce4Measure B_raw (adjoint ce4JointCLM q), adjoint ce4JointCLM q⟫_ℝ = 0 := by
      have h1 : ⟪covOp ce4Measure (fun ω ↦
          (inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω) : WithLp 2 (E1 × E1)) + inrL2 (ce4Z ω) :
            WithLp 2 (WithLp 2 (E1 × E1) × SeqL2))) q, q⟫_ℝ = 0 := by
        rw [hq, inner_zero_left]
      rw [hcov_joint, comp_apply, comp_apply, ← adjoint_inner_right] at h1; exact h1
    have hcent : covOp ce4Measure B_raw = centeredCovarianceOperator (ce4Measure.map B_raw) :=
      covOp_eq_centeredCovarianceOperator hB_lp
    have hTq0 : adjoint ce4JointCLM q = 0 := by
      by_contra hne
      have hker_c : LinearMap.ker
          (centeredCovarianceOperator (ce4Measure.map B_raw)).toLinearMap = ⊥ := by rwa [← hcent]
      have hpos :=
        (ker_centeredCovarianceOperator_eq_bot_iff (ce4Measure.map B_raw)).1 hker_c _ hne
      rw [← hcent] at hpos; linarith
    exact (LinearMap.ker_eq_bot'.1 ce4JointCLM_ker_adjoint) _ hTq0
  have hcov_Z : covOp ce4Measure ce4Z = ceDecayCLM ∘L ceBaseCovCLM ∘L ceDecayCLM := by
    unfold covOp
    have h := crossCovOp_affine hω2_lp hω2_lp ceDecayCLM ceDecayCLM 0 0
    have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
    have hz0 : (fun ω : CE4Space ↦ ceDecayCLM ω.2 + 0) = ce4Z := by ext ω; simp [ce4Z]
    rw [hz0, hD_adj, ← show covOp ce4Measure Prod.snd =
      crossCovOp ce4Measure Prod.snd Prod.snd from rfl, hcov_ω2] at h
    exact h
  have hker_Z : LinearMap.ker (covOp ce4Measure ce4Z).toLinearMap = ⊥ := by
    rw [hcov_Z, LinearMap.ker_eq_bot']
    intro u hu
    change ceDecayCLM (ceBaseCovCLM (ceDecayCLM u)) = 0 at hu
    exact (LinearMap.ker_eq_bot'.1 hD_ker) _
      ((LinearMap.ker_eq_bot'.1 hCW_ker) _ ((LinearMap.ker_eq_bot'.1 hD_ker) _ hu))
  exact ⟨inferInstance, hX, hY, hZ, hJoint_G, hker_joint, hcov_Z, hker_Z, hmω1, hmω2,
    hω1_lp, hω2_lp, hcov_ω2, hcc_21⟩

/-- **Counterexample to Unbounded-Range Lemma 4 (`article.tex:1935–1944`)**:
On the infinite-dimensional separable Hilbert space `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$),
there exists a probability space $(\Omega, P)$ and mean-zero jointly Gaussian random variables
$(X, Y, Z)$ on $\mathbb{R}^1 \times \mathbb{R}^1 \times \mathrm{SeqL2}$ whose **joint** covariance
operator (and hence $\mathrm{Cov}(Z)$) is injective, yet for **every** orthonormal basis
`e : HilbertBasis ℕ ℝ SeqL2` and **every** finite cutoff $r \in \mathbb{N}$ (not merely
$r = d_X + d_Y = 2$), $(X, Y)$ fails to be conditionally independent of
$(Z_{r+k})_{k \in \mathbb{N}}$ given $(Z_0, \dots, Z_{r-1})$. -/
theorem lemma4_unbounded_range_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → EuclideanSpace ℝ (Fin 1)) (Z : Ω → SeqL2),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      IsGaussian (P.map fun ω ↦
        (inlL2 (inlL2 (X ω) + inrL2 (Y ω) :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) + inrL2 (Z ω) :
          WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × SeqL2))) ∧
      LinearMap.ker (covOp P (fun ω ↦
        (inlL2 (inlL2 (X ω) + inrL2 (Y ω) :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) + inrL2 (Z ω) :
          WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
            SeqL2)))).toLinearMap = ⊥ ∧
      LinearMap.ker (covOp P Z).toLinearMap = ⊥ ∧
      ∀ (e : HilbertBasis ℕ ℝ SeqL2) (r : ℕ),
        ¬ CondIndepRV P (fun ω ↦ (X ω, Y ω))
          (fun ω (k : ℕ) ↦ ⟪Z ω, e (r + k)⟫_ℝ)
          (fun ω (i : Fin r) ↦ ⟪Z ω, e i⟫_ℝ) := by
  obtain ⟨hP_prob, hX, hY, hZ, hJoint_G, hker_joint, hcov_Z, hker_Z,
    hmω1, hmω2, hω1_lp, hω2_lp, hcov_ω2, hcc_21⟩ := ce4_props
  have : IsProbabilityMeasure ce4Measure := hP_prob
  obtain ⟨hD_sa, _, _⟩ := ceDecay_props
  refine ⟨CE4Space, inferInstance, ce4Measure, hP_prob, ce4X, ce4Y, ce4Z, hX, hY, hZ,
    hJoint_G, hker_joint, hker_Z, fun e r hCI ↦ ?_⟩
  let X₀ : CE4Space → ℝ := fun ω ↦ (ce4X ω).ofLp 0
  let W₀ : CE4Space → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  have hX₀_m : Measurable X₀ :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.measurable.comp hX
  have hW₀_m : Measurable W₀ := measurable_const
  have hCI_X₀ : CondIndepRV ce4Measure X₀ (fun ω (k : ℕ) ↦ ⟪ce4Z ω, e (r + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin r ↦ ⟪ce4Z ω, e i⟫_ℝ, W₀ ω)) := by
    have h1 := hCI.comp_left
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.measurable.comp measurable_fst)
    exact h1.of_mutual_cond (measurable_id.prodMk measurable_const) measurable_fst
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  let L_X₀ZW : WithLp 2 (WithLp 2 (E1 × E1) × SeqL2) →L[ℝ]
      WithLp 2 (ℝ × WithLp 2 (SeqL2 × EuclideanSpace ℝ (Fin 0))) :=
    inlL2 ∘L (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘L
      WithLp.fstL 2 ℝ E1 E1 ∘L WithLp.fstL 2 ℝ _ _ +
      inrL2 ∘L inlL2 ∘L WithLp.sndL 2 ℝ _ _
  have : IsGaussian (ce4Measure.map fun ω : CE4Space ↦
      (inlL2 (X₀ ω) + inrL2 (inlL2 (ce4Z ω) + inrL2 (W₀ ω) :
        WithLp 2 (SeqL2 × EuclideanSpace ℝ (Fin 0))) :
        WithLp 2 (ℝ × WithLp 2 (SeqL2 × EuclideanSpace ℝ (Fin 0))))) := by
    let J_all : CE4Space → WithLp 2 (WithLp 2 (E1 × E1) × SeqL2) := fun ω ↦
      inlL2 (inlL2 (ce4X ω) + inrL2 (ce4Y ω)) + inrL2 (ce4Z ω)
    have : IsGaussian (ce4Measure.map J_all) := hJoint_G
    have hJ_m : Measurable J_all :=
      (inlL2.continuous.measurable.comp
        ((inlL2.continuous.measurable.comp hX).add (inrL2.continuous.measurable.comp hY))).add
        (inrL2.continuous.measurable.comp hZ)
    have heq : (fun ω : CE4Space ↦
        (inlL2 (X₀ ω) + inrL2 (inlL2 (ce4Z ω) + inrL2 (W₀ ω) :
          WithLp 2 (SeqL2 × EuclideanSpace ℝ (Fin 0))) :
          WithLp 2 (ℝ × WithLp 2 (SeqL2 × EuclideanSpace ℝ (Fin 0))))) =
        fun ω ↦ L_X₀ZW (J_all ω) := by
      ext ω; apply (WithLp.equiv 2 _).injective; ext1
      · simp [L_X₀ZW, J_all, X₀, inlL2, inrL2, EuclideanSpace.proj]
      · apply (WithLp.equiv 2 _).injective; ext <;> simp [L_X₀ZW, J_all, W₀, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp hJ_m L_X₀ZW
  have hmZ : ce4Measure[ce4Z] = 0 := by
    have hz_eq : ce4Z = fun ω ↦ ceDecayCLM ω.2 := rfl
    rw [hz_eq, ceDecayCLM.integral_comp_comm (hω2_lp.integrable one_le_two), hmω2, map_zero]
  have hmX₀ : ce4Measure[X₀] = 0 := by
    let p1 : WithLp 2 (E1 × E1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘L WithLp.fstL 2 ℝ E1 E1
    have hX₀_eq : X₀ = fun ω ↦ p1 ω.1 + innerSL ℝ invSuccSeqL2 ω.2 := by
      ext ω; simp [X₀, ce4X, p1, e1Vec, EuclideanSpace.proj, EuclideanSpace.single]
    have hi1 : Integrable (fun ω : CE4Space ↦ p1 ω.1) ce4Measure :=
      (p1.comp_memLp' hω1_lp).integrable one_le_two
    have hi2 : Integrable (fun ω : CE4Space ↦ innerSL ℝ invSuccSeqL2 ω.2) ce4Measure :=
      ((innerSL ℝ invSuccSeqL2).comp_memLp' hω2_lp).integrable one_le_two
    rw [hX₀_eq, integral_add hi1 hi2,
      p1.integral_comp_comm (hω1_lp.integrable one_le_two),
      (innerSL ℝ invSuccSeqL2).integral_comp_comm (hω2_lp.integrable one_le_two),
      hmω1, hmω2, map_zero, map_zero, add_zero]
  have hmW₀ : ce4Measure[W₀] = 0 := by simp [W₀]
  have hkerW₀ : LinearMap.ker (covOp ce4Measure W₀).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro u _; exact Subsingleton.elim u 0
  have hcc_X₀W₀ : crossCovOp ce4Measure X₀ W₀ = 0 := by ext u; simp [Subsingleton.elim u 0]
  have hcc_ZW₀ : crossCovOp ce4Measure ce4Z W₀ = 0 := by ext u; simp [Subsingleton.elim u 0]
  obtain ⟨v, hv⟩ := mem_range_covOp_of_condIndep_basis hX₀_m hZ hW₀_m
    hmX₀ hmZ hmW₀ hker_Z hkerW₀ hcc_X₀W₀ hcc_ZW₀ e r hCI_X₀
  have hX₀_lp : MemLp X₀ 2 ce4Measure :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).comp_memLp'
      (((WithLp.fstL 2 ℝ E1 E1).comp_memLp' hω1_lp).add
        (((innerSL ℝ invSuccSeqL2).smulRight e1Vec).comp_memLp' hω2_lp))
  have hZ_lp : MemLp ce4Z 2 ce4Measure := ceDecayCLM.comp_memLp' hω2_lp
  have hcc_ZX₀ : crossCovOp ce4Measure ce4Z X₀ (1 : ℝ) =
      (ceDecayCLM ∘L ceBaseCovCLM) invSuccSeqL2 := by
    apply ext_inner_right ℝ; intro u
    rw [inner_crossCovOp hZ_lp hX₀_lp u (1 : ℝ)]
    simp only [hmZ, hmX₀, sub_zero, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
    have hsplit_int : (fun ω : CE4Space ↦ ⟪ce4Z ω, u⟫_ℝ * X₀ ω) =
        fun ω : CE4Space ↦ ⟪ce4Z ω, u⟫_ℝ * ((WithLp.fstL 2 ℝ E1 E1 ω.1).ofLp 0) +
          ⟪ce4Z ω, u⟫_ℝ * ⟪invSuccSeqL2, ω.2⟫_ℝ := by
      ext ω; simp [X₀, ce4X, e1Vec, EuclideanSpace.single, mul_add]
    have hu1_lp : MemLp (fun ω : CE4Space ↦ (WithLp.fstL 2 ℝ E1 E1 ω.1).ofLp 0) 2 ce4Measure :=
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘L
        WithLp.fstL 2 ℝ E1 E1).comp_memLp' hω1_lp
    have hu2_lp : MemLp (fun ω : CE4Space ↦ ⟪invSuccSeqL2, ω.2⟫_ℝ) 2 ce4Measure :=
      (innerSL ℝ invSuccSeqL2).comp_memLp' hω2_lp
    have hZu_lp : MemLp (fun ω : CE4Space ↦ ⟪ce4Z ω, u⟫_ℝ) 2 ce4Measure :=
      (innerSLFlip ℝ u).comp_memLp' hZ_lp
    have hi1 : Integrable
        (fun ω : CE4Space ↦ ⟪ce4Z ω, u⟫_ℝ * ((WithLp.fstL 2 ℝ E1 E1 ω.1).ofLp 0)) ce4Measure :=
      hZu_lp.integrable_mul hu1_lp
    have hi2 : Integrable
        (fun ω : CE4Space ↦ ⟪ce4Z ω, u⟫_ℝ * ⟪invSuccSeqL2, ω.2⟫_ℝ) ce4Measure :=
      hZu_lp.integrable_mul hu2_lp
    rw [hsplit_int, integral_add hi1 hi2]
    have hterm1 : ∫ ω : CE4Space, ⟪ce4Z ω, u⟫_ℝ * ((WithLp.fstL 2 ℝ E1 E1 ω.1).ofLp 0)
        ∂ce4Measure = 0 := by
      have hcc0 : crossCovOp ce4Measure ce4Z Prod.fst = 0 := by
        have h := crossCovOp_affine hω2_lp hω1_lp ceDecayCLM (ContinuousLinearMap.id ℝ _) 0 0
        have hz0 : (fun ω : CE4Space ↦ ceDecayCLM ω.2 + 0) = ce4Z := by ext ω; simp [ce4Z]
        have hf0 : (fun ω : CE4Space ↦ ContinuousLinearMap.id ℝ _ ω.1 + 0) = Prod.fst := by
          ext ω; simp
        rw [hz0, hf0, ContinuousLinearMap.adjoint_id, hcc_21] at h
        simpa using h
      have hin0 := inner_crossCovOp hZ_lp hω1_lp u (inlL2 e1Vec)
      simp only [hcc0, zero_apply, inner_zero_left, hmZ, hmω1, sub_zero] at hin0
      rw [hin0]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      congr 1; rw [← adjoint_inner_left, adjoint_inlL2]
      simp [e1Vec, PiLp.inner_apply, EuclideanSpace.single]
    rw [hterm1, zero_add]
    have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
    have hterm2 : ∫ ω : CE4Space, ⟪ce4Z ω, u⟫_ℝ * ⟪invSuccSeqL2, ω.2⟫_ℝ ∂ce4Measure =
        ⟪covOp ce4Measure Prod.snd invSuccSeqL2, ceDecayCLM u⟫_ℝ := by
      rw [show covOp ce4Measure Prod.snd = crossCovOp ce4Measure Prod.snd Prod.snd from rfl,
        inner_crossCovOp hω2_lp hω2_lp (ceDecayCLM u) invSuccSeqL2]
      simp only [hmω2, sub_zero]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      change ⟪ceDecayCLM ω.2, u⟫_ℝ * ⟪invSuccSeqL2, ω.2⟫_ℝ =
        ⟪ω.2, ceDecayCLM u⟫_ℝ * ⟪ω.2, invSuccSeqL2⟫_ℝ
      conv_lhs => rw [← hD_adj, adjoint_inner_left, real_inner_comm ω.2 invSuccSeqL2]
    rw [hterm2, hcov_ω2]
    conv_lhs => rw [← hD_adj]
    rw [adjoint_inner_right]; rfl
  rw [hcov_Z, hcc_ZX₀] at hv
  exact not_exists_seqL2_cov_eq ⟨v, hv⟩

/-! ### Top-Level Construction for Lemma 5 Counterexample -/

private abbrev CE5Space : Type := E1 × WithLp 2 (SeqL2 × SeqL2)

private noncomputable def ce5Measure : Measure CE5Space :=
  (hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1)).prod
    (((hilbertGaussian 0 ceBaseCovCLM).prod (hilbertGaussian 0 ceBaseCovCLM)).map
      (fun p : SeqL2 × SeqL2 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (SeqL2 × SeqL2))))

private noncomputable def ce5X (ω : CE5Space) : E1 :=
  ω.1 + (innerSL ℝ invSuccSeqL2 (WithLp.fstL 2 ℝ SeqL2 SeqL2 ω.2)) • e1Vec

private noncomputable def ce5Y (ω : CE5Space) : SeqL2 :=
  ceDecayCLM (WithLp.fstL 2 ℝ SeqL2 SeqL2 ω.2)

private noncomputable def ce5Z (ω : CE5Space) : SeqL2 :=
  WithLp.sndL 2 ℝ SeqL2 SeqL2 ω.2

private noncomputable def ce5JointCLM :
    WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ] WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) :=
  inlL2 ∘L (WithLp.fstL 2 ℝ E1 _ +
      ((innerSL ℝ invSuccSeqL2).smulRight e1Vec) ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 ∘L
        WithLp.sndL 2 ℝ E1 _) +
    inrL2 ∘L (inlL2 ∘L ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 +
      inrL2 ∘L WithLp.sndL 2 ℝ SeqL2 SeqL2) ∘L WithLp.sndL 2 ℝ E1 _

private lemma ce5JointCLM_ker_adjoint :
    LinearMap.ker (adjoint ce5JointCLM).toLinearMap = ⊥ := by
  obtain ⟨hD_sa, hD_ker, _⟩ := ceDecay_props
  rw [LinearMap.ker_eq_bot']
  intro q hq
  change adjoint ce5JointCLM q = 0 at hq
  let uX : E1 := WithLp.fstL 2 ℝ E1 _ q
  let uY : SeqL2 := WithLp.fstL 2 ℝ SeqL2 SeqL2 (WithLp.sndL 2 ℝ E1 _ q)
  let uZ : SeqL2 := WithLp.sndL 2 ℝ SeqL2 SeqL2 (WithLp.sndL 2 ℝ E1 _ q)
  have huX : uX = 0 := by
    have hx : ∀ v : E1, ⟪uX, v⟫_ℝ = 0 := fun v ↦ by
      have hv : ⟪adjoint ce5JointCLM q, inlL2 v⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hv
      have hTv : ce5JointCLM (inlL2 v) = inlL2 v := by
        apply (WithLp.equiv 2 _).injective; ext1
        · simp [ce5JointCLM, inlL2, inrL2]
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce5JointCLM, inlL2, inrL2]
      rw [hTv, ← adjoint_inner_left, adjoint_inlL2] at hv; exact hv
    exact ext_inner_right ℝ fun v ↦ by rw [hx v, inner_zero_left]
  have huY : uY = 0 := by
    have hy : ∀ w : SeqL2, ⟪ceDecayCLM uY, w⟫_ℝ = 0 := fun w ↦ by
      have hw : ⟪adjoint ce5JointCLM q, inrL2 (inlL2 w)⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hw
      have hTw : ce5JointCLM (inrL2 (inlL2 w)) =
          inlL2 ((innerSL ℝ invSuccSeqL2 w) • e1Vec) + inrL2 (inlL2 (ceDecayCLM w)) := by
        apply (WithLp.equiv 2 _).injective; ext1
        · simp [ce5JointCLM, inlL2, inrL2]
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce5JointCLM, inlL2, inrL2]
      rw [hTw, inner_add_right, ← adjoint_inner_left, adjoint_inlL2] at hw
      change ⟪uX, (innerSL ℝ invSuccSeqL2 w) • e1Vec⟫_ℝ +
        ⟪q, inrL2 (inlL2 (ceDecayCLM w))⟫_ℝ = 0 at hw
      rw [huX, inner_zero_left, zero_add, ← adjoint_inner_left, adjoint_inrL2,
        ← adjoint_inner_left, adjoint_inlL2] at hw
      change ⟪uY, ceDecayCLM w⟫_ℝ = 0 at hw
      have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
      rwa [← hD_adj, adjoint_inner_right] at hw
    have hDuY : ceDecayCLM uY = 0 := ext_inner_right ℝ fun w ↦ by rw [hy w, inner_zero_left]
    exact (LinearMap.ker_eq_bot'.1 hD_ker) uY hDuY
  have huZ : uZ = 0 := by
    have hz : ∀ w : SeqL2, ⟪uZ, w⟫_ℝ = 0 := fun w ↦ by
      have hw : ⟪adjoint ce5JointCLM q, inrL2 (inrL2 w)⟫_ℝ = 0 := by rw [hq, inner_zero_left]
      rw [adjoint_inner_left] at hw
      have hTw : ce5JointCLM (inrL2 (inrL2 w)) = inrL2 (inrL2 w) := by
        apply (WithLp.equiv 2 _).injective; ext1
        · simp [ce5JointCLM, inlL2, inrL2]
        · apply (WithLp.equiv 2 _).injective; ext <;> simp [ce5JointCLM, inlL2, inrL2]
      rw [hTw, ← adjoint_inner_left, adjoint_inrL2,
        ← adjoint_inner_left, adjoint_inrL2] at hw
      exact hw
    exact ext_inner_right ℝ fun w ↦ by rw [hz w, inner_zero_left]
  apply (WithLp.equiv 2 _).injective; ext1
  · exact huX
  · apply (WithLp.equiv 2 _).injective; ext1
    · exact huY
    · exact huZ

private lemma ce5_props :
    IsProbabilityMeasure ce5Measure ∧
    Measurable ce5X ∧ Measurable ce5Y ∧ Measurable ce5Z ∧
    IsGaussian (ce5Measure.map fun ω ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) ∧
    LinearMap.ker (covOp ce5Measure (fun ω ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2))))).toLinearMap = ⊥ ∧
    LinearMap.ker (covOp ce5Measure (fun ω ↦
      (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)))).toLinearMap = ⊥ ∧
    covOp ce5Measure ce5Y = ceDecayCLM ∘L ceBaseCovCLM ∘L ceDecayCLM ∧
    covOp ce5Measure ce5Z = ceBaseCovCLM ∧
    LinearMap.ker (covOp ce5Measure ce5Y).toLinearMap = ⊥ ∧
    LinearMap.ker (covOp ce5Measure ce5Z).toLinearMap = ⊥ ∧
    crossCovOp ce5Measure ce5Y ce5Z = 0 ∧
    ce5Measure[Prod.fst] = 0 ∧ ce5Measure[Prod.snd] = 0 ∧
    MemLp (Prod.fst : CE5Space → E1) 2 ce5Measure ∧
    MemLp (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2)) 2 ce5Measure ∧
    covOp ce5Measure (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2)) =
      inlL2 ∘L ceBaseCovCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 +
        inrL2 ∘L ceBaseCovCLM ∘L WithLp.sndL 2 ℝ SeqL2 SeqL2 ∧
    crossCovOp ce5Measure (Prod.fst : CE5Space → E1)
      (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2)) = 0 := by
  obtain ⟨hC1_pos, hC1_tc⟩ := idE1_pos_and_traceClass
  obtain ⟨hCW_pos, hCW_tc, hCW_ker, _⟩ := ceBaseCov_props
  obtain ⟨hD_sa, hD_ker, _⟩ := ceDecay_props
  let μ1 : Measure E1 := hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1)
  let μW : Measure SeqL2 := hilbertGaussian 0 ceBaseCovCLM
  have hW2_G := isGaussian_prod_hilbert μW μW
  let μW2 : Measure (WithLp 2 (SeqL2 × SeqL2)) :=
    (μW.prod μW).map (fun p : SeqL2 × SeqL2 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (SeqL2 × SeqL2)))
  have : IsGaussian μW2 := hW2_G.1
  have hW2_p := prod_hilbertGaussian_props μW μW
    (integral_id_hilbertGaussian 0 ceBaseCovCLM)
    (integral_id_hilbertGaussian 0 ceBaseCovCLM)
  have hP_def : ce5Measure = μ1.prod μW2 := rfl
  have : IsProbabilityMeasure ce5Measure := by rw [hP_def]; infer_instance
  have hP_G := isGaussian_prod_hilbert μ1 μW2
  have hP_p := prod_hilbertGaussian_props μ1 μW2
    (integral_id_hilbertGaussian 0 (ContinuousLinearMap.id ℝ E1))
    hW2_p.2.2.2.2.2.2.1
  have hX : Measurable ce5X :=
    measurable_fst.add
      ((((innerSL ℝ invSuccSeqL2).comp (WithLp.fstL 2 ℝ SeqL2 SeqL2)).continuous.measurable.comp
        measurable_snd).smul measurable_const)
  have hY : Measurable ce5Y :=
    (ceDecayCLM.comp (WithLp.fstL 2 ℝ SeqL2 SeqL2)).continuous.measurable.comp measurable_snd
  have hZ : Measurable ce5Z :=
    (WithLp.sndL 2 ℝ SeqL2 SeqL2).continuous.measurable.comp measurable_snd
  let B_raw : CE5Space → WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) := fun ω ↦ inlL2 ω.1 + inrL2 ω.2
  have hB_m : Measurable B_raw :=
    (inlL2.continuous.measurable.comp measurable_fst).add
      (inrL2.continuous.measurable.comp measurable_snd)
  have : IsGaussian (ce5Measure.map B_raw) := by rw [hP_def]; exact hP_G.1
  have hJoint_eq : (fun ω : CE5Space ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) = fun ω ↦ ce5JointCLM (B_raw ω) + 0 := by
    ext ω; apply (WithLp.equiv 2 _).injective; ext1
    · simp [ce5JointCLM, B_raw, ce5X, inlL2, inrL2]
    · apply (WithLp.equiv 2 _).injective
      ext <;> simp [ce5JointCLM, B_raw, ce5Y, ce5Z, inlL2, inrL2]
  have hJoint_G : IsGaussian (ce5Measure.map fun ω ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) := by
    have h0 : (fun ω : CE5Space ↦
        (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
          WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) = fun ω ↦ ce5JointCLM (B_raw ω) := by
      simpa using hJoint_eq
    rw [h0]; exact isGaussian_map_clm_comp hB_m ce5JointCLM
  have hω1_lp : MemLp (Prod.fst : CE5Space → E1) 2 ce5Measure := by rw [hP_def]; exact hP_p.1
  have hω2_lp : MemLp (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2)) 2 ce5Measure := by
    rw [hP_def]; exact hP_p.2.1
  have hmω1 : ce5Measure[Prod.fst] = 0 := by rw [hP_def]; exact hP_p.2.2.1
  have hmω2 : ce5Measure[Prod.snd] = 0 := by rw [hP_def]; exact hP_p.2.2.2.1
  have hcov_ω1 : covOp ce5Measure (Prod.fst : CE5Space → E1) = ContinuousLinearMap.id ℝ E1 := by
    rw [hP_def, hP_p.2.2.2.2.1]
    exact centeredCovarianceOperator_hilbertGaussian 0 hC1_pos hC1_tc
  have hcov_ω2 : covOp ce5Measure (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2)) =
      inlL2 ∘L ceBaseCovCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 +
        inrL2 ∘L ceBaseCovCLM ∘L WithLp.sndL 2 ℝ SeqL2 SeqL2 := by
    rw [hP_def, hP_p.2.2.2.2.2.1, hW2_p.2.2.2.2.2.2.2]
    have hcW : centeredCovarianceOperator μW = ceBaseCovCLM :=
      centeredCovarianceOperator_hilbertGaussian 0 hCW_pos hCW_tc
    rw [hcW]
  have hcc_12 : crossCovOp ce5Measure (Prod.fst : CE5Space → E1) Prod.snd = 0 := by
    rw [hP_def]; exact hP_G.2.2.1
  have hker_ω1 : LinearMap.ker (covOp ce5Measure (Prod.fst : CE5Space → E1)).toLinearMap = ⊥ := by
    rw [hcov_ω1, LinearMap.ker_eq_bot']; intro u hu; exact hu
  have hker_ω2 : LinearMap.ker
      (covOp ce5Measure (Prod.snd : CE5Space → WithLp 2 (SeqL2 × SeqL2))).toLinearMap = ⊥ := by
    rw [hcov_ω2, LinearMap.ker_eq_bot']
    intro p hp
    change ((inlL2 ∘L ceBaseCovCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 +
      inrL2 ∘L ceBaseCovCLM ∘L WithLp.sndL 2 ℝ SeqL2 SeqL2 :
        WithLp 2 (SeqL2 × SeqL2) →L[ℝ] WithLp 2 (SeqL2 × SeqL2))) p = 0 at hp
    have hp1 : ceBaseCovCLM (WithLp.fstL 2 ℝ SeqL2 SeqL2 p) = 0 := by
      have := congrArg (WithLp.fstL 2 ℝ SeqL2 SeqL2) hp; simpa [inlL2, inrL2] using this
    have hp2 : ceBaseCovCLM (WithLp.sndL 2 ℝ SeqL2 SeqL2 p) = 0 := by
      have := congrArg (WithLp.sndL 2 ℝ SeqL2 SeqL2) hp; simpa [inlL2, inrL2] using this
    apply (WithLp.equiv 2 _).injective; ext1
    · exact (LinearMap.ker_eq_bot'.1 hCW_ker) _ hp1
    · exact (LinearMap.ker_eq_bot'.1 hCW_ker) _ hp2
  have hker_Braw : LinearMap.ker (covOp ce5Measure B_raw).toLinearMap = ⊥ :=
    ker_covOp_inl_add_inr_of_crossCov_zero hω1_lp hω2_lp hcc_12 hker_ω1 hker_ω2
  have hB_lp : MemLp B_raw 2 ce5Measure := memLp_inl_add_inr hω1_lp hω2_lp
  have hcov_joint : covOp ce5Measure (fun ω ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) =
      ce5JointCLM ∘L covOp ce5Measure B_raw ∘L adjoint ce5JointCLM := by
    unfold covOp; rw [hJoint_eq]; exact crossCovOp_affine hB_lp hB_lp ce5JointCLM ce5JointCLM 0 0
  have hker_joint : LinearMap.ker (covOp ce5Measure (fun ω ↦
      (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2))))).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    change covOp ce5Measure _ q = 0 at hq
    have hquad : ⟪covOp ce5Measure B_raw (adjoint ce5JointCLM q), adjoint ce5JointCLM q⟫_ℝ = 0 := by
      have h1 : ⟪covOp ce5Measure (fun ω ↦
          (inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
            WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)))) q, q⟫_ℝ = 0 := by
        rw [hq, inner_zero_left]
      rw [hcov_joint, comp_apply, comp_apply, ← adjoint_inner_right] at h1; exact h1
    have hcent : covOp ce5Measure B_raw = centeredCovarianceOperator (ce5Measure.map B_raw) :=
      covOp_eq_centeredCovarianceOperator hB_lp
    have hTq0 : adjoint ce5JointCLM q = 0 := by
      by_contra hne
      have hker_c : LinearMap.ker
          (centeredCovarianceOperator (ce5Measure.map B_raw)).toLinearMap = ⊥ := by rwa [← hcent]
      have hpos :=
        (ker_centeredCovarianceOperator_eq_bot_iff (ce5Measure.map B_raw)).1 hker_c _ hne
      rw [← hcent] at hpos; linarith
    exact (LinearMap.ker_eq_bot'.1 ce5JointCLM_ker_adjoint) _ hTq0
  have hcov_Y : covOp ce5Measure ce5Y = ceDecayCLM ∘L ceBaseCovCLM ∘L ceDecayCLM := by
    unfold covOp
    have h := crossCovOp_affine hω2_lp hω2_lp
      (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2)
      (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) 0 0
    have hD_adj : adjoint ceDecayCLM = ceDecayCLM := hD_sa
    have hadj : adjoint (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) =
        inlL2 ∘L ceDecayCLM := by rw [adjoint_comp, adjoint_fstL2, hD_adj]
    rw [← show covOp ce5Measure Prod.snd = crossCovOp ce5Measure Prod.snd Prod.snd from rfl] at h
    have hy0 : (fun ω : CE5Space ↦
        (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) ω.2 + 0) = ce5Y := by
      ext ω; simp [ce5Y]
    rw [hy0, hadj, hcov_ω2] at h; rw [h]
    apply ContinuousLinearMap.ext; intro u; simp [inlL2, inrL2]
  have hcov_Z : covOp ce5Measure ce5Z = ceBaseCovCLM := by
    unfold covOp
    have h := crossCovOp_affine hω2_lp hω2_lp
      (WithLp.sndL 2 ℝ SeqL2 SeqL2) (WithLp.sndL 2 ℝ SeqL2 SeqL2) 0 0
    rw [← show covOp ce5Measure Prod.snd = crossCovOp ce5Measure Prod.snd Prod.snd from rfl] at h
    have hz0 : (fun ω : CE5Space ↦ WithLp.sndL 2 ℝ SeqL2 SeqL2 ω.2 + 0) = ce5Z := by
      ext ω; simp [ce5Z]
    rw [hz0, adjoint_sndL2, hcov_ω2] at h; rw [h]
    apply ContinuousLinearMap.ext; intro u; simp [inlL2, inrL2]
  have hker_Y : LinearMap.ker (covOp ce5Measure ce5Y).toLinearMap = ⊥ := by
    rw [hcov_Y, LinearMap.ker_eq_bot']
    intro u hu
    change ceDecayCLM (ceBaseCovCLM (ceDecayCLM u)) = 0 at hu
    exact (LinearMap.ker_eq_bot'.1 hD_ker) _
      ((LinearMap.ker_eq_bot'.1 hCW_ker) _ ((LinearMap.ker_eq_bot'.1 hD_ker) _ hu))
  have hker_Z : LinearMap.ker (covOp ce5Measure ce5Z).toLinearMap = ⊥ := by rwa [hcov_Z]
  have hcc_YZ : crossCovOp ce5Measure ce5Y ce5Z = 0 := by
    have h := crossCovOp_affine hω2_lp hω2_lp
      (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) (WithLp.sndL 2 ℝ SeqL2 SeqL2) 0 0
    rw [← show covOp ce5Measure Prod.snd = crossCovOp ce5Measure Prod.snd Prod.snd from rfl] at h
    have hy0 : (fun ω : CE5Space ↦
        (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) ω.2 + 0) = ce5Y := by
      ext ω; simp [ce5Y]
    have hz0 : (fun ω : CE5Space ↦ WithLp.sndL 2 ℝ SeqL2 SeqL2 ω.2 + 0) = ce5Z := by
      ext ω; simp [ce5Z]
    rw [hy0, hz0, adjoint_sndL2, hcov_ω2] at h; rw [h]
    apply ContinuousLinearMap.ext; intro u; simp [inlL2, inrL2]
  have hY_lp : MemLp ce5Y 2 ce5Measure :=
    (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2).comp_memLp' hω2_lp
  have hZ_lp : MemLp ce5Z 2 ce5Measure := (WithLp.sndL 2 ℝ SeqL2 SeqL2).comp_memLp' hω2_lp
  have hker_YZ : LinearMap.ker
      (covOp ce5Measure (fun ω ↦
        (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)))).toLinearMap = ⊥ :=
    ker_covOp_inl_add_inr_of_crossCov_zero hY_lp hZ_lp hcc_YZ hker_Y hker_Z
  exact ⟨inferInstance, hX, hY, hZ, hJoint_G, hker_joint, hker_YZ, hcov_Y, hcov_Z,
    hker_Y, hker_Z, hcc_YZ, hmω1, hmω2, hω1_lp, hω2_lp, hcov_ω2, hcc_12⟩

/-- **Counterexample to Unbounded-Range Lemma 5 (`article.tex:2004–2011`)**:
On `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$), there exists a probability space $(\Omega, P)$ and
mean-zero jointly Gaussian random variables $(X, Y, Z)$ on
$\mathbb{R}^1 \times \mathrm{SeqL2} \times \mathrm{SeqL2}$ whose **joint** covariance operator
(and hence $\mathrm{Cov}((Y, Z))$) is injective, yet for **every** orthonormal basis
`e : HilbertBasis ℕ ℝ SeqL2` and **every** finite cutoff $r \in \mathbb{N}$ (not merely
$r = d_X = 1$), $X$ fails to be conditionally independent of $(Y_{r+k})_{k \in \mathbb{N}}$ given
$((Y_0, \dots, Y_{r-1}), Z)$. -/
theorem lemma5_unbounded_range_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y Z : Ω → SeqL2),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      IsGaussian (P.map fun ω ↦
        (inlL2 (X ω) + inrL2 (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)))) ∧
      LinearMap.ker (covOp P (fun ω ↦
        (inlL2 (X ω) + inrL2 (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2))))).toLinearMap = ⊥ ∧
      LinearMap.ker (covOp P (fun ω ↦
        (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (SeqL2 × SeqL2)))).toLinearMap = ⊥ ∧
      ∀ (e : HilbertBasis ℕ ℝ SeqL2) (r : ℕ),
        ¬ CondIndepRV P X
          (fun ω (k : ℕ) ↦ ⟪Y ω, e (r + k)⟫_ℝ)
          (fun ω ↦ (fun i : Fin r ↦ ⟪Y ω, e i⟫_ℝ, Z ω)) := by
  obtain ⟨hP_prob, hX, hY, hZ, hJoint_G, hker_joint, hker_YZ, hcov_Y, _,
    hker_Y, hker_Z, hcc_YZ, hmω1, hmω2, hω1_lp, hω2_lp, hcov_ω2, hcc_12⟩ := ce5_props
  have : IsProbabilityMeasure ce5Measure := hP_prob
  refine ⟨CE5Space, inferInstance, ce5Measure, hP_prob, ce5X, ce5Y, ce5Z, hX, hY, hZ,
    hJoint_G, hker_joint, hker_YZ, fun e r hCI ↦ ?_⟩
  let X₀ : CE5Space → ℝ := fun ω ↦ (ce5X ω).ofLp 0
  have hX₀_m : Measurable X₀ :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.measurable.comp hX
  have hCI_X₀ : CondIndepRV ce5Measure X₀
      (fun ω (k : ℕ) ↦ ⟪ce5Y ω, e (r + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin r ↦ ⟪ce5Y ω, e i⟫_ℝ, ce5Z ω)) :=
    hCI.comp_left (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.measurable
  let L_X₀YZ : WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ]
      WithLp 2 (ℝ × WithLp 2 (SeqL2 × SeqL2)) :=
    inlL2 ∘L (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘L WithLp.fstL 2 ℝ E1 _ +
      inrL2 ∘L WithLp.sndL 2 ℝ E1 _
  have : IsGaussian (ce5Measure.map fun ω : CE5Space ↦
      (inlL2 (X₀ ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
        WithLp 2 (ℝ × WithLp 2 (SeqL2 × SeqL2)))) := by
    let J_all : CE5Space → WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) := fun ω ↦
      inlL2 (ce5X ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω))
    have : IsGaussian (ce5Measure.map J_all) := hJoint_G
    have hJ_m : Measurable J_all :=
      (inlL2.continuous.measurable.comp hX).add
        (inrL2.continuous.measurable.comp
          ((inlL2.continuous.measurable.comp hY).add (inrL2.continuous.measurable.comp hZ)))
    have heq : (fun ω : CE5Space ↦
        (inlL2 (X₀ ω) + inrL2 (inlL2 (ce5Y ω) + inrL2 (ce5Z ω) : WithLp 2 (SeqL2 × SeqL2)) :
          WithLp 2 (ℝ × WithLp 2 (SeqL2 × SeqL2)))) = fun ω ↦ L_X₀YZ (J_all ω) := by
      ext ω; apply (WithLp.equiv 2 _).injective
      ext <;> simp [L_X₀YZ, J_all, X₀, inlL2, inrL2, EuclideanSpace.proj]
    rw [heq]; exact isGaussian_map_clm_comp hJ_m L_X₀YZ
  have hmY : ce5Measure[ce5Y] = 0 := by
    have hY_eq : ce5Y = fun ω ↦ (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) ω.2 := rfl
    rw [hY_eq, (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2).integral_comp_comm
      (hω2_lp.integrable one_le_two), hmω2, map_zero]
  have hmZ : ce5Measure[ce5Z] = 0 := by
    have hZ_eq : ce5Z = fun ω ↦ (WithLp.sndL 2 ℝ SeqL2 SeqL2) ω.2 := rfl
    rw [hZ_eq, (WithLp.sndL 2 ℝ SeqL2 SeqL2).integral_comp_comm (hω2_lp.integrable one_le_two),
      hmω2, map_zero]
  have hmX₀ : ce5Measure[X₀] = 0 := by
    let p2 : WithLp 2 (SeqL2 × SeqL2) →L[ℝ] ℝ :=
      (innerSL ℝ invSuccSeqL2).comp (WithLp.fstL 2 ℝ SeqL2 SeqL2)
    have hX₀_eq : X₀ = fun ω ↦ (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ω.1 + p2 ω.2 := by
      ext ω; simp [X₀, ce5X, p2, e1Vec, EuclideanSpace.proj, EuclideanSpace.single]
    have hi1 : Integrable (fun ω : CE5Space ↦
        (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ω.1) ce5Measure :=
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).comp_memLp' hω1_lp).integrable one_le_two
    have hi2 : Integrable (fun ω : CE5Space ↦ p2 ω.2) ce5Measure :=
      (p2.comp_memLp' hω2_lp).integrable one_le_two
    rw [hX₀_eq, integral_add hi1 hi2,
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).integral_comp_comm
        (hω1_lp.integrable one_le_two),
      p2.integral_comp_comm (hω2_lp.integrable one_le_two),
      hmω1, hmω2, map_zero, map_zero, add_zero]
  let B_raw : CE5Space → WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) := fun ω ↦ inlL2 ω.1 + inrL2 ω.2
  have hB_lp : MemLp B_raw 2 ce5Measure := memLp_inl_add_inr hω1_lp hω2_lp
  have hcov_Braw : covOp ce5Measure B_raw =
      inlL2 ∘L covOp ce5Measure Prod.fst ∘L WithLp.fstL 2 ℝ E1 _ +
        inrL2 ∘L covOp ce5Measure Prod.snd ∘L WithLp.sndL 2 ℝ E1 _ :=
    covOp_inl_add_inr_of_crossCov_zero hω1_lp hω2_lp hcc_12
  let L_X₀B : WithLp 2 (E1 × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) ∘L
      WithLp.fstL 2 ℝ E1 (WithLp 2 (SeqL2 × SeqL2)) +
      ((innerSL ℝ invSuccSeqL2) ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) ∘L
        WithLp.sndL 2 ℝ E1 (WithLp 2 (SeqL2 × SeqL2))
  have hB_X₀ : X₀ = fun ω ↦ L_X₀B (B_raw ω) + 0 := by
    ext ω
    simp [X₀, ce5X, L_X₀B, B_raw, e1Vec, inlL2, inrL2, EuclideanSpace.proj, EuclideanSpace.single]
  have hcc_X₀Z : crossCovOp ce5Measure X₀ ce5Z = 0 := by
    have hZ_eq : ce5Z = fun ω ↦
        (WithLp.sndL 2 ℝ SeqL2 SeqL2 ∘L WithLp.sndL 2 ℝ E1 _) (B_raw ω) + 0 := by
      ext ω; simp [ce5Z, B_raw, inlL2, inrL2]
    rw [hB_X₀, hZ_eq, crossCovOp_affine hB_lp hB_lp,
      ← show covOp ce5Measure B_raw = crossCovOp ce5Measure B_raw B_raw from rfl]
    have hadjZ : adjoint (WithLp.sndL 2 ℝ SeqL2 SeqL2 ∘L WithLp.sndL 2 ℝ E1 _) =
        inrL2 ∘L inrL2 := by rw [adjoint_comp, adjoint_sndL2, adjoint_sndL2]
    rw [hadjZ, hcov_Braw, hcov_ω2]
    apply ContinuousLinearMap.ext; intro u
    simp [L_X₀B, inlL2, inrL2]
  obtain ⟨v, hv⟩ := mem_range_covOp_of_condIndep_basis hX₀_m hY hZ
    hmX₀ hmY hmZ hker_Y hker_Z hcc_X₀Z hcc_YZ e r hCI_X₀
  have hcc_YX₀ : crossCovOp ce5Measure ce5Y X₀ (1 : ℝ) =
      (ceDecayCLM ∘L ceBaseCovCLM) invSuccSeqL2 := by
    have hB_Y : ce5Y = fun ω ↦ (ceDecayCLM ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2 ∘L
        WithLp.sndL 2 ℝ E1 _) (B_raw ω) + 0 := by
      ext ω; simp [ce5Y, B_raw, inlL2, inrL2]
    rw [hB_Y, hB_X₀, crossCovOp_affine hB_lp hB_lp,
      ← show covOp ce5Measure B_raw = crossCovOp ce5Measure B_raw B_raw from rfl]
    have hadjX : adjoint L_X₀B (1 : ℝ) = inlL2 e1Vec + inrL2 (inlL2 invSuccSeqL2) := by
      apply ext_inner_left ℝ; intro q
      dsimp only [L_X₀B]
      rw [adjoint_inner_right, inner_add_right,
        ← adjoint_inner_left, adjoint_inlL2,
        ← adjoint_inner_left, adjoint_inrL2,
        ← adjoint_inner_left, adjoint_inlL2]
      dsimp
      simp [RCLike.inner_apply, EuclideanSpace.proj, e1Vec, PiLp.inner_apply,
        EuclideanSpace.single, real_inner_comm]
    dsimp only [comp_apply]
    rw [hadjX, hcov_Braw, hcov_ω2]
    simp [inlL2, inrL2]
  rw [hcov_Y, hcc_YX₀] at hv
  exact not_exists_seqL2_cov_eq ⟨v, hv⟩

end UnboundedRangeCounterexamples

end Papers.arxiv_2101_07108
