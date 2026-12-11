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

public import Papers.arxiv_2101_07108.CondIndepAndBasisSplit

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Gaussian Conditional-Dependence Basis Lemmas (Lemmas 4 & 5) and `SeqL2`

Formalization of **Lemma 4** (`lem:gaussian-conditional-dependence-basis`, `article.tex:1935–1971`)
and **Lemma 5** (`lem:gaussian-conditional-dependence-basis-variant`, `article.tex:2004–2030`) in
Appendix A.2 of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in
Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), together with
`SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$) as the canonical infinite-dimensional separable Borel
real Hilbert space (`not_finiteDimensional_seqL2`, `seqL2Basis`) and independent Gaussian product
helpers (`isGaussian_prod_hilbert`).

See `GaussianBasisCounterexamples.lean` for machine-checked counterexamples on `SeqL2` showing that
without the bounded regression extension of Proposition 7, Lemmas 4 and 5 fail at every finite
cutoff and in every orthonormal basis.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## General-Mean Gaussian Regular Conditional Distributions -/

/-- Transporting the conditioning variable of `IsRegularCondDistrib` through a
`MeasurableEquiv`. -/
theorem IsRegularCondDistrib.comp_measurableEquiv_left {Ω X₀ X₁ Y₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₀] [MeasurableSpace X₁] [MeasurableSpace Y₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Q : X₀ → Measure Y₀}
    (hX : Measurable X) (hQ : IsRegularCondDistrib P X Y Q) (e : X₀ ≃ᵐ X₁) :
    IsRegularCondDistrib P (fun ω ↦ e (X ω)) Y (fun x₁ ↦ Q (e.symm x₁)) := by
  rw [isRegularCondDistrib_iff] at hQ ⊢
  refine ⟨(isMarkovKernelMap_iff _).2
    ⟨fun x₁ ↦ (isMarkovKernelMap_iff _).1 hQ.1 |>.1 (e.symm x₁),
     fun G hG ↦ ((isMarkovKernelMap_iff _).1 hQ.1 |>.2 G hG).comp e.symm.measurable⟩, ?_⟩
  intro A G hA hG
  have hpre : (fun ω ↦ e (X ω)) ⁻¹' A = X ⁻¹' (e ⁻¹' A) := rfl
  have hmap : P.map (fun ω ↦ e (X ω)) = (P.map X).map e :=
    (Measure.map_map e.measurable hX).symm
  rw [hpre, hQ.2 (e ⁻¹' A) G (e.measurable hA) hG, hmap,
    setIntegral_map_equiv e (fun x₁ ↦ (Q (e.symm x₁)).real G) A]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Continuous linear pushforward of a Gaussian random variable is Gaussian, without requiring
completeness, inner-product structure, or covariance computation. -/
theorem isGaussian_map_clm_comp {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {W : Ω → E} (hW : Measurable W) [IsGaussian (P.map W)]
    (L : E →L[ℝ] F) :
    IsGaussian (P.map fun ω ↦ L (W ω)) := by
  have hmap : P.map (fun ω ↦ L (W ω)) = (P.map W).map L :=
    (Measure.map_map L.continuous.measurable hW).symm
  rw [hmap]
  exact isGaussian_map_of_measurable L.continuous.measurable

/-- Continuous affine pushforward `ω ↦ L (W ω) + b` of a Gaussian random variable is Gaussian,
without elaborating Bochner expectations or covariance operators. -/
theorem isGaussian_map_clm_add_const {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {W : Ω → E} (hW : Measurable W) [IsGaussian (P.map W)]
    (L : E →L[ℝ] F) (b : F) :
    IsGaussian (P.map fun ω ↦ L (W ω) + b) := by
  apply isGaussian_of_isGaussian_map
  intro φ
  have hLW : Measurable (fun ω ↦ L (W ω) + b) :=
    (measurable_add_const b).comp (L.continuous.measurable.comp hW)
  have hmap : (P.map fun ω ↦ L (W ω) + b).map φ =
      ((P.map W).map (φ.comp L)).map (· + φ b) := by
    rw [Measure.map_map φ.continuous.measurable hLW,
      Measure.map_map (φ.comp L).continuous.measurable hW,
      Measure.map_map (measurable_add_const (φ b)) ((φ.comp L).continuous.measurable.comp hW)]
    congr 1; ext ω; simp [map_add]
  rw [hmap]
  have hG : IsGaussian ((P.map W).map (φ.comp L)) :=
    isGaussian_map_of_measurable (φ.comp L).continuous.measurable
  rw [IsGaussian.eq_gaussianReal ((P.map W).map (φ.comp L)) hG, gaussianReal_map_add_const]
  infer_instance

section GeneralMeanProp7

variable {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]

private lemma memLp_two_of_isGaussian_map {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} {X : Ω → H} (hX : Measurable X) [IsGaussian (P.map X)] :
    MemLp X 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 IsGaussian.memLp_two_id

/-- **General-mean Proposition 7 (`article.tex:2268–2285`)**: for any jointly Gaussian $(X_1, X_2)$
on $H_1 \oplus_2 H_2$ (with arbitrary means $\mathbb{E}[X_1], \mathbb{E}[X_2]$), if
$\mathrm{Cov}(X_2)$ is injective and $\mathscr{A} \circ \mathrm{Cov}(X_2) = \mathrm{Cov}(X_1, X_2)$,
then $x_2 \mapsto \mathcal{N}(\mathbb{E}[X_1] + \mathscr{A}(x_2 - \mathbb{E}[X_2]),\;
\mathrm{Cov}(X_1) - \mathscr{A}\mathrm{Cov}(X_2, X_1))$ is a regular conditional distribution of
$X_1$ given $X_2$. -/
theorem prop7_gaussian_condDistrib_general
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    [hGZ : IsGaussian (P.map fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))]
    (hker : LinearMap.ker (covOp P X₂ : H₂ →ₗ[ℝ] H₂) = ⊥)
    (A : H₂ →L[ℝ] H₁) (hA : A ∘L covOp P X₂ = crossCovOp P X₁ X₂) :
    let C_cond : H₁ →L[ℝ] H₁ := covOp P X₁ - A ∘L crossCovOp P X₂ X₁
    IsRegularCondDistrib P X₂ X₁
      (fun x₂ ↦ hilbertGaussian (P[X₁] + A (x₂ - P[X₂])) C_cond) ∧
    covOp P (fun ω ↦ X₁ ω - P[X₁] - A (X₂ ω - P[X₂])) = C_cond := by
  let Z : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (X₁ ω) + inrL2 (X₂ ω)
  have : IsGaussian (P.map Z) := hGZ
  have hZ_meas : Measurable Z :=
    (inlL2.continuous.measurable.comp hX₁).add (inrL2.continuous.measurable.comp hX₂)
  have : IsGaussian (P.map X₁) := by
    have heq : X₁ = fun ω ↦ WithLp.fstL 2 ℝ H₁ H₂ (Z ω) := by
      ext ω; simp [Z, inlL2, inrL2]
    rw [heq]
    exact isGaussian_map_clm_comp hZ_meas (WithLp.fstL 2 ℝ H₁ H₂)
  have : IsGaussian (P.map X₂) := by
    have heq : X₂ = fun ω ↦ WithLp.sndL 2 ℝ H₁ H₂ (Z ω) := by
      ext ω; simp [Z, inlL2, inrL2]
    rw [heq]
    exact isGaussian_map_clm_comp hZ_meas (WithLp.sndL 2 ℝ H₁ H₂)
  have hX₁_lp : MemLp X₁ 2 P := memLp_two_of_isGaussian_map hX₁
  have hX₂_lp : MemLp X₂ 2 P := memLp_two_of_isGaussian_map hX₂
  let X₁c : Ω → H₁ := fun ω ↦ X₁ ω - P[X₁]
  let X₂c : Ω → H₂ := fun ω ↦ X₂ ω - P[X₂]
  have hX₁c : Measurable X₁c := hX₁.sub measurable_const
  have hX₂c : Measurable X₂c := hX₂.sub measurable_const
  have hm₁c : P[X₁c] = 0 := by
    dsimp only [X₁c]
    rw [integral_sub (hX₁_lp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hm₂c : P[X₂c] = 0 := by
    dsimp only [X₂c]
    rw [integral_sub (hX₂_lp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hZc_G : IsGaussian
      (P.map fun ω ↦ (inlL2 (X₁c ω) + inrL2 (X₂c ω) : WithLp 2 (H₁ × H₂))) := by
    let b : WithLp 2 (H₁ × H₂) := -(inlL2 P[X₁] + inrL2 P[X₂])
    have heq : (fun ω ↦ (inlL2 (X₁c ω) + inrL2 (X₂c ω) : WithLp 2 (H₁ × H₂))) =
        fun ω ↦ ContinuousLinearMap.id ℝ (WithLp 2 (H₁ × H₂)) (Z ω) + b := by
      ext ω
      apply (WithLp.equiv 2 (H₁ × H₂)).injective
      ext <;> simp [Z, b, X₁c, X₂c, inlL2, inrL2, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm]
    rw [heq]
    exact isGaussian_map_clm_add_const hZ_meas
      (ContinuousLinearMap.id ℝ (WithLp 2 (H₁ × H₂))) b
  have : IsGaussian
      (P.map fun ω ↦ (inlL2 (X₁c ω) + inrL2 (X₂c ω) : WithLp 2 (H₁ × H₂))) := hZc_G
  let Zc : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (X₁c ω) + inrL2 (X₂c ω)
  have : IsGaussian (P.map Zc) := hZc_G
  have hcov_eq12 : crossCovOp P X₁c X₂c = crossCovOp P X₁ X₂ := by
    have := crossCovOp_affine hX₁_lp hX₂_lp (ContinuousLinearMap.id ℝ H₁)
      (ContinuousLinearMap.id ℝ H₂) (-P[X₁]) (-P[X₂])
    simpa [X₁c, X₂c, sub_eq_add_neg, ContinuousLinearMap.adjoint_id] using this
  have hcov_eq21 : crossCovOp P X₂c X₁c = crossCovOp P X₂ X₁ := by
    have := crossCovOp_affine hX₂_lp hX₁_lp (ContinuousLinearMap.id ℝ H₂)
      (ContinuousLinearMap.id ℝ H₁) (-P[X₂]) (-P[X₁])
    simpa [X₁c, X₂c, sub_eq_add_neg, ContinuousLinearMap.adjoint_id] using this
  have hcov_eq1 : covOp P X₁c = covOp P X₁ := by
    unfold covOp
    have := crossCovOp_affine hX₁_lp hX₁_lp (ContinuousLinearMap.id ℝ H₁)
      (ContinuousLinearMap.id ℝ H₁) (-P[X₁]) (-P[X₁])
    simpa [X₁c, sub_eq_add_neg, ContinuousLinearMap.adjoint_id] using this
  have hcov_eq2 : covOp P X₂c = covOp P X₂ := by
    unfold covOp
    have := crossCovOp_affine hX₂_lp hX₂_lp (ContinuousLinearMap.id ℝ H₂)
      (ContinuousLinearMap.id ℝ H₂) (-P[X₂]) (-P[X₂])
    simpa [X₂c, sub_eq_add_neg, ContinuousLinearMap.adjoint_id] using this
  have hker_c : LinearMap.ker (covOp P X₂c : H₂ →ₗ[ℝ] H₂) = ⊥ := by rwa [hcov_eq2]
  have hA_c : A ∘L covOp P X₂c = crossCovOp P X₁c X₂c := by rwa [hcov_eq2, hcov_eq12]
  have hp7 := prop7_gaussian_condDistrib P hX₁c hX₂c hm₁c hm₂c hker_c A hA_c
  let C_cond : H₁ →L[ℝ] H₁ := covOp P X₁ - A ∘L crossCovOp P X₂ X₁
  have hC_eq : covOp P X₁c - A ∘L crossCovOp P X₂c X₁c = C_cond := by
    simp only [C_cond, hcov_eq1, hcov_eq21]
  have hrcd_c : IsRegularCondDistrib P X₂c X₁c (fun u₂ ↦ hilbertGaussian (A u₂) C_cond) := by
    simpa only [hC_eq] using hp7.1
  have hres_cov : covOp P (fun ω ↦ X₁c ω - A (X₂c ω)) = C_cond := by
    simpa only [hC_eq] using hp7.2.2
  let e₂ : H₂ ≃ᵐ H₂ := (Homeomorph.addRight P[X₂]).toMeasurableEquiv
  have he₂_X : (fun ω ↦ e₂ (X₂c ω)) = X₂ := by
    ext ω; simp [e₂, X₂c]
  have he₂_symm : ∀ x₂ : H₂, e₂.symm x₂ = x₂ - P[X₂] := fun x₂ ↦ by
    apply e₂.injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact (sub_add_cancel x₂ P[X₂]).symm
  have hrcd_shift2 :
      IsRegularCondDistrib P X₂ X₁c (fun x₂ ↦ hilbertGaussian (A (x₂ - P[X₂])) C_cond) := by
    have htmp := hrcd_c.comp_measurableEquiv_left hX₂c e₂
    rw [he₂_X] at htmp
    have hfn : (fun x₁ ↦ hilbertGaussian (A (e₂.symm x₁)) C_cond) =
        fun x₂ ↦ hilbertGaussian (A (x₂ - P[X₂])) C_cond := by
      ext1 x₂; rw [he₂_symm]
    rwa [hfn] at htmp
  have hsub := (prop3_substitution_condDistrib hX₂ hX₁c hrcd_shift2
    (φ := fun p : H₂ × H₁ ↦ p.2 + P[X₁]) (measurable_snd.add measurable_const)).1
  dsimp only at hsub
  have hX₁_eq : (fun ω ↦ X₁c ω + P[X₁]) = X₁ := by
    ext ω; simp [X₁c]
  rw [hX₁_eq] at hsub
  have : IsGaussian (P.map fun ω ↦ X₁c ω - A (X₂c ω)) := by
    have heq : (fun ω ↦ X₁c ω - A (X₂c ω)) =
        fun ω ↦ (WithLp.fstL 2 ℝ H₁ H₂ - A ∘L WithLp.sndL 2 ℝ H₁ H₂) (Zc ω) := by
      ext ω; simp [Zc, inlL2, inrL2]
    rw [heq]
    have hZc_m : Measurable Zc :=
      (inlL2.continuous.measurable.comp hX₁c).add (inrL2.continuous.measurable.comp hX₂c)
    exact isGaussian_map_clm_comp hZc_m
      (WithLp.fstL 2 ℝ H₁ H₂ - A ∘L WithLp.sndL 2 ℝ H₁ H₂)
  have hres_lp : MemLp (fun ω ↦ X₁c ω - A (X₂c ω)) 2 P :=
    memLp_two_of_isGaussian_map (hX₁c.sub (A.continuous.measurable.comp hX₂c))
  have hC_cent : C_cond = centeredCovarianceOperator (P.map fun ω ↦ X₁c ω - A (X₂c ω)) := by
    rw [← hres_cov, covOp_eq_centeredCovarianceOperator hres_lp]
  have hC_pos : C_cond.IsPositive := by
    rw [hC_cent]; exact isPositive_centeredCovarianceOperator _
  have hC_tc :
      C_cond ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H₁ H₁).finiteSubmodule := by
    rw [hC_cent]
    exact centeredCovarianceOperator_mem_traceClass IsGaussian.memLp_two_id
  have hmap_hg : ∀ x₂ : H₂,
      (hilbertGaussian (A (x₂ - P[X₂])) C_cond).map (fun y ↦ y + P[X₁]) =
        hilbertGaussian (P[X₁] + A (x₂ - P[X₂])) C_cond := fun x₂ ↦ by
    let μ₀ := hilbertGaussian (A (x₂ - P[X₂])) C_cond
    have : IsGaussian (μ₀.map (id : H₁ → H₁)) := by
      rw [Measure.map_id]; infer_instance
    have haff := prop6_gaussian_affine_map μ₀ measurable_id (ContinuousLinearMap.id ℝ H₁) P[X₁]
    have : IsGaussian (μ₀.map fun y ↦ y + P[X₁]) := by
      simpa using haff.1
    apply IsGaussian.ext_centeredCovarianceOperator
    · have hm_lhs : (μ₀.map fun y ↦ y + P[X₁])[id] = A (x₂ - P[X₂]) + P[X₁] := by
        have hf_add : Measurable (fun y : H₁ ↦ y + P[X₁]) := measurable_add_const (P[X₁])
        rw [integral_map hf_add.aemeasurable aestronglyMeasurable_id]
        simpa [μ₀, integral_id_hilbertGaussian] using haff.2.1
      rw [hm_lhs, integral_id_hilbertGaussian, add_comm]
    · have hμ₀_id : covOp μ₀ id = C_cond := by
        rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
          centeredCovarianceOperator_hilbertGaussian _ hC_pos hC_tc]
      have hc_lhs : centeredCovarianceOperator (μ₀.map fun y ↦ y + P[X₁]) = C_cond := by
        have hlp : MemLp (fun y : H₁ ↦ y + P[X₁]) 2 μ₀ :=
          IsGaussian.memLp_two_id.add (memLp_const P[X₁])
        rw [← covOp_eq_centeredCovarianceOperator hlp]
        have hcov6 : covOp μ₀ (fun y ↦ ContinuousLinearMap.id ℝ H₁ y + P[X₁]) =
            ContinuousLinearMap.id ℝ H₁ ∘L covOp μ₀ id ∘L
              adjoint (ContinuousLinearMap.id ℝ H₁) := haff.2.2
        simpa [ContinuousLinearMap.adjoint_id, hμ₀_id] using hcov6
      rw [hc_lhs, centeredCovarianceOperator_hilbertGaussian _ hC_pos hC_tc]
  have hkern_eq :
      (fun x ↦ (hilbertGaussian (A (x - P[X₂])) C_cond).map (fun y ↦ y + P[X₁])) =
        fun x₂ ↦ hilbertGaussian (P[X₁] + A (x₂ - P[X₂])) C_cond :=
    funext hmap_hg
  rw [hkern_eq] at hsub
  have hres_eq : (fun ω ↦ X₁ ω - P[X₁] - A (X₂ ω - P[X₂])) = fun ω ↦ X₁c ω - A (X₂c ω) := rfl
  exact ⟨hsub, hres_eq ▸ hres_cov⟩

/-- **Finite-dimensional general-mean Proposition 7 (`article.tex:2268–2285`)**: when $H_2$ is
finite-dimensional and $\mathrm{Cov}(X_2)$ is injective, the bounded regression operator
$\mathscr{A} : H_2 \toL[\mathbb{R}] H_1$ exists automatically for arbitrary means. -/
theorem prop7_gaussian_condDistrib_finDim_general [FiniteDimensional ℝ H₂]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    [IsGaussian (P.map fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))]
    (hker : LinearMap.ker (covOp P X₂ : H₂ →ₗ[ℝ] H₂) = ⊥) :
    ∃ A : H₂ →L[ℝ] H₁,
      A ∘L covOp P X₂ = crossCovOp P X₁ X₂ ∧
      IsRegularCondDistrib P X₂ X₁
        (fun x₂ ↦ hilbertGaussian
          (P[X₁] + A (x₂ - P[X₂])) (covOp P X₁ - A ∘L crossCovOp P X₂ X₁)) ∧
      covOp P (fun ω ↦ X₁ ω - P[X₁] - A (X₂ ω - P[X₂])) =
        covOp P X₁ - A ∘L crossCovOp P X₂ X₁ := by
  let e : H₂ ≃L[ℝ] H₂ := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofInjectiveEndo (covOp P X₂ : H₂ →ₗ[ℝ] H₂)
      (LinearMap.ker_eq_bot.1 hker))
  let A : H₂ →L[ℝ] H₁ := crossCovOp P X₁ X₂ ∘L (e.symm : H₂ →L[ℝ] H₂)
  have hA : A ∘L covOp P X₂ = crossCovOp P X₁ X₂ := by
    ext x
    change crossCovOp P X₁ X₂ (e.symm (e x)) = crossCovOp P X₁ X₂ x
    rw [e.symm_apply_apply]
  have hp7 := prop7_gaussian_condDistrib_general P hX₁ hX₂ hker A hA
  exact ⟨A, hA, hp7.1, hp7.2⟩

end GeneralMeanProp7

/-! ## Appendix A.2 Lemma 4 and Lemma 5 -/

/-- **Lemma 4 (`lem:gaussian-conditional-dependence-basis`, `article.tex:1935–1944`)**:
Let $(X, Y, Z)$ be jointly Gaussian on $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times H$ where
$H$ is an infinite-dimensional separable real Hilbert space, assume $\mathrm{Cov}(Z)$ is injective,
and let $\mathscr{A} : H \toL[\mathbb{R}] (\mathbb{R}^{d_X} \oplus_2 \mathbb{R}^{d_Y})$ be the
bounded Gaussian regression operator of Proposition 7 satisfying
$\mathscr{A} \circ \mathrm{Cov}(Z) = \mathrm{Cov}((X, Y), Z)$. Then there exists an orthonormal
basis `e : HilbertBasis ℕ ℝ H` such that
$(X, Y) \perp\!\!\!\perp (Z_{d_X + d_Y + k})_{k \in \mathbb{N}} \mid
(Z_0, \dots, Z_{d_X + d_Y - 1})$, where $Z_k := \langle Z, e_k \rangle$. -/
theorem lemma4_gaussian_cond_dependence_basis {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (hinf : ¬ FiniteDimensional ℝ H)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {dX dY : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {Z : Ω → H}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsGaussian (P.map fun ω ↦
      (inlL2 (inlL2 (X ω) + inrL2 (Y ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY))) + inrL2 (Z ω) :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) × H)))]
    (hker : LinearMap.ker (covOp P Z : H →ₗ[ℝ] H) = ⊥)
    (A : H →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)))
    (hA : A ∘L covOp P Z =
      crossCovOp P (fun ω ↦ (inlL2 (X ω) + inrL2 (Y ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)))) Z) :
    ∃ e : HilbertBasis ℕ ℝ H,
      CondIndepRV P (fun ω ↦ (X ω, Y ω))
        (fun ω (k : ℕ) ↦ ⟪Z ω, e (dX + dY + k)⟫_ℝ)
        (fun ω (i : Fin (dX + dY)) ↦ ⟪Z ω, e i⟫_ℝ) := by
  let HXY := WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY))
  let XY : Ω → HXY := fun ω ↦ inlL2 (X ω) + inrL2 (Y ω)
  have hXY_meas : Measurable XY :=
    (inlL2.continuous.measurable.comp hX).add (inrL2.continuous.measurable.comp hY)
  let S : Submodule ℝ H := LinearMap.range (adjoint A : HXY →ₗ[ℝ] H)
  have hfinrank_HXY : Module.finrank ℝ HXY = dX + dY := by
    rw [LinearEquiv.finrank_eq (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY))).toLinearEquiv,
      Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hS_le : Module.finrank ℝ S ≤ dX + dY :=
    (LinearMap.finrank_range_le (adjoint A : HXY →ₗ[ℝ] H)).trans hfinrank_HXY.le
  obtain ⟨e, heS⟩ := exists_hilbertBasis_nat_extending_submodule S hS_le hinf
  refine ⟨e, ?_⟩
  let m : ℕ := dX + dY
  have hA_factor : ∀ z : H, A z = A (basisHeadIncl e m (basisHeadProj e m z)) :=
    apply_eq_comp_basisHeadProj_of_range_adjoint_le e m A heS
  have hp7 := (prop7_gaussian_condDistrib_general P hXY_meas hZ hker A hA).1
  let C_cond : HXY →L[ℝ] HXY := covOp P XY - A ∘L crossCovOp P Z XY
  let eSplit : H ≃ᵐ (H × EuclideanSpace ℝ (Fin m)) :=
    (basisSplitCLE e m).toHomeomorph.toMeasurableEquiv.trans
      (((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin m)) H).toHomeomorph.toMeasurableEquiv).trans
          MeasurableEquiv.prodComm)
  have heSplit_apply : ∀ z : H,
      eSplit z = (basisTailShiftProj e m z, basisHeadProj e m z) := fun z ↦ by
    simp [eSplit, inlL2, inrL2]
    rfl
  have heSplit_symm : ∀ p : H × EuclideanSpace ℝ (Fin m),
      eSplit.symm p = basisHeadIncl e m p.2 + basisTailShiftIncl e m p.1 := fun p ↦ by
    apply eSplit.injective
    rw [MeasurableEquiv.apply_symm_apply, heSplit_apply]
    have h1 := congrArg (fun T ↦ T p.2) (basisHeadProj_comp_basisHeadIncl e m)
    have h2 := congrArg (fun T ↦ T p.1) (basisHeadProj_comp_basisTailShiftIncl e m)
    have h3 := congrArg (fun T ↦ T p.2) (basisTailShiftProj_comp_basisHeadIncl e m)
    have h4 := congrArg (fun T ↦ T p.1) (basisTailShiftProj_comp_basisTailShiftIncl e m)
    dsimp at h1 h2 h3 h4
    ext1 <;> simp [map_add, h1, h2, h3, h4]
  have hrcd_split := hp7.comp_measurableEquiv_left hZ eSplit
  have hsplit_fun : (fun ω ↦ eSplit (Z ω)) =
      fun ω ↦ (basisTailShiftProj e m (Z ω), basisHeadProj e m (Z ω)) :=
    funext fun ω ↦ heSplit_apply (Z ω)
  rw [hsplit_fun] at hrcd_split
  let Q_head : EuclideanSpace ℝ (Fin m) → Measure HXY :=
    fun u ↦ hilbertGaussian (P[XY] + A (basisHeadIncl e m u - P[Z])) C_cond
  have hfactor : ∀ (w : H) (u : EuclideanSpace ℝ (Fin m)) (G : Set HXY), MeasurableSet G →
      (hilbertGaussian (P[XY] + A (eSplit.symm (w, u) - P[Z])) C_cond).real G =
        (Q_head u).real G := by
    intro w u G _
    congr 2
    rw [heSplit_symm, map_sub, map_sub]
    have hAw : A (basisHeadIncl e m u + basisTailShiftIncl e m w) = A (basisHeadIncl e m u) := by
      have h1 := hA_factor (basisHeadIncl e m u + basisTailShiftIncl e m w)
      have hproj : basisHeadProj e m (basisHeadIncl e m u + basisTailShiftIncl e m w) = u := by
        rw [map_add]
        have ha := congrArg (fun T ↦ T u) (basisHeadProj_comp_basisHeadIncl e m)
        have hb := congrArg (fun T ↦ T w) (basisHeadProj_comp_basisTailShiftIncl e m)
        dsimp at ha hb
        rw [ha, hb, zero_apply, add_zero]
      rw [h1, hproj]
    rw [hAw]
  have hp4 := (prop4_condIndep_of_condDistrib_factor
    ((basisTailShiftProj e m).continuous.measurable.comp hZ) hXY_meas
    ((basisHeadProj e m).continuous.measurable.comp hZ)
    hrcd_split (fun _ ↦ inferInstance) hfactor).2.2.symm
  have h1 : CondIndepRV P (fun ω ↦ (X ω, Y ω))
      (fun ω (k : ℕ) ↦ ⟪basisTailShiftProj e m (Z ω), e k⟫_ℝ)
      (fun ω ↦ basisHeadProj e m (Z ω)) := by
    have hxy := hp4.comp_left
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY))).continuous.measurable
    have hxy_eq : (fun ω ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY))) (XY ω)) =
        fun ω ↦ (X ω, Y ω) := by
      ext1 ω
      dsimp [HXY, XY]
      ext1 <;> simp [inlL2, inrL2]
    rw [hxy_eq] at hxy
    exact hxy.comp_right (Measurable.of_eval fun _ ↦
      (continuous_id.inner continuous_const).measurable)
  have htail_eq : (fun ω (k : ℕ) ↦ ⟪basisTailShiftProj e m (Z ω), e k⟫_ℝ) =
      fun ω (k : ℕ) ↦ ⟪Z ω, e (dX + dY + k)⟫_ℝ := by
    ext ω k; exact inner_basisTailShiftProj e m (Z ω) k
  rw [htail_eq] at h1
  let eHead : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
  exact h1.of_mutual_cond eHead.measurable eHead.symm.measurable
    (fun ω ↦ funext fun i ↦ (basisHeadProj_apply_ofLp e m (Z ω) i).symm)
    (fun ω ↦ by
      ext i
      exact basisHeadProj_apply_ofLp e m (Z ω) i)

/-- Weak-union corollary of **Lemma 4 (`article.tex:1985–1989`)**: the basis `e` of Lemma 4
satisfies $(X, Y) \perp\!\!\!\perp (Z_{d + k})_{k \in \mathbb{N}} \mid (Z_0, \dots, Z_{d-1})$ for
every $d \ge d_X + d_Y$. -/
theorem lemma4_gaussian_cond_dependence_basis_ge {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (hinf : ¬ FiniteDimensional ℝ H)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {dX dY : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {Z : Ω → H}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsGaussian (P.map fun ω ↦
      (inlL2 (inlL2 (X ω) + inrL2 (Y ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY))) + inrL2 (Z ω) :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) × H)))]
    (hker : LinearMap.ker (covOp P Z : H →ₗ[ℝ] H) = ⊥)
    (A : H →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)))
    (hA : A ∘L covOp P Z =
      crossCovOp P (fun ω ↦ (inlL2 (X ω) + inrL2 (Y ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)))) Z) :
    ∃ e : HilbertBasis ℕ ℝ H,
      ∀ {d : ℕ}, dX + dY ≤ d →
        CondIndepRV P (fun ω ↦ (X ω, Y ω))
          (fun ω (k : ℕ) ↦ ⟪Z ω, e (d + k)⟫_ℝ)
          (fun ω (i : Fin d) ↦ ⟪Z ω, e i⟫_ℝ) := by
  obtain ⟨e, he⟩ := lemma4_gaussian_cond_dependence_basis hinf P hX hY hZ hker A hA
  exact ⟨e, fun hd ↦ condIndepRV_basis_ge_of_le_simple (hX.prodMk hY) hZ e hd he⟩

/-- **Lemma 5 (`lem:gaussian-conditional-dependence-basis-variant`, `article.tex:2004–2011`)**:
Let $(X, Y, Z)$ be jointly Gaussian on $\mathbb{R}^{d_X} \times H_Y \times H_Z$ where $H_Y$ is an
infinite-dimensional separable real Hilbert space and $H_Z$ is any separable real Hilbert space.
Assume $\mathrm{Cov}((Y, Z))$ is injective and let
$\mathscr{A} : (H_Y \oplus_2 H_Z) \toL[\mathbb{R}] \mathbb{R}^{d_X}$ be the bounded Gaussian
regression operator of Proposition 7 satisfying
$\mathscr{A} \circ \mathrm{Cov}((Y, Z)) = \mathrm{Cov}(X, (Y, Z))$. Then there exists an
orthonormal basis `e : HilbertBasis ℕ ℝ H_Y` such that
$X \perp\!\!\!\perp (Y_{d_X + k})_{k \in \mathbb{N}} \mid ((Y_0, \dots, Y_{d_X - 1}), Z)$, where
$Y_k := \langle Y, e_k \rangle$. -/
theorem lemma5_gaussian_cond_dependence_basis_variant {Ω H_Y H_Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfY : ¬ FiniteDimensional ℝ H_Y)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {dX : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {Y : Ω → H_Y} {Z : Ω → H_Z}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsGaussian (P.map fun ω ↦
      (inlL2 (X ω) + inrL2 (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z)) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z))))]
    (hker : LinearMap.ker
      (covOp P (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z))) :
        WithLp 2 (H_Y × H_Z) →ₗ[ℝ] WithLp 2 (H_Y × H_Z)) = ⊥)
    (A : WithLp 2 (H_Y × H_Z) →L[ℝ] EuclideanSpace ℝ (Fin dX))
    (hA : A ∘L covOp P (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z))) =
      crossCovOp P X (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z)))) :
    ∃ e : HilbertBasis ℕ ℝ H_Y,
      CondIndepRV P X
        (fun ω (k : ℕ) ↦ ⟪Y ω, e (dX + k)⟫_ℝ)
        (fun ω ↦ (fun i : Fin dX ↦ ⟪Y ω, e i⟫_ℝ, Z ω)) := by
  let HYZ := WithLp 2 (H_Y × H_Z)
  let YZ : Ω → HYZ := fun ω ↦ inlL2 (Y ω) + inrL2 (Z ω)
  have hYZ_meas : Measurable YZ :=
    (inlL2.continuous.measurable.comp hY).add (inrL2.continuous.measurable.comp hZ)
  let AY : H_Y →L[ℝ] EuclideanSpace ℝ (Fin dX) := A ∘L inlL2
  let S : Submodule ℝ H_Y := LinearMap.range (adjoint AY : EuclideanSpace ℝ (Fin dX) →ₗ[ℝ] H_Y)
  have hS_le : Module.finrank ℝ S ≤ dX :=
    (LinearMap.finrank_range_le (adjoint AY : EuclideanSpace ℝ (Fin dX) →ₗ[ℝ] H_Y)).trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dX)).le
  obtain ⟨e, heS⟩ := exists_hilbertBasis_nat_extending_submodule S hS_le hinfY
  refine ⟨e, ?_⟩
  have hAY_factor : ∀ y : H_Y, AY y = AY (basisHeadIncl e dX (basisHeadProj e dX y)) :=
    apply_eq_comp_basisHeadProj_of_range_adjoint_le e dX AY heS
  have hp7 := (prop7_gaussian_condDistrib_general P hX hYZ_meas hker A hA).1
  let C_cond : EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX) :=
    covOp P X - A ∘L crossCovOp P YZ X
  let eYSplit : H_Y ≃ᵐ (H_Y × EuclideanSpace ℝ (Fin dX)) :=
    (basisSplitCLE e dX).toHomeomorph.toMeasurableEquiv.trans
      (((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin dX)) H_Y).toHomeomorph.toMeasurableEquiv).trans
          MeasurableEquiv.prodComm)
  let eYZ : HYZ ≃ᵐ (H_Y × (EuclideanSpace ℝ (Fin dX) × H_Z)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H_Y H_Z).toHomeomorph.toMeasurableEquiv).trans
      ((eYSplit.prodCongr (MeasurableEquiv.refl H_Z)).trans MeasurableEquiv.prodAssoc)
  have heYSplit_apply : ∀ y : H_Y,
      eYSplit y = (basisTailShiftProj e dX y, basisHeadProj e dX y) := fun y ↦ by
    simp [eYSplit, inlL2, inrL2]
    rfl
  have heYSplit_symm : ∀ p : H_Y × EuclideanSpace ℝ (Fin dX),
      eYSplit.symm p = basisHeadIncl e dX p.2 + basisTailShiftIncl e dX p.1 := fun p ↦ by
    apply eYSplit.injective
    rw [MeasurableEquiv.apply_symm_apply, heYSplit_apply]
    have h1 := congrArg (fun T ↦ T p.2) (basisHeadProj_comp_basisHeadIncl e dX)
    have h2 := congrArg (fun T ↦ T p.1) (basisHeadProj_comp_basisTailShiftIncl e dX)
    have h3 := congrArg (fun T ↦ T p.2) (basisTailShiftProj_comp_basisHeadIncl e dX)
    have h4 := congrArg (fun T ↦ T p.1) (basisTailShiftProj_comp_basisTailShiftIncl e dX)
    dsimp at h1 h2 h3 h4
    ext1 <;> simp [map_add, h1, h2, h3, h4]
  have heYZ_apply : ∀ ω : Ω,
      eYZ (YZ ω) = (basisTailShiftProj e dX (Y ω), (basisHeadProj e dX (Y ω), Z ω)) := fun ω ↦ by
    have hyz : (WithLp.prodContinuousLinearEquiv 2 ℝ H_Y H_Z) (YZ ω) = (Y ω, Z ω) := by
      dsimp [HYZ, YZ]
      ext1 <;> simp [inlL2, inrL2]
    dsimp [eYZ]
    change MeasurableEquiv.prodAssoc
      ((eYSplit.prodCongr (MeasurableEquiv.refl H_Z))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H_Y H_Z) (YZ ω))) = _
    rw [hyz]
    change MeasurableEquiv.prodAssoc (eYSplit (Y ω), Z ω) = _
    rw [heYSplit_apply]
    rfl
  have heYZ_symm : ∀ (w : H_Y) (uz : EuclideanSpace ℝ (Fin dX) × H_Z),
      eYZ.symm (w, uz) =
        inlL2 (basisHeadIncl e dX uz.1 + basisTailShiftIncl e dX w) + inrL2 uz.2 := by
    intro w uz
    dsimp [eYZ, HYZ]
    change (WithLp.prodContinuousLinearEquiv 2 ℝ H_Y H_Z).symm
      ((eYSplit.prodCongr (MeasurableEquiv.refl H_Z)).symm
        (MeasurableEquiv.prodAssoc.symm (w, uz))) = _
    have hassoc : MeasurableEquiv.prodAssoc.symm (w, uz) = ((w, uz.1), uz.2) := rfl
    rw [hassoc]
    have hpc : (eYSplit.prodCongr (MeasurableEquiv.refl H_Z)).symm ((w, uz.1), uz.2) =
        (eYSplit.symm (w, uz.1), uz.2) := rfl
    rw [hpc, heYSplit_symm]
    apply (WithLp.equiv 2 (H_Y × H_Z)).injective
    ext1 <;> simp [inlL2, inrL2]
  have hrcd_split := hp7.comp_measurableEquiv_left hYZ_meas eYZ
  rw [show (fun ω ↦ eYZ (YZ ω)) =
      fun ω ↦ (basisTailShiftProj e dX (Y ω), (basisHeadProj e dX (Y ω), Z ω)) from
    funext heYZ_apply] at hrcd_split
  let Q_head : (EuclideanSpace ℝ (Fin dX) × H_Z) → Measure (EuclideanSpace ℝ (Fin dX)) :=
    fun uz ↦ hilbertGaussian
      (P[X] + A (inlL2 (basisHeadIncl e dX uz.1) + inrL2 uz.2 - P[YZ])) C_cond
  have hfactor : ∀ (w : H_Y) (uz : EuclideanSpace ℝ (Fin dX) × H_Z)
      (G : Set (EuclideanSpace ℝ (Fin dX))), MeasurableSet G →
      (hilbertGaussian (P[X] + A (eYZ.symm (w, uz) - P[YZ])) C_cond).real G =
        (Q_head uz).real G := by
    intro w uz G _
    congr 2
    rw [heYZ_symm, map_sub, map_sub, map_add (A : HYZ →L[ℝ] _)]
    have hAw : A (inlL2 (basisHeadIncl e dX uz.1 + basisTailShiftIncl e dX w)) =
        A (inlL2 (basisHeadIncl e dX uz.1)) := by
      change AY (basisHeadIncl e dX uz.1 + basisTailShiftIncl e dX w) =
        AY (basisHeadIncl e dX uz.1)
      rw [hAY_factor (basisHeadIncl e dX uz.1 + basisTailShiftIncl e dX w)]
      have hproj : basisHeadProj e dX
          (basisHeadIncl e dX uz.1 + basisTailShiftIncl e dX w) = uz.1 := by
        rw [map_add]
        have ha := congrArg (fun T ↦ T uz.1) (basisHeadProj_comp_basisHeadIncl e dX)
        have hb := congrArg (fun T ↦ T w) (basisHeadProj_comp_basisTailShiftIncl e dX)
        dsimp at ha hb
        rw [ha, hb, zero_apply, add_zero]
      rw [hproj]
    rw [hAw, ← map_add]
  have hp4 := (prop4_condIndep_of_condDistrib_factor
    ((basisTailShiftProj e dX).continuous.measurable.comp hY) hX
    (((basisHeadProj e dX).continuous.measurable.comp hY).prodMk hZ)
    hrcd_split (fun _ ↦ inferInstance) hfactor).2.2.symm
  have h1 : CondIndepRV P X
      (fun ω (k : ℕ) ↦ ⟪basisTailShiftProj e dX (Y ω), e k⟫_ℝ)
      (fun ω ↦ (basisHeadProj e dX (Y ω), Z ω)) :=
    hp4.comp_right (Measurable.of_eval fun _ ↦
      (continuous_id.inner continuous_const).measurable)
  have htail_eq : (fun ω (k : ℕ) ↦ ⟪basisTailShiftProj e dX (Y ω), e k⟫_ℝ) =
      fun ω (k : ℕ) ↦ ⟪Y ω, e (dX + k)⟫_ℝ := by
    ext ω k; exact inner_basisTailShiftProj e dX (Y ω) k
  rw [htail_eq] at h1
  let eHead : (EuclideanSpace ℝ (Fin dX) × H_Z) ≃ᵐ ((Fin dX → ℝ) × H_Z) :=
    ((EuclideanSpace.equiv (Fin dX) ℝ).toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl H_Z)
  exact h1.of_mutual_cond eHead.measurable eHead.symm.measurable
    (fun ω ↦ Prod.ext (funext fun i ↦ (basisHeadProj_apply_ofLp e dX (Y ω) i).symm) rfl)
    (fun ω ↦ Prod.ext (by
      ext i
      exact basisHeadProj_apply_ofLp e dX (Y ω) i) rfl)

/-- Weak-union corollary of **Lemma 5 (`article.tex:2041–2045`)**: the basis `e` of Lemma 5
satisfies $X \perp\!\!\!\perp (Y_{d + k})_{k \in \mathbb{N}} \mid ((Y_0, \dots, Y_{d-1}), Z)$ for
every $d \ge d_X$. -/
theorem lemma5_gaussian_cond_dependence_basis_variant_ge {Ω H_Y H_Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfY : ¬ FiniteDimensional ℝ H_Y)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {dX : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {Y : Ω → H_Y} {Z : Ω → H_Z}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsGaussian (P.map fun ω ↦
      (inlL2 (X ω) + inrL2 (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z)) :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z))))]
    (hker : LinearMap.ker
      (covOp P (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z))) :
        WithLp 2 (H_Y × H_Z) →ₗ[ℝ] WithLp 2 (H_Y × H_Z)) = ⊥)
    (A : WithLp 2 (H_Y × H_Z) →L[ℝ] EuclideanSpace ℝ (Fin dX))
    (hA : A ∘L covOp P (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z))) =
      crossCovOp P X (fun ω ↦ (inlL2 (Y ω) + inrL2 (Z ω) : WithLp 2 (H_Y × H_Z)))) :
    ∃ e : HilbertBasis ℕ ℝ H_Y,
      ∀ {d : ℕ}, dX ≤ d →
        CondIndepRV P X
          (fun ω (k : ℕ) ↦ ⟪Y ω, e (d + k)⟫_ℝ)
          (fun ω ↦ (fun i : Fin d ↦ ⟪Y ω, e i⟫_ℝ, Z ω)) := by
  obtain ⟨e, he⟩ := lemma5_gaussian_cond_dependence_basis_variant hinfY P hX hY hZ hker A hA
  exact ⟨e, fun hd ↦ condIndepRV_basis_ge_of_le hX hY hZ e hd he⟩

/-! ## Canonical Separable Infinite-Dimensional Hilbert Space `SeqL2` and Product Gaussians -/

/-- The canonical separable infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$
equipped with its Borel $\sigma$-algebra. -/
def SeqL2 : Type := ℓ^2(ℕ, ℝ)

noncomputable instance instNormedAddCommGroupSeqL2 : NormedAddCommGroup SeqL2 :=
  inferInstanceAs (NormedAddCommGroup ℓ^2(ℕ, ℝ))

noncomputable instance instInnerProductSpaceSeqL2 : InnerProductSpace ℝ SeqL2 :=
  inferInstanceAs (InnerProductSpace ℝ ℓ^2(ℕ, ℝ))

instance instCompleteSpaceSeqL2 : CompleteSpace SeqL2 :=
  inferInstanceAs (CompleteSpace ℓ^2(ℕ, ℝ))

instance instSeparableSpaceSeqL2 : TopologicalSpace.SeparableSpace SeqL2 :=
  lp.separableSpace (p := 2) (E := fun _ : ℕ ↦ ℝ) (by norm_num)

instance instSecondCountableTopologySeqL2 : SecondCountableTopology SeqL2 :=
  UniformSpace.secondCountable_of_separable SeqL2

noncomputable instance instMeasurableSpaceSeqL2 : MeasurableSpace SeqL2 := borel SeqL2

instance instBorelSpaceSeqL2 : BorelSpace SeqL2 := ⟨rfl⟩

/-- Canonical orthonormal basis $(e_k)_{k \in \mathbb{N}}$ of `SeqL2` ($\ell^2(\mathbb{N},
\mathbb{R})$). -/
noncomputable def seqL2Basis : HilbertBasis ℕ ℝ SeqL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

/-- `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$) is infinite-dimensional. -/
theorem not_finiteDimensional_seqL2 : ¬ FiniteDimensional ℝ SeqL2 :=
  seqL2Basis.infinite_iff_not_finiteDimensional.1 inferInstance

/-- Independent product of two Gaussian Borel probability measures on second-countable complete
real Hilbert spaces is jointly Gaussian on $H_1 \oplus_2 H_2$ with zero cross-covariance. -/
theorem isGaussian_prod_hilbert {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure H₁) [IsGaussian μ₁] (μ₂ : Measure H₂) [IsGaussian μ₂] :
    IsGaussian ((μ₁.prod μ₂).map fun p : H₁ × H₂ ↦
        (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) ∧
      IndepFun (Prod.fst : H₁ × H₂ → H₁) (Prod.snd : H₁ × H₂ → H₂) (μ₁.prod μ₂) ∧
      crossCovOp (μ₁.prod μ₂) (Prod.fst : H₁ × H₂ → H₁) (Prod.snd : H₁ × H₂ → H₂) = 0 ∧
      crossCovOp (μ₁.prod μ₂) (Prod.snd : H₁ × H₂ → H₂) (Prod.fst : H₁ × H₂ → H₁) = 0 := by
  let P := μ₁.prod μ₂
  have hmap1 : P.map Prod.fst = μ₁ := by simp [P]
  have hmap2 : P.map Prod.snd = μ₂ := by simp [P]
  have hG1 : HasGaussianLaw (Prod.fst : H₁ × H₂ → H₁) P :=
    ⟨measurable_fst.aemeasurable, by rw [hmap1]; infer_instance⟩
  have hG2 : HasGaussianLaw (Prod.snd : H₁ × H₂ → H₂) P :=
    ⟨measurable_snd.aemeasurable, by rw [hmap2]; infer_instance⟩
  have hind : IndepFun (Prod.fst : H₁ × H₂ → H₁) (Prod.snd : H₁ × H₂ → H₂) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [hmap1, hmap2, P, Measure.map_id']
  have hGprod : HasGaussianLaw (fun p : H₁ × H₂ ↦ (p.1, p.2)) P := hind.hasGaussianLaw hG1 hG2
  have : IsGaussian P := by
    have := hGprod.isGaussian_map
    simpa [Measure.map_id'] using this
  let L : (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap
  have hL_eq : (fun p : H₁ × H₂ ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) = L := by
    ext p : 1
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    ext <;> simp [L, inlL2, inrL2]
  have hGL : IsGaussian (P.map fun p : H₁ × H₂ ↦
      (inlL2 p.1 + inrL2 p.2 : WithLp 2 (H₁ × H₂))) := by
    rw [hL_eq]
    exact isGaussian_map_of_measurable L.continuous.measurable
  have hcc12 : crossCovOp P (Prod.fst : H₁ × H₂ → H₁) (Prod.snd : H₁ × H₂ → H₂) = 0 :=
    (prop5_gaussian_indep_iff_crossCov_zero P measurable_fst measurable_snd).1 hind
  have hcc21 : crossCovOp P (Prod.snd : H₁ × H₂ → H₂) (Prod.fst : H₁ × H₂ → H₁) = 0 := by
    have h1_lp : MemLp (Prod.fst : H₁ × H₂ → H₁) 2 P :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
        (hmap1 ▸ IsGaussian.memLp_two_id)
    have h2_lp : MemLp (Prod.snd : H₁ × H₂ → H₂) 2 P :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
        (hmap2 ▸ IsGaussian.memLp_two_id)
    rw [← adjoint_crossCovOp h2_lp h1_lp, hcc12, map_zero]
  exact ⟨hGL, hind, hcc12, hcc21⟩

end Papers.arxiv_2101_07108
