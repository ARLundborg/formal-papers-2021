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

public import Papers.arxiv_2101_07108.GaussianHardnessZBasis

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic

/-!
# Infinite-Dimensional Gaussian Conditional Independence Hardness (Theorems 8 & 1)

Formalization of **Theorem 8**
(`thm:gaussian-finite-dimensional-conditional-independence-testing-is-hard`,
`article.tex:1975–1996`) and **Theorem 1** (`thm:main-hardness-theorem`,
`article.tex:420–427, 2034–2048`) of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`), together with the unconditional non-vacuity witness **`thm1_nonvacuous`**
on $\mathbb{R}^1 \times \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Functional Linear Gaussian Model Class (`hilbertGaussianFLMClass`) -/

/-- The Hilbertian Gaussian functional-linear model class $\mathcal{P}$ of **§2**
(`article.tex:405–451`)
and **Appendix A.2** (`article.tex:1935–1944, 2004–2015`): jointly Gaussian distributions on
$H_X \times H_Y \times H_Z$ with injective joint covariance operator whose Proposition 7 Gaussian
conditional regression operators ($X \mid Z$, $Y \mid Z$, and $(X \mid Y, Z)$ / $(Y \mid X, Z)$
whenever the response space is finite-dimensional) extend to bounded linear operators. As proved in
`GaussianBasisCounterexamples.lean` (`lemma4_unbounded_range_counterexample`,
`lemma5_unbounded_range_counterexample`), boundedness of these Proposition 7 regression operators is
necessary for Lemmas 4 and 5 in infinite dimensions and holds automatically whenever the domain is
finite-dimensional. -/
@[expose]
def hilbertGaussianFLMClass (H_X H_Y H_Z : Type*)
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z] [MeasurableSpace H_Z] :
    Set (Measure (H_X × H_Y × H_Z)) :=
  {P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z |
    (∃ (BX : H_Z →L[ℝ] H_X) (BY : H_Z →L[ℝ] H_Y),
      BX ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      BY ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ∧
    (FiniteDimensional ℝ H_X →
      ∃ AX : WithLp 2 (H_Y × H_Z) →L[ℝ] H_X,
        AX ∘L covOp P (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) =
          crossCovOp P (fun p ↦ p.1)
            (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))) ∧
    (FiniteDimensional ℝ H_Y →
      ∃ AY : WithLp 2 (H_X × H_Z) →L[ℝ] H_Y,
        AY ∘L covOp P (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z))) =
          crossCovOp P (fun p ↦ p.2.1)
            (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z))))}

@[simp]
theorem mem_hilbertGaussianFLMClass {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)} :
    P ∈ hilbertGaussianFLMClass H_X H_Y H_Z ↔
      P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z ∧
      (∃ (BX : H_Z →L[ℝ] H_X) (BY : H_Z →L[ℝ] H_Y),
        BX ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
        BY ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ∧
      (FiniteDimensional ℝ H_X →
        ∃ AX : WithLp 2 (H_Y × H_Z) →L[ℝ] H_X,
          AX ∘L covOp P (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) =
            crossCovOp P (fun p ↦ p.1)
              (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))) ∧
      (FiniteDimensional ℝ H_Y →
        ∃ AY : WithLp 2 (H_X × H_Z) →L[ℝ] H_Y,
          AY ∘L covOp P (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z))) =
            crossCovOp P (fun p ↦ p.2.1)
              (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z)))) :=
  Iff.rfl

/-- Whenever the covariate side $H_Y$ is finite-dimensional, bounded $Z$-regressions `BX` and `BY`
automatically yield a bounded joint regression operator `AX : WithLp 2 (H_Y × H_Z) →L[ℝ] H_X` via
partial-residual regression of $X - B_X Z$ on $Y - B_Y Z$. -/
theorem exists_jointReg_of_finDim_covariate {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [FiniteDimensional ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z)
    (BX : H_Z →L[ℝ] H_X) (BY : H_Z →L[ℝ] H_Y)
    (hBX : BX ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2))
    (hBY : BY ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2)) :
    ∃ AX : WithLp 2 (H_Y × H_Z) →L[ℝ] H_X,
      AX ∘L covOp P (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) =
        crossCovOp P (fun p ↦ p.1)
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) := by
  have : IsGaussian (P.map packJointHilbert) := hP.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP
  have hJ_lp : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.1) 2 P := memLp_fst_of_pack hJ_lp
  have hYZ_lp : MemLp (fun p : H_X × H_Y × H_Z ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) 2 P := memLp_snd_pair_of_pack hJ_lp
  have hY_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.2.1) 2 P := memLp_snd_fst_of_pack hJ_lp
  have hZ_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.2.2) 2 P := memLp_snd_snd_of_pack hJ_lp
  let YZ : H_X × H_Y × H_Z → WithLp 2 (H_Y × H_Z) := fun p ↦ inlL2 p.2.1 + inrL2 p.2.2
  let εX : H_X × H_Y × H_Z → H_X := fun p ↦ p.1 - BX p.2.2
  let εY : H_X × H_Y × H_Z → H_Y := fun p ↦ p.2.1 - BY p.2.2
  have hεX_lp : MemLp εX 2 P := hX_lp.sub (BX.comp_memLp' hZ_lp)
  have hεY_lp : MemLp εY 2 P := hY_lp.sub (BY.comp_memLp' hZ_lp)
  let L_εY : WithLp 2 (H_X × WithLp 2 (H_Y × H_Z)) →L[ℝ] H_Y :=
    (WithLp.fstL 2 ℝ H_Y H_Z - BY ∘L WithLp.sndL 2 ℝ H_Y H_Z) ∘L
      WithLp.sndL 2 ℝ H_X (WithLp 2 (H_Y × H_Z))
  have hker_adj_εY : LinearMap.ker (adjoint L_εY).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    change adjoint L_εY y = 0 at hy
    have h1 : WithLp.fstL 2 ℝ H_Y H_Z (WithLp.sndL 2 ℝ H_X _ (adjoint L_εY y)) = y := by
      dsimp only [L_εY]
      rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_comp,
        adjoint_fstL2, adjoint_sndL2, adjoint_sndL2]
      simp [inlL2, inrL2]
    rw [hy, map_zero, map_zero] at h1
    exact h1.symm
  have hεY_G_ker := isGaussian_and_ker_covOp_comp (P := P) measurable_packJointHilbert hP.2
    L_εY hker_adj_εY
  have hεY_fn : (fun p : H_X × H_Y × H_Z ↦ L_εY (packJointHilbert p)) = εY := by
    funext p; simp [L_εY, εY, packJointHilbert, inlL2, inrL2]
  rw [hεY_fn] at hεY_G_ker
  let e_εY : H_Y ≃L[ℝ] H_Y :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofInjectiveEndo (covOp P εY).toLinearMap (LinearMap.ker_eq_bot.1 hεY_G_ker.2))
  let D_XY : H_Y →L[ℝ] H_X := crossCovOp P εX εY ∘L (e_εY.symm : H_Y →L[ℝ] H_Y)
  have hD_XY : D_XY ∘L covOp P εY = crossCovOp P εX εY := by
    apply ContinuousLinearMap.ext; intro y
    exact congrArg (crossCovOp P εX εY) (e_εY.symm_apply_apply y)
  let L_resY : WithLp 2 (H_Y × H_Z) →L[ℝ] H_Y :=
    WithLp.fstL 2 ℝ H_Y H_Z - BY ∘L WithLp.sndL 2 ℝ H_Y H_Z
  let AX : WithLp 2 (H_Y × H_Z) →L[ℝ] H_X := D_XY ∘L L_resY + BX ∘L WithLp.sndL 2 ℝ H_Y H_Z
  refine ⟨AX, ?_⟩
  have hεX_Z : crossCovOp P εX (fun p ↦ p.2.2) = 0 := by
    change crossCovOp P (fun p ↦ p.1 - BX p.2.2) (fun p ↦ p.2.2) = 0
    rw [crossCovOp_sub_left hX_lp (memLp_comp_clm BX hZ_lp) hZ_lp]
    have haff := crossCovOp_affine hZ_lp hZ_lp BX (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at haff
    change crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2) -
      crossCovOp P (fun p ↦ BX p.2.2) (fun p ↦ p.2.2) = 0
    rw [haff]
    exact sub_eq_zero.2 hBX.symm
  have hεY_Z : crossCovOp P εY (fun p ↦ p.2.2) = 0 := by
    change crossCovOp P (fun p ↦ p.2.1 - BY p.2.2) (fun p ↦ p.2.2) = 0
    rw [crossCovOp_sub_left hY_lp (memLp_comp_clm BY hZ_lp) hZ_lp]
    have haff := crossCovOp_affine hZ_lp hZ_lp BY (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at haff
    change crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2) -
      crossCovOp P (fun p ↦ BY p.2.2) (fun p ↦ p.2.2) = 0
    rw [haff]
    exact sub_eq_zero.2 hBY.symm
  let G_Z : H_Z →L[ℝ] WithLp 2 (H_Y × H_Z) := inlL2 ∘L BY + inrL2
  have hYZ_decomp : YZ = fun p ↦ (inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) (εY p) + G_Z p.2.2 := by
    funext p
    apply (WithLp.equiv 2 _).injective; ext1 <;> simp [YZ, εY, G_Z, inlL2, inrL2]
  have hεY_YZ_cc : crossCovOp P εY YZ = crossCovOp P εY εY ∘L WithLp.fstL 2 ℝ H_Y H_Z := by
    rw [hYZ_decomp, crossCovOp_add_right hεY_lp
      (memLp_comp_clm (inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) hεY_lp)
      (memLp_comp_clm G_Z hZ_lp)]
    have hGZ0 : crossCovOp P εY (fun p ↦ G_Z p.2.2) = 0 := by
      have haff := crossCovOp_affine hεY_lp hZ_lp (ContinuousLinearMap.id ℝ H_Y) G_Z 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp] at haff
      rw [haff, hεY_Z, ContinuousLinearMap.zero_comp]
    have haff2 := crossCovOp_affine hεY_lp hεY_lp (ContinuousLinearMap.id ℝ H_Y)
      (inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp,
      adjoint_inlL2] at haff2
    rw [hGZ0, add_zero, haff2]
  have hεX_YZ_cc : crossCovOp P εX YZ = crossCovOp P εX εY ∘L WithLp.fstL 2 ℝ H_Y H_Z := by
    rw [hYZ_decomp, crossCovOp_add_right hεX_lp
      (memLp_comp_clm (inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) hεY_lp)
      (memLp_comp_clm G_Z hZ_lp)]
    have hGZ0 : crossCovOp P εX (fun p ↦ G_Z p.2.2) = 0 := by
      have haff := crossCovOp_affine hεX_lp hZ_lp (ContinuousLinearMap.id ℝ H_X) G_Z 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp] at haff
      rw [haff, hεX_Z, ContinuousLinearMap.zero_comp]
    have haff2 := crossCovOp_affine hεX_lp hεY_lp (ContinuousLinearMap.id ℝ H_X)
      (inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp,
      adjoint_inlL2] at haff2
    rw [hGZ0, add_zero, haff2]
  have hεY_YZ : L_resY ∘L covOp P YZ = crossCovOp P εY YZ := by
    have h := crossCovOp_affine hYZ_lp hYZ_lp L_resY
      (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z))) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at h
    have hfn : (fun p ↦ L_resY (YZ p)) = εY := by
      funext p; simp [L_resY, YZ, εY, inlL2, inrL2]
    rw [hfn] at h
    exact h.symm
  have hZ_YZ : WithLp.sndL 2 ℝ H_Y H_Z ∘L covOp P YZ = crossCovOp P (fun p ↦ p.2.2) YZ := by
    have h := crossCovOp_affine hYZ_lp hYZ_lp (WithLp.sndL 2 ℝ H_Y H_Z)
      (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z))) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at h
    have hfn : (fun p ↦ WithLp.sndL 2 ℝ H_Y H_Z (YZ p)) = fun p ↦ p.2.2 := by
      funext p; simp [YZ, inlL2, inrL2]
    rw [hfn] at h
    exact h.symm
  have hX_split : crossCovOp P (fun p ↦ p.1) YZ =
      crossCovOp P εX YZ + BX ∘L crossCovOp P (fun p ↦ p.2.2) YZ := by
    have hdiff := crossCovOp_sub_left hX_lp (memLp_comp_clm BX hZ_lp) hYZ_lp
    change crossCovOp P εX YZ =
      crossCovOp P (fun p ↦ p.1) YZ - crossCovOp P (fun p ↦ BX p.2.2) YZ at hdiff
    have hBX_YZ : crossCovOp P (fun p ↦ BX p.2.2) YZ =
        BX ∘L crossCovOp P (fun p ↦ p.2.2) YZ := by
      have h := crossCovOp_affine hZ_lp hYZ_lp BX
        (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z))) 0 0
      simpa only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] using h
    rw [hBX_YZ] at hdiff
    exact sub_eq_iff_eq_add.1 hdiff.symm
  change AX ∘L covOp P YZ = crossCovOp P (fun p ↦ p.1) YZ
  dsimp only [AX]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc D_XY,
    ContinuousLinearMap.comp_assoc BX, hεY_YZ, hZ_YZ,
    hεY_YZ_cc, ← ContinuousLinearMap.comp_assoc,
    show crossCovOp P εY εY = covOp P εY from rfl, hD_XY,
    ← hεX_YZ_cc, ← hX_split]

/-- Swapping $X$ and $Y$ (`(x, y, z) ↦ (y, x, z)`) preserves `hilbertGaussianFLMClass`. -/
theorem swapXY_mem_hilbertGaussianFLMClass {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertGaussianFLMClass H_X H_Y H_Z) :
    P.map (fun p : H_X × H_Y × H_Z ↦ (p.2.1, p.1, p.2.2)) ∈
      hilbertGaussianFLMClass H_Y H_X H_Z := by
  let E_sw : (H_X × H_Y × H_Z) ≃L[ℝ] (H_Y × H_X × H_Z) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ H_Y H_Z ∘L ContinuousLinearMap.snd ℝ H_X (H_Y × H_Z))
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ H_X (H_Y × H_Z))
          (ContinuousLinearMap.snd ℝ H_Y H_Z ∘L ContinuousLinearMap.snd ℝ H_X (H_Y × H_Z))))
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ H_X H_Z ∘L ContinuousLinearMap.snd ℝ H_Y (H_X × H_Z))
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ H_Y (H_X × H_Z))
          (ContinuousLinearMap.snd ℝ H_X H_Z ∘L ContinuousLinearMap.snd ℝ H_Y (H_X × H_Z))))
      (fun ⟨_, _, _⟩ ↦ rfl) (fun ⟨_, _, _⟩ ↦ rfl)
  rcases mem_hilbertGaussianFLMClass.1 hP with ⟨hP_ns, ⟨BX, BY, hBX, hBY⟩, hAX, hAY⟩
  have : IsGaussian (P.map packJointHilbert) := hP_ns.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP_ns
  have hPsw_ns : P.map E_sw ∈ hilbertNonsingularGaussianClass H_Y H_X H_Z := by
    simpa only [add_zero] using map_affine_mem_hilbertNonsingularGaussianClass hP_ns E_sw 0
  let P' := P.map (fun p : H_X × H_Y × H_Z ↦ (p.2.1, p.1, p.2.2))
  have hP'_eq : P.map (fun p : H_X × H_Y × H_Z ↦ (p.2.1, p.1, p.2.2)) = P.map E_sw := rfl
  have : IsGaussian (P'.map packJointHilbert) := hPsw_ns.1
  have : IsProbabilityMeasure P' :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hPsw_ns
  have hJ_lp : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hJ'_lp : MemLp (packJointHilbert : H_Y × H_X × H_Z → _) 2 P' :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hY'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.1) 2 P' := memLp_fst_of_pack hJ'_lp
  have hXZ'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_X × H_Z))) 2 P' := memLp_snd_pair_of_pack hJ'_lp
  have hX'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.2.1) 2 P' := memLp_snd_fst_of_pack hJ'_lp
  have hZ'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.2.2) 2 P' := memLp_snd_snd_of_pack hJ'_lp
  have hYZ'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦
      (inlL2 q.1 + inrL2 q.2.2 : WithLp 2 (H_Y × H_Z))) 2 P' :=
    memLp_inl_add_inr hY'_lp hZ'_lp
  have hEsw_m := E_sw.continuous.measurable
  have hqX_m : Measurable (fun q : H_Y × H_X × H_Z ↦ q.2.1) := measurable_fst.comp measurable_snd
  refine mem_hilbertGaussianFLMClass.2 ⟨hPsw_ns, ⟨BY, BX, ?_, ?_⟩, ?_, ?_⟩
  · unfold covOp
    rw [hP'_eq, crossCovOp_map_eq hEsw_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEsw_m measurable_fst measurable_proj3 hY'_lp hZ'_lp]
    exact hBY
  · unfold covOp
    rw [hP'_eq, crossCovOp_map_eq hEsw_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEsw_m hqX_m measurable_proj3 hX'_lp hZ'_lp]
    exact hBX
  · intro hfinY
    obtain ⟨AY, hAY_eq⟩ := hAY hfinY
    refine ⟨AY, ?_⟩
    unfold covOp
    have hXZ_m : Measurable (fun q : H_Y × H_X × H_Z ↦
        (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_X × H_Z))) :=
      (inlL2.continuous.measurable.comp hqX_m).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    rw [hP'_eq, crossCovOp_map_eq hEsw_m hXZ_m hXZ_m hXZ'_lp hXZ'_lp,
      crossCovOp_map_eq hEsw_m measurable_fst hXZ_m hY'_lp hXZ'_lp]
    exact hAY_eq
  · intro hfinX
    obtain ⟨AX, hAX_eq⟩ := hAX hfinX
    refine ⟨AX, ?_⟩
    unfold covOp
    have hYZ_m : Measurable (fun q : H_Y × H_X × H_Z ↦
        (inlL2 q.1 + inrL2 q.2.2 : WithLp 2 (H_Y × H_Z))) :=
      (inlL2.continuous.measurable.comp measurable_fst).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    rw [hP'_eq, crossCovOp_map_eq hEsw_m hYZ_m hYZ_m hYZ'_lp hYZ'_lp,
      crossCovOp_map_eq hEsw_m hqX_m hYZ_m hX'_lp hYZ'_lp]
    exact hAX_eq

/-- Transporting the first space $H_X$ through a `ContinuousLinearEquiv` preserves
`hilbertGaussianFLMClass`. -/
theorem map_fst_cle_mem_hilbertGaussianFLMClass {H_X H_X' H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_X'] [InnerProductSpace ℝ H_X'] [CompleteSpace H_X']
    [SecondCountableTopology H_X'] [MeasurableSpace H_X'] [BorelSpace H_X']
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (eX : H_X ≃L[ℝ] H_X')
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertGaussianFLMClass H_X H_Y H_Z) :
    P.map (fun p : H_X × H_Y × H_Z ↦ (eX p.1, p.2.1, p.2.2)) ∈
      hilbertGaussianFLMClass H_X' H_Y H_Z := by
  let E_tr : (H_X × H_Y × H_Z) ≃L[ℝ] (H_X' × H_Y × H_Z) :=
    eX.prodCongr (ContinuousLinearEquiv.refl ℝ (H_Y × H_Z))
  rcases mem_hilbertGaussianFLMClass.1 hP with ⟨hP_ns, ⟨BX, BY, hBX, hBY⟩, hAX, hAY⟩
  have : IsGaussian (P.map packJointHilbert) := hP_ns.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP_ns
  have hP'_ns : P.map E_tr ∈ hilbertNonsingularGaussianClass H_X' H_Y H_Z := by
    simpa only [add_zero] using map_affine_mem_hilbertNonsingularGaussianClass hP_ns E_tr 0
  let P' := P.map (fun p : H_X × H_Y × H_Z ↦ (eX p.1, p.2.1, p.2.2))
  have : IsGaussian (P'.map packJointHilbert) := hP'_ns.1
  have : IsProbabilityMeasure P' :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP'_ns
  have hJ_lp : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.1) 2 P := memLp_fst_of_pack hJ_lp
  have hYZ_lp : MemLp (fun p : H_X × H_Y × H_Z ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) 2 P := memLp_snd_pair_of_pack hJ_lp
  have hY_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.2.1) 2 P := memLp_snd_fst_of_pack hJ_lp
  have hZ_lp : MemLp (fun p : H_X × H_Y × H_Z ↦ p.2.2) 2 P := memLp_snd_snd_of_pack hJ_lp
  have hJ'_lp : MemLp (packJointHilbert : H_X' × H_Y × H_Z → _) 2 P' :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX'_lp : MemLp (fun q : H_X' × H_Y × H_Z ↦ q.1) 2 P' := memLp_fst_of_pack hJ'_lp
  have hYZ'_lp : MemLp (fun q : H_X' × H_Y × H_Z ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_Y × H_Z))) 2 P' := memLp_snd_pair_of_pack hJ'_lp
  have hY'_lp : MemLp (fun q : H_X' × H_Y × H_Z ↦ q.2.1) 2 P' := memLp_snd_fst_of_pack hJ'_lp
  have hZ'_lp : MemLp (fun q : H_X' × H_Y × H_Z ↦ q.2.2) 2 P' := memLp_snd_snd_of_pack hJ'_lp
  have hP'_eq : P.map (fun p : H_X × H_Y × H_Z ↦ (eX p.1, p.2.1, p.2.2)) = P.map E_tr := rfl
  have hEtr_m := E_tr.continuous.measurable
  have hBX' : (eX.toContinuousLinearMap ∘L BX) ∘L covOp P' (fun q ↦ q.2.2) =
      crossCovOp P' (fun q ↦ q.1) (fun q ↦ q.2.2) := by
    unfold covOp; dsimp only [P']
    rw [hP'_eq, crossCovOp_map_eq hEtr_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEtr_m measurable_fst measurable_proj3 hX'_lp hZ'_lp]
    dsimp only [E_tr, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    have haff := crossCovOp_affine hX_lp hZ_lp eX.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at haff
    change (eX.toContinuousLinearMap ∘L BX) ∘L covOp P (fun p ↦ p.2.2) =
      crossCovOp P (fun p ↦ eX.toContinuousLinearMap p.1) (fun p ↦ p.2.2)
    rw [haff, ContinuousLinearMap.comp_assoc, hBX]
  have hqY'_m : Measurable (fun q : H_X' × H_Y × H_Z ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hBY' : BY ∘L covOp P' (fun q ↦ q.2.2) =
      crossCovOp P' (fun q ↦ q.2.1) (fun q ↦ q.2.2) := by
    unfold covOp; dsimp only [P']
    rw [hP'_eq, crossCovOp_map_eq hEtr_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEtr_m hqY'_m measurable_proj3 hY'_lp hZ'_lp]
    exact hBY
  refine mem_hilbertGaussianFLMClass.2 ⟨hP'_ns, ⟨eX.toContinuousLinearMap ∘L BX, BY, hBX', hBY'⟩,
    ?_, ?_⟩
  · intro hfinX'
    have : FiniteDimensional ℝ H_X' := hfinX'
    have hfinX : FiniteDimensional ℝ H_X := eX.symm.toLinearEquiv.finiteDimensional
    obtain ⟨AX, hAX_eq⟩ := hAX hfinX
    refine ⟨eX.toContinuousLinearMap ∘L AX, ?_⟩
    unfold covOp
    have hYZ_m : Measurable (fun q : H_X' × H_Y × H_Z ↦
        (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_Y × H_Z))) :=
      (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    rw [hP'_eq, crossCovOp_map_eq hEtr_m hYZ_m hYZ_m hYZ'_lp hYZ'_lp,
      crossCovOp_map_eq hEtr_m measurable_fst hYZ_m hX'_lp hYZ'_lp]
    dsimp only [E_tr, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    have haff := crossCovOp_affine hX_lp hYZ_lp eX.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z))) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at haff
    change (eX.toContinuousLinearMap ∘L AX) ∘L
        covOp P (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) =
      crossCovOp P (fun p ↦ eX.toContinuousLinearMap p.1)
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))
    rw [haff, ContinuousLinearMap.comp_assoc, hAX_eq]
  · intro hfinY
    obtain ⟨AY, hAY_eq⟩ := hAY hfinY
    let L_x : WithLp 2 (H_X' × H_Z) →L[ℝ] WithLp 2 (H_X × H_Z) :=
      inlL2 ∘L eX.symm.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ H_X' H_Z +
        inrL2 ∘L WithLp.sndL 2 ℝ H_X' H_Z
    let M_x : WithLp 2 (H_X × H_Z) →L[ℝ] WithLp 2 (H_X' × H_Z) :=
      inlL2 ∘L eX.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ H_X H_Z +
        inrL2 ∘L WithLp.sndL 2 ℝ H_X H_Z
    have hLM : L_x ∘L M_x = ContinuousLinearMap.id ℝ (WithLp 2 (H_X × H_Z)) := by
      apply ContinuousLinearMap.ext; intro v; apply (WithLp.equiv 2 _).injective; ext1 <;>
        simp [L_x, M_x, inlL2, inrL2]
    refine ⟨AY ∘L L_x, ?_⟩
    have hXZ'_lp : MemLp (fun q : H_X' × H_Y × H_Z ↦
        (inlL2 q.1 + inrL2 q.2.2 : WithLp 2 (H_X' × H_Z))) 2 P' :=
      memLp_inl_add_inr hX'_lp hZ'_lp
    have hXZ_lp : MemLp (fun p : H_X × H_Y × H_Z ↦
        (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z))) 2 P :=
      memLp_inl_add_inr hX_lp hZ_lp
    unfold covOp
    have hXZ'_m : Measurable (fun q : H_X' × H_Y × H_Z ↦
        (inlL2 q.1 + inrL2 q.2.2 : WithLp 2 (H_X' × H_Z))) :=
      (inlL2.continuous.measurable.comp measurable_fst).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    rw [hP'_eq, crossCovOp_map_eq hEtr_m hXZ'_m hXZ'_m hXZ'_lp hXZ'_lp,
      crossCovOp_map_eq hEtr_m hqY'_m hXZ'_m hY'_lp hXZ'_lp]
    have hfn_M : (fun p : H_X × H_Y × H_Z ↦
        (inlL2 (E_tr p).1 + inrL2 (E_tr p).2.2 : WithLp 2 (H_X' × H_Z))) =
        fun p ↦ M_x (inlL2 p.1 + inrL2 p.2.2) + 0 := by
      funext p; apply (WithLp.equiv 2 _).injective; ext1 <;>
        simp [E_tr, M_x, inlL2, inrL2]
    have hfn_Y : (fun p : H_X × H_Y × H_Z ↦ (E_tr p).2.1) =
        fun p ↦ (ContinuousLinearMap.id ℝ H_Y) p.2.1 + 0 := by
      funext p; simp [E_tr]
    rw [hfn_M, crossCovOp_affine hXZ_lp hXZ_lp M_x M_x 0 0,
      hfn_Y, crossCovOp_affine hY_lp hXZ_lp (ContinuousLinearMap.id ℝ H_Y) M_x 0 0,
      ContinuousLinearMap.id_comp]
    have h1 : (AY ∘L L_x) ∘L (M_x ∘L crossCovOp P
        (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z)))
        (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z))) ∘L adjoint M_x) =
        (AY ∘L (L_x ∘L M_x) ∘L covOp P
          (fun p ↦ (inlL2 p.1 + inrL2 p.2.2 : WithLp 2 (H_X × H_Z)))) ∘L adjoint M_x := by
      apply ContinuousLinearMap.ext; intro v; simp [covOp]
    rw [h1, hLM, ContinuousLinearMap.id_comp, hAY_eq]

/-- When both $H_X$ and $H_Y$ are finite-dimensional, membership in `hilbertGaussianFLMClass`
requires only membership in `hilbertNonsingularGaussianClass` together with bounded $Z$-regression
operators `BX` and `BY`. -/
theorem mem_hilbertGaussianFLMClass_of_finDim_XY {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [FiniteDimensional ℝ H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [FiniteDimensional ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z)
    (hreg : ∃ (BX : H_Z →L[ℝ] H_X) (BY : H_Z →L[ℝ] H_Y),
      BX ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      BY ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2)) :
    P ∈ hilbertGaussianFLMClass H_X H_Y H_Z := by
  rcases hreg with ⟨BX, BY, hBX, hBY⟩
  refine mem_hilbertGaussianFLMClass.2 ⟨hP, ⟨BX, BY, hBX, hBY⟩,
    fun _ ↦ exists_jointReg_of_finDim_covariate hP BX BY hBX hBY, fun _ ↦ ?_⟩
  let E_sw : (H_X × H_Y × H_Z) ≃L[ℝ] (H_Y × H_X × H_Z) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ H_Y H_Z ∘L ContinuousLinearMap.snd ℝ H_X (H_Y × H_Z))
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ H_X (H_Y × H_Z))
          (ContinuousLinearMap.snd ℝ H_Y H_Z ∘L ContinuousLinearMap.snd ℝ H_X (H_Y × H_Z))))
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ H_X H_Z ∘L ContinuousLinearMap.snd ℝ H_Y (H_X × H_Z))
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ H_Y (H_X × H_Z))
          (ContinuousLinearMap.snd ℝ H_X H_Z ∘L ContinuousLinearMap.snd ℝ H_Y (H_X × H_Z))))
      (fun ⟨_, _, _⟩ ↦ rfl) (fun ⟨_, _, _⟩ ↦ rfl)
  have : IsGaussian (P.map packJointHilbert) := hP.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP
  have hPsw_ns : P.map E_sw ∈ hilbertNonsingularGaussianClass H_Y H_X H_Z := by
    simpa only [add_zero] using map_affine_mem_hilbertNonsingularGaussianClass hP E_sw 0
  have : IsGaussian ((P.map E_sw).map packJointHilbert) := hPsw_ns.1
  have : IsProbabilityMeasure (P.map E_sw) :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hPsw_ns
  have hJ'_lp : MemLp (packJointHilbert : H_Y × H_X × H_Z → _) 2 (P.map E_sw) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hEsw_m := E_sw.continuous.measurable
  have hY'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.1) 2 (P.map E_sw) :=
    memLp_fst_of_pack hJ'_lp
  have hXZ'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_X × H_Z))) 2 (P.map E_sw) :=
    memLp_snd_pair_of_pack hJ'_lp
  have hX'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.2.1) 2 (P.map E_sw) :=
    memLp_snd_fst_of_pack hJ'_lp
  have hZ'_lp : MemLp (fun q : H_Y × H_X × H_Z ↦ q.2.2) 2 (P.map E_sw) :=
    memLp_snd_snd_of_pack hJ'_lp
  have hBY_sw : BY ∘L covOp (P.map E_sw) (fun q ↦ q.2.2) =
      crossCovOp (P.map E_sw) (fun q ↦ q.1) (fun q ↦ q.2.2) := by
    unfold covOp
    rw [crossCovOp_map_eq hEsw_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEsw_m measurable_fst measurable_proj3 hY'_lp hZ'_lp]
    exact hBY
  have hBX_sw : BX ∘L covOp (P.map E_sw) (fun q ↦ q.2.2) =
      crossCovOp (P.map E_sw) (fun q ↦ q.2.1) (fun q ↦ q.2.2) := by
    have hqX_m : Measurable (fun q : H_Y × H_X × H_Z ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    unfold covOp
    rw [crossCovOp_map_eq hEsw_m measurable_proj3 measurable_proj3 hZ'_lp hZ'_lp,
      crossCovOp_map_eq hEsw_m hqX_m measurable_proj3 hX'_lp hZ'_lp]
    exact hBX
  obtain ⟨AY, hAY⟩ := exists_jointReg_of_finDim_covariate hPsw_ns BY BX hBY_sw hBX_sw
  refine ⟨AY, ?_⟩
  unfold covOp at hAY ⊢
  have hXZ_m : Measurable (fun q : H_Y × H_X × H_Z ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (H_X × H_Z))) :=
    (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
      (inrL2.continuous.measurable.comp measurable_proj3)
  rw [crossCovOp_map_eq hEsw_m hXZ_m hXZ_m hXZ'_lp hXZ'_lp,
    crossCovOp_map_eq hEsw_m measurable_fst hXZ_m hY'_lp hXZ'_lp] at hAY
  exact hAY

/-! ## 2. Theorem 8: Hardness for Finite-Dimensional $(X, Y)$ and Infinite-Dimensional $Z$ -/

private noncomputable def reordJointCLE (E F G : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    WithLp 2 (E × WithLp 2 (F × G)) ≃L[ℝ] WithLp 2 (WithLp 2 (E × F) × G) :=
  (jointHilbertCLE E F G).symm.trans
    (((ContinuousLinearEquiv.prodAssoc ℝ E F G).symm).trans
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ G)).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (E × F)) G).symm))

/-- **Theorem 8 (`thm:gaussian-finite-dimensional-conditional-independence-testing-is-hard`,
`article.tex:1975–1996`)**: Let $H_Z$ be any infinite-dimensional separable real Hilbert space, let
$d_X, d_Y \in \mathbb{N}$, and let $Q_0 \in \mathrm{altClass}\;(\mathrm{hilbertGaussianFLMClass}\;
(\mathbb{R}^{d_X})\;(\mathbb{R}^{d_Y})\;H_Z)$. Then for any sample size $n \in \mathbb{N}$ and any
measurable test $\psi$ of size $\le \alpha$ over $\mathcal{P}_0^{Q_0}$, the power of $\psi$ against
$Q_0^{\otimes n}$ is at most $\alpha$. -/
theorem thm8_gaussian_finiteDim_XY_infiniteDim_Z_hard {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfZ : ¬ FiniteDimensional ℝ H_Z)
    (n dX dY : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)}
    (hQ₀ : Q₀ ∈ altClass
      (hilbertGaussianFLMClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z))
    {ψ : (Fin n → EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) → ℝ}
    (hψ : IsTestFunction ψ) {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass
        (hilbertGaussianFLMClass
          (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n Q₀) ψ ≤ α := by
  rcases mem_altClass.1 hQ₀ with ⟨hQ₀_flm, hQ₀_not_ci⟩
  rcases mem_hilbertGaussianFLMClass.1 hQ₀_flm with ⟨hQ₀_ns, ⟨BX₀, BY₀, hBX₀, hBY₀⟩, _, _⟩
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_ns.1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  let reordCLE := reordJointCLE (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z
  have hG_reord : IsGaussian (Q₀.map fun p ↦
      (inlL2 (inlL2 p.1 + inrL2 p.2.1 :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY))) + inrL2 p.2.2 :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) × H_Z))) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
        (inlL2 (inlL2 p.1 + inrL2 p.2.1 : _) + inrL2 p.2.2 : _)) =
        fun p ↦ reordCLE.toContinuousLinearMap (packJointHilbert p) := by
      funext ⟨x, y, z⟩
      dsimp only [reordCLE, reordJointCLE, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.trans_apply]
      rw [← jointHilbertCLE_apply, (jointHilbertCLE _ _ _).symm_apply_apply]
      apply (WithLp.equiv 2 _).injective; ext1
      · apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2]
      · simp [inlL2, inrL2]
    rw [heq]
    exact isGaussian_map_clm_comp measurable_packJointHilbert reordCLE.toContinuousLinearMap
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (inlL2 p.1 + inrL2 p.2.1 : _) + inrL2 p.2.2 : _)) := hG_reord
  have hkerZ : LinearMap.ker (covOp Q₀ (fun p ↦ p.2.2) : H_Z →ₗ[ℝ] H_Z) = ⊥ := by
    let πZ : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) →L[ℝ] H_Z :=
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dY)) H_Z ∘L
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
          (WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z))
    have h1 := isGaussian_and_ker_covOp_comp (P := Q₀) measurable_packJointHilbert hQ₀_ns.2 πZ
      (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
        apply ContinuousLinearMap.ext; intro z; dsimp [πZ]
        rw [ContinuousLinearMap.adjoint_comp, adjoint_sndL2, adjoint_sndL2]
        simp [inrL2]))
    have hfn : (fun p ↦ πZ (packJointHilbert p)) = fun p : _ × _ × H_Z ↦ p.2.2 := by
      funext p; simp [πZ, packJointHilbert, inlL2, inrL2]
    rw [hfn] at h1
    exact h1.2
  let A₀ : H_Z →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) :=
    inlL2 ∘L BX₀ + inrL2 ∘L BY₀
  have hJ_lp : MemLp (packJointHilbert : _ → _) 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX_lp : MemLp (fun p : _ × _ × H_Z ↦ p.1) 2 Q₀ := memLp_fst_of_pack hJ_lp
  have hY_lp : MemLp (fun p : _ × _ × H_Z ↦ p.2.1) 2 Q₀ := memLp_snd_fst_of_pack hJ_lp
  have hZ_lp : MemLp (fun p : _ × _ × H_Z ↦ p.2.2) 2 Q₀ := memLp_snd_snd_of_pack hJ_lp
  have hA₀ : A₀ ∘L covOp Q₀ (fun p ↦ p.2.2) =
      crossCovOp Q₀ (fun p ↦ (inlL2 p.1 + inrL2 p.2.1 :
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)))) (fun p ↦ p.2.2) := by
    dsimp only [A₀]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hBX₀, hBY₀]
    let J₁ : EuclideanSpace ℝ (Fin dX) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) := inlL2
    let J₂ : EuclideanSpace ℝ (Fin dY) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) := inrL2
    have h1 := crossCovOp_affine hX_lp hZ_lp J₁ (ContinuousLinearMap.id ℝ H_Z) 0 0
    have h2 := crossCovOp_affine hY_lp hZ_lp J₂ (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at h1 h2
    rw [← h1, ← h2]
    exact (crossCovOp_add_left (memLp_comp_clm J₁ hX_lp) (memLp_comp_clm J₂ hY_lp) hZ_lp).symm
  have hpY_m : Measurable
      (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  obtain ⟨e, he_tail⟩ := lemma4_gaussian_cond_dependence_basis_ge hinfZ Q₀
    measurable_fst hpY_m measurable_proj3
    hkerZ A₀ hA₀
  exact hardness_of_z_basis_tail_condIndep e (mem_altClass.2 ⟨hQ₀_ns, hQ₀_not_ci⟩) he_tail
    (fun P hP_ns hreg _ ↦ mem_hilbertGaussianFLMClass_of_finDim_XY hP_ns hreg)
    n hψ hsize

end Papers.arxiv_2101_07108
