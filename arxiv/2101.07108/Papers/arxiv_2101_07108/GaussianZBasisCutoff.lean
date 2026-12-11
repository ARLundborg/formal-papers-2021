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

public import Papers.arxiv_2101_07108.HilbertNonsingularGaussian

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Shared $Z$-Basis Gaussian Hardness Engine and Proposition 1

Formalization of the shared $Z$-head/tail projection-and-lifting hardness core
(`hardness_of_z_basis_tail_condIndep`) and **Proposition 1**
(`prop1_hardness_sparse_basis_dependence`, `prop1_hardness_sparse_basis_dependence_prob`,
`article.tex:647–652, 2052–2054`) of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

theorem measurable_proj3 {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    Measurable (fun p : α × β × γ ↦ p.2.2) :=
  measurable_snd.comp measurable_snd

theorem memLp_comp_clm {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {f : Ω → E} (L : E →L[ℝ] F) (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ L (f ω)) 2 μ :=
  L.comp_memLp' hf

theorem memLp_of_inlL2_add_inrL2_left {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} {f : Ω → E} {g : Ω → F}
    (h : MemLp (fun ω ↦ (inlL2 (f ω) + inrL2 (g ω) : WithLp 2 (E × F))) 2 μ) :
    MemLp f 2 μ := by
  have h1 := memLp_comp_clm (WithLp.fstL 2 ℝ E F) h
  have heq : (fun ω ↦ WithLp.fstL 2 ℝ E F (inlL2 (f ω) + inrL2 (g ω))) = f := by
    funext ω; simp [inlL2, inrL2]
  rwa [heq] at h1

theorem memLp_of_inlL2_add_inrL2_right {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} {f : Ω → E} {g : Ω → F}
    (h : MemLp (fun ω ↦ (inlL2 (f ω) + inrL2 (g ω) : WithLp 2 (E × F))) 2 μ) :
    MemLp g 2 μ := by
  have h1 := memLp_comp_clm (WithLp.sndL 2 ℝ E F) h
  have heq : (fun ω ↦ WithLp.sndL 2 ℝ E F (inlL2 (f ω) + inrL2 (g ω))) = g := by
    funext ω; simp [inlL2, inrL2]
  rwa [heq] at h1

theorem crossCovOp_map_eq {Ω₁ Ω₂ E F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω₁} [IsFiniteMeasure μ] {φ : Ω₁ → Ω₂} (hφ : Measurable φ)
    {U : Ω₂ → E} {V : Ω₂ → F} (hUm : Measurable U) (hVm : Measurable V)
    (hU : MemLp U 2 (μ.map φ)) (hV : MemLp V 2 (μ.map φ)) :
    crossCovOp (μ.map φ) U V = crossCovOp μ (fun ω ↦ U (φ ω)) (fun ω ↦ V (φ ω)) := by
  have : IsFiniteMeasure (μ.map φ) := Measure.isFiniteMeasure_map μ φ
  have hUp : MemLp (fun ω ↦ U (φ ω)) 2 μ :=
    (memLp_map_measure_iff hU.aestronglyMeasurable hφ.aemeasurable).1 hU
  have hVp : MemLp (fun ω ↦ V (φ ω)) 2 μ :=
    (memLp_map_measure_iff hV.aestronglyMeasurable hφ.aemeasurable).1 hV
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro u
  rw [inner_crossCovOp hU hV u v, inner_crossCovOp hUp hVp u v,
    integral_map hφ.aemeasurable hU.aestronglyMeasurable,
    integral_map hφ.aemeasurable hV.aestronglyMeasurable]
  exact integral_map hφ.aemeasurable
    ((((continuous_id.inner continuous_const).measurable.comp (hUm.sub measurable_const)).mul
      ((continuous_id.inner continuous_const).measurable.comp
        (hVm.sub measurable_const)))).aestronglyMeasurable

theorem crossCovOp_add_left {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A₁ A₂ : Ω → E} {B : Ω → F}
    (h1 : MemLp A₁ 2 μ) (h2 : MemLp A₂ 2 μ) (hB : MemLp B 2 μ) :
    crossCovOp μ (fun ω ↦ A₁ ω + A₂ ω) B = crossCovOp μ A₁ B + crossCovOp μ A₂ B := by
  have h12 : MemLp (fun ω ↦ A₁ ω + A₂ ω) 2 μ := h1.add h2
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro u
  rw [add_apply, inner_add_left, inner_crossCovOp h12 hB u v,
    inner_crossCovOp h1 hB u v, inner_crossCovOp h2 hB u v]
  have hm : μ[fun ω ↦ A₁ ω + A₂ ω] = μ[A₁] + μ[A₂] :=
    integral_add (h1.integrable one_le_two) (h2.integrable one_le_two)
  rw [hm]
  have hi1 : Integrable (fun ω ↦ ⟪A₁ ω - μ[A₁], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) μ :=
    ((innerSLFlip ℝ u).comp_memLp' (h1.sub (memLp_const _))).integrable_mul
      ((innerSLFlip ℝ v).comp_memLp' (hB.sub (memLp_const _)))
  have hi2 : Integrable (fun ω ↦ ⟪A₂ ω - μ[A₂], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) μ :=
    ((innerSLFlip ℝ u).comp_memLp' (h2.sub (memLp_const _))).integrable_mul
      ((innerSLFlip ℝ v).comp_memLp' (hB.sub (memLp_const _)))
  have hpt : (fun ω ↦ ⟪(A₁ ω + A₂ ω) - (μ[A₁] + μ[A₂]), u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) =
      fun ω ↦ ⟪A₁ ω - μ[A₁], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ +
        ⟪A₂ ω - μ[A₂], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ := by
    funext ω; rw [add_sub_add_comm, inner_add_left, add_mul]
  rw [hpt, integral_add hi1 hi2]

theorem crossCovOp_add_right {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → E} {B₁ B₂ : Ω → F}
    (hA : MemLp A 2 μ) (h1 : MemLp B₁ 2 μ) (h2 : MemLp B₂ 2 μ) :
    crossCovOp μ A (fun ω ↦ B₁ ω + B₂ ω) = crossCovOp μ A B₁ + crossCovOp μ A B₂ := by
  have h12 : MemLp (fun ω ↦ B₁ ω + B₂ ω) 2 μ := h1.add h2
  rw [← adjoint_crossCovOp hA h12, crossCovOp_add_left h1 h2 hA,
    map_add, adjoint_crossCovOp hA h1, adjoint_crossCovOp hA h2]

theorem crossCovOp_sub_left {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A₁ A₂ : Ω → E} {B : Ω → F}
    (h1 : MemLp A₁ 2 μ) (h2 : MemLp A₂ 2 μ) (hB : MemLp B 2 μ) :
    crossCovOp μ (fun ω ↦ A₁ ω - A₂ ω) B = crossCovOp μ A₁ B - crossCovOp μ A₂ B := by
  have h12 : MemLp (fun ω ↦ A₁ ω - A₂ ω) 2 μ := h1.sub h2
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro u
  rw [sub_apply, inner_sub_left, inner_crossCovOp h12 hB u v,
    inner_crossCovOp h1 hB u v, inner_crossCovOp h2 hB u v]
  have hm : μ[fun ω ↦ A₁ ω - A₂ ω] = μ[A₁] - μ[A₂] :=
    integral_sub (h1.integrable one_le_two) (h2.integrable one_le_two)
  rw [hm]
  have hi1 : Integrable (fun ω ↦ ⟪A₁ ω - μ[A₁], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) μ :=
    ((innerSLFlip ℝ u).comp_memLp' (h1.sub (memLp_const _))).integrable_mul
      ((innerSLFlip ℝ v).comp_memLp' (hB.sub (memLp_const _)))
  have hi2 : Integrable (fun ω ↦ ⟪A₂ ω - μ[A₂], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) μ :=
    ((innerSLFlip ℝ u).comp_memLp' (h2.sub (memLp_const _))).integrable_mul
      ((innerSLFlip ℝ v).comp_memLp' (hB.sub (memLp_const _)))
  have hpt : (fun ω ↦ ⟪(A₁ ω - A₂ ω) - (μ[A₁] - μ[A₂]), u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ) =
      fun ω ↦ ⟪A₁ ω - μ[A₁], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ -
        ⟪A₂ ω - μ[A₂], u⟫_ℝ * ⟪B ω - μ[B], v⟫_ℝ := by
    funext ω; rw [sub_sub_sub_comm, inner_sub_left, sub_mul]
  rw [hpt, integral_sub hi1 hi2]

theorem memLp_fst_of_pack {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hJ : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P) :
    MemLp (fun p ↦ p.1) 2 P :=
  memLp_of_inlL2_add_inrL2_left hJ

theorem memLp_snd_pair_of_pack {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hJ : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P) :
    MemLp (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) 2 P :=
  memLp_of_inlL2_add_inrL2_right hJ

theorem memLp_snd_fst_of_pack {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hJ : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P) :
    MemLp (fun p ↦ p.2.1) 2 P :=
  memLp_of_inlL2_add_inrL2_left (memLp_snd_pair_of_pack hJ)

theorem memLp_snd_snd_of_pack {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hJ : MemLp (packJointHilbert : H_X × H_Y × H_Z → _) 2 P) :
    MemLp (fun p ↦ p.2.2) 2 P :=
  memLp_of_inlL2_add_inrL2_right (memLp_snd_pair_of_pack hJ)

theorem measurable_inlL2_add_inrL2 (A B : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] :
    Measurable (fun p : A × B ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (A × B))) :=
  ((inlL2 : A →L[ℝ] WithLp 2 (A × B)).continuous.measurable.comp measurable_fst).add
    ((inrL2 : B →L[ℝ] WithLp 2 (A × B)).continuous.measurable.comp measurable_snd)

theorem map_inlL2_add_inrL2_prod {Ω₁ Ω₂ A B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [SigmaFinite ν]
    {f : Ω₁ → A} {g : Ω₂ → B} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f x.1) + inrL2 (g x.2) : WithLp 2 (A × B))) =
      ((μ.map f).prod (ν.map g)).map
        (fun p : A × B ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (A × B))) := by
  rw [Measure.map_prod_map μ ν hf hg,
    Measure.map_map (measurable_inlL2_add_inrL2 A B) (hf.prodMap hg)]
  rfl

theorem indepFun_comp_fst_snd {Ω₁ Ω₂ A B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {f : Ω₁ → A} {g : Ω₂ → B} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun x : Ω₁ × Ω₂ ↦ f x.1) (fun x : Ω₁ × Ω₂ ↦ g x.2) (μ.prod ν) := by
  change IndepFun (f ∘ Prod.fst) (g ∘ Prod.snd) (μ.prod ν)
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp measurable_fst).aemeasurable (hg.comp measurable_snd).aemeasurable]
  have h1 : (μ.prod ν).map (f ∘ Prod.fst) = μ.map f := by
    rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (μ.prod ν).map (g ∘ Prod.snd) = ν.map g := by
    rw [← Measure.map_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, h2, Measure.map_prod_map μ ν hf hg]
  rfl

theorem isGaussian_prod_comp_inl_add_inr {Ω₁ Ω₂ H₁ H₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    {f₁ : Ω₁ → H₁} {f₂ : Ω₂ → H₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    [IsGaussian (μ₁.map f₁)] [IsGaussian (μ₂.map f₂)] :
    IsGaussian ((μ₁.prod μ₂).map
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))) := by
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).1 inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).1 inferInstance
  rw [map_inlL2_add_inrL2_prod μ₁ μ₂ hf₁ hf₂]
  exact (isGaussian_prod_hilbert (μ₁.map f₁) (μ₂.map f₂)).1

theorem crossCovOp_prod_comp_fst_snd_eq_zero {Ω₁ Ω₂ H₁ H₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    {f₁ : Ω₁ → H₁} {f₂ : Ω₂ → H₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    [IsGaussian (μ₁.map f₁)] [IsGaussian (μ₂.map f₂)] :
    crossCovOp (μ₁.prod μ₂) (fun x : Ω₁ × Ω₂ ↦ f₁ x.1) (fun x : Ω₁ × Ω₂ ↦ f₂ x.2) = 0 := by
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).1 inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).1 inferInstance
  have : IsGaussian ((μ₁.prod μ₂).map
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))) :=
    isGaussian_prod_comp_inl_add_inr μ₁ μ₂ hf₁ hf₂
  have hf₁_m : Measurable (fun x : Ω₁ × Ω₂ ↦ f₁ x.1) := hf₁.comp measurable_fst
  have hf₂_m : Measurable (fun x : Ω₁ × Ω₂ ↦ f₂ x.2) := hf₂.comp measurable_snd
  exact (prop5_gaussian_indep_iff_crossCov_zero (μ₁.prod μ₂) hf₁_m hf₂_m).1
    (indepFun_comp_fst_snd μ₁ μ₂ hf₁ hf₂)

theorem isGaussian_and_ker_covOp_prod_inl_add_inr {Ω₁ Ω₂ H₁ H₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    {f₁ : Ω₁ → H₁} {f₂ : Ω₂ → H₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    [IsGaussian (μ₁.map f₁)] [IsGaussian (μ₂.map f₂)]
    (hker₁ : LinearMap.ker (covOp μ₁ f₁).toLinearMap = ⊥)
    (hker₂ : LinearMap.ker (covOp μ₂ f₂).toLinearMap = ⊥) :
    IsGaussian ((μ₁.prod μ₂).map
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))) ∧
    LinearMap.ker (covOp (μ₁.prod μ₂)
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))).toLinearMap =
      ⊥ := by
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).1 inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).1 inferInstance
  have hG : IsGaussian ((μ₁.prod μ₂).map
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))) :=
    isGaussian_prod_comp_inl_add_inr μ₁ μ₂ hf₁ hf₂
  have : IsGaussian ((μ₁.prod μ₂).map
      (fun x : Ω₁ × Ω₂ ↦ (inlL2 (f₁ x.1) + inrL2 (f₂ x.2) : WithLp 2 (H₁ × H₂)))) := hG
  have hm1 : (μ₁.prod μ₂).map (fun x : Ω₁ × Ω₂ ↦ f₁ x.1) = μ₁.map f₁ := by
    change (μ₁.prod μ₂).map (f₁ ∘ Prod.fst) = _
    rw [← Measure.map_map hf₁ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hm2 : (μ₁.prod μ₂).map (fun x : Ω₁ × Ω₂ ↦ f₂ x.2) = μ₂.map f₂ := by
    change (μ₁.prod μ₂).map (f₂ ∘ Prod.snd) = _
    rw [← Measure.map_map hf₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hf₁_m : Measurable (fun x : Ω₁ × Ω₂ ↦ f₁ x.1) := hf₁.comp measurable_fst
  have hf₂_m : Measurable (fun x : Ω₁ × Ω₂ ↦ f₂ x.2) := hf₂.comp measurable_snd
  have h1_lp : MemLp (fun x : Ω₁ × Ω₂ ↦ f₁ x.1) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf₁_m.aemeasurable).1
      (by rw [hm1]; exact IsGaussian.memLp_two_id)
  have h2_lp : MemLp (fun x : Ω₁ × Ω₂ ↦ f₂ x.2) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf₂_m.aemeasurable).1
      (by rw [hm2]; exact IsGaussian.memLp_two_id)
  have hcc0 := crossCovOp_prod_comp_fst_snd_eq_zero μ₁ μ₂ hf₁ hf₂
  have h1_orig : MemLp f₁ 2 μ₁ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf₁.aemeasurable).1 IsGaussian.memLp_two_id
  have h2_orig : MemLp f₂ 2 μ₂ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf₂.aemeasurable).1 IsGaussian.memLp_two_id
  have hk1 : LinearMap.ker (covOp (μ₁.prod μ₂) (fun x ↦ f₁ x.1)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator h1_lp, hm1,
      ← covOp_eq_centeredCovarianceOperator h1_orig]
    exact hker₁
  have hk2 : LinearMap.ker (covOp (μ₁.prod μ₂) (fun x ↦ f₂ x.2)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator h2_lp, hm2,
      ← covOp_eq_centeredCovarianceOperator h2_orig]
    exact hker₂
  exact ⟨hG, ker_covOp_inl_add_inr_of_crossCov_zero h1_lp h2_lp hcc0 hk1 hk2⟩

/-! ## 1. Shared $Z$-Head/Tail Gaussian Hardness Engine (`hardness_of_z_basis_tail_condIndep`) -/

/-- Orthogonal splitting of `EuclideanSpace ℝ (Fin (d₀ + k))` into its first `d₀` and last `k`
coordinates. -/
@[expose]
noncomputable def splitFinCLE (d₀ k : ℕ) :
    EuclideanSpace ℝ (Fin (d₀ + k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin k)) where
  toFun z :=
    inlL2 (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd k i)) +
      inrL2 (WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd d₀ j))
  map_add' _ _ := by
    apply (WithLp.equiv 2 _).injective; ext1 <;>
      (apply WithLp.ofLp_injective; ext; simp [inlL2, inrL2])
  map_smul' _ _ := by
    apply (WithLp.equiv 2 _).injective; ext1 <;>
      (apply WithLp.ofLp_injective; ext; simp [inlL2, inrL2])
  invFun uw :=
    WithLp.toLp 2 fun idx ↦
      Sum.elim
        (WithLp.ofLp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k)) uw))
        (WithLp.ofLp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k)) uw))
        (finSumFinEquiv.symm idx)
  left_inv z := by
    apply WithLp.ofLp_injective; ext idx
    change Sum.elim _ _ (finSumFinEquiv.symm idx) = z.ofLp idx
    rcases h : finSumFinEquiv.symm idx with i | j
    · have hidx : idx = Fin.castAdd k i := by
        rw [← finSumFinEquiv.apply_symm_apply idx, h, finSumFinEquiv_apply_left]
      subst hidx; simp [inlL2, inrL2]
    · have hidx : idx = Fin.natAdd d₀ j := by
        rw [← finSumFinEquiv.apply_symm_apply idx, h, finSumFinEquiv_apply_right]
      subst hidx; simp [inlL2, inrL2]
  right_inv uw := by
    apply (WithLp.equiv 2 _).injective; ext1
    · apply WithLp.ofLp_injective; ext i
      dsimp only [WithLp.ofLp_toLp]
      simp [inlL2, inrL2]
    · apply WithLp.ofLp_injective; ext j
      dsimp only [WithLp.ofLp_toLp]
      simp [inlL2, inrL2]
  continuous_toFun := by
    refine Continuous.add
      ((inlL2 : EuclideanSpace ℝ (Fin d₀) →L[ℝ] _).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ) _)))
      ((inrL2 : EuclideanSpace ℝ (Fin k) →L[ℝ] _).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ) _)))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    rcases finSumFinEquiv.symm idx with i | j
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d₀ ↦ ℝ) i).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))).continuous
    · exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))).continuous

theorem map_split_mvSimpleAltLaw (dX dY d₀ k : ℕ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    (mvSimpleAltLaw dX dY (d₀ + k) ρ).map
        (fun p : MVObs dX dY (d₀ + k) ↦
          ((p.1, p.2.1, WithLp.toLp 2 fun i : Fin d₀ ↦ p.2.2.ofLp (Fin.castAdd k i)),
            WithLp.toLp 2 fun j : Fin k ↦ p.2.2.ofLp (Fin.natAdd d₀ j))) =
      (mvSimpleAltLaw dX dY d₀ ρ).prod
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  have hρ_abs : ∀ i, |ρ i| < 1 := fun i ↦ abs_lt.2 ⟨by linarith [hρ0 i], hρ1 i⟩
  have hS_psd : (mvSimpleAltCovMatrix dX dY (d₀ + k) ρ).PosSemidef :=
    (posDef_mvSimpleAltCovMatrix dX dY (d₀ + k) hρ_abs).posSemidef
  let f_idx : MVJointIdx dX dY d₀ ⊕ Fin k → MVJointIdx dX dY (d₀ + k) :=
    Sum.elim (Sum.elim Sum.inl (fun i ↦ Sum.inr (Fin.castAdd k i)))
      (fun j ↦ Sum.inr (Fin.natAdd d₀ j))
  let S_blk : Matrix (MVJointIdx dX dY d₀ ⊕ Fin k) (MVJointIdx dX dY d₀ ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (mvSimpleAltCovMatrix dX dY d₀ ρ) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)
  have hsub : (mvSimpleAltCovMatrix dX dY (d₀ + k) ρ).submatrix f_idx f_idx = S_blk := by
    ext a b
    rcases a with (s₁ | i₁) | j₁ <;> rcases b with (s₂ | i₂) | j₂
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq, Matrix.one_apply]
    · have hne : Fin.castAdd k i₁ ≠ Fin.natAdd d₀ j₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq, hne]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq]
    · have hne : Fin.natAdd d₀ j₁ ≠ Fin.castAdd k i₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq, hne]
    · simp [f_idx, S_blk, mvSimpleAltCovMatrix_eq, Matrix.one_apply]
  have hS_blk_psd : S_blk.PosSemidef := by
    rw [← hsub]
    let L : Matrix (MVJointIdx dX dY d₀ ⊕ Fin k) (MVJointIdx dX dY (d₀ + k)) ℝ :=
      (1 : Matrix _ _ ℝ).submatrix f_idx id
    have hL : L * mvSimpleAltCovMatrix dX dY (d₀ + k) ρ * Lᵀ =
        (mvSimpleAltCovMatrix dX dY (d₀ + k) ρ).submatrix f_idx f_idx := by
      ext a b; simp [L, Matrix.mul_apply, Matrix.one_apply]
    rw [← hL]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.mul_mul_conjTranspose_same L
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k)) S_blk
  let reidx : EuclideanSpace ℝ (MVJointIdx dX dY (d₀ + k)) →
      EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k) :=
    fun x ↦ WithLp.toLp 2 fun s ↦ x (f_idx s)
  have hreidx_m : Measurable reidx :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun s ↦
        (PiLp.continuous_apply 2 (fun _ : MVJointIdx dX dY (d₀ + k) ↦ ℝ) (f_idx s)).measurable)
  have hν_eq :
      (multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY (d₀ + k) ρ)).map reidx = ν := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian 0 hS_psd f_idx
    have hm0 : (WithLp.toLp 2 fun s ↦ (0 : EuclideanSpace ℝ _) (f_idx s)) = 0 := by
      apply WithLp.ofLp_injective; rfl
    rwa [hm0, hsub] at h
  have hind : IndepFun (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ν := by
    refine (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS_blk_psd).2 ?_
    ext a b; simp [S_blk]
  have hfst_m : Measurable (fun x : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k) ↦
      (EuclideanSpace.sumEquivProd x).1) := by fun_prop
  have hsnd_m : Measurable (fun x : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k) ↦
      (EuclideanSpace.sumEquivProd x).2) := by fun_prop
  have hν_fst : ν.map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY d₀ ρ) := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k)) hS_blk_psd Sum.inl
    have hm0 : (WithLp.toLp 2 fun a : MVJointIdx dX dY d₀ ↦
        (0 : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k)) (Sum.inl a)) = 0 := by
      apply WithLp.ofLp_injective; rfl
    have hs1 : S_blk.submatrix Sum.inl Sum.inl = mvSimpleAltCovMatrix dX dY d₀ ρ := by
      ext a b; simp [S_blk]
    rw [hm0, hs1] at h
    exact h
  have hν_snd : ν.map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k)) hS_blk_psd Sum.inr
    have hm0 : (WithLp.toLp 2 fun b : Fin k ↦
        (0 : EuclideanSpace ℝ (MVJointIdx dX dY d₀ ⊕ Fin k)) (Sum.inr b)) = 0 := by
      apply WithLp.ofLp_injective; rfl
    have hs2 : S_blk.submatrix Sum.inr Sum.inr = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext a b; simp [S_blk]
    rw [hm0, hs2] at h
    exact h
  have hprod_ν : ν.map (fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
      (EuclideanSpace.sumEquivProd x).2)) =
      (multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY d₀ ρ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hfst_m.aemeasurable hsnd_m.aemeasurable).1 hind,
      hν_fst, hν_snd]
  have hTarget :
      ((multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY d₀ ρ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (Prod.map (equivMVObs dX dY d₀) id) =
      (mvSimpleAltLaw dX dY d₀ ρ).prod
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [← Measure.map_prod_map _ _ (equivMVObs dX dY d₀).continuous.measurable measurable_id,
      Measure.map_id, mvSimpleAltLaw_eq]
  let splitObs : MVObs dX dY (d₀ + k) → MVObs dX dY d₀ × EuclideanSpace ℝ (Fin k) :=
    fun p ↦ ((p.1, p.2.1, WithLp.toLp 2 fun i : Fin d₀ ↦ p.2.2.ofLp (Fin.castAdd k i)),
      WithLp.toLp 2 fun j : Fin k ↦ p.2.2.ofLp (Fin.natAdd d₀ j))
  have h1_m : Measurable splitObs := by
    refine Measurable.prodMk
      (Measurable.prodMk measurable_fst
        (Measurable.prodMk (measurable_fst.comp measurable_snd)
          ((PiLp.continuous_toLp 2 _).measurable.comp
            (measurable_pi_iff.2 fun i ↦
              ((PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ)
                (Fin.castAdd k i)).measurable.comp
                (measurable_snd.comp measurable_snd))))))
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun j ↦
          ((PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ)
            (Fin.natAdd d₀ j)).measurable.comp
            (measurable_snd.comp measurable_snd))))
  rw [← hTarget, ← hprod_ν, ← hν_eq]
  change (mvSimpleAltLaw dX dY (d₀ + k) ρ).map splitObs = _
  rw [mvSimpleAltLaw_eq,
    Measure.map_map h1_m (equivMVObs dX dY (d₀ + k)).continuous.measurable,
    Measure.map_map ((equivMVObs dX dY d₀).continuous.measurable.prodMap measurable_id)
      (hfst_m.prodMk hsnd_m),
    Measure.map_map
      (((equivMVObs dX dY d₀).continuous.measurable.prodMap measurable_id).comp
        (hfst_m.prodMk hsnd_m))
      hreidx_m]
  congr 1; funext x
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
    (apply WithLp.ofLp_injective; ext;
      simp [splitObs, reidx, f_idx, equivMVObs_apply, EuclideanSpace.sumEquivProd])

private noncomputable def zBasisProdCLE {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) :
    (MVObs dX dY d × H_Z) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) where
  toFun qr :=
    (qr.1.1, qr.1.2.1,
      basisHeadIncl e d qr.1.2.2 + basisTailShiftIncl e d (qr.2 + M_d qr.1.2.2))
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, map_add, map_smul, smul_add, RingHom.id_apply]
  invFun p :=
    ((p.1, p.2.1, basisHeadProj e d p.2.2),
      basisTailShiftProj e d p.2.2 - M_d (basisHeadProj e d p.2.2))
  left_inv := fun ⟨⟨x, y, u⟩, r⟩ ↦ by
    have h1 : basisHeadProj e d (basisHeadIncl e d u) = u :=
      DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl e d) u
    have h2 : basisHeadProj e d (basisTailShiftIncl e d (r + M_d u)) = 0 :=
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl e d) (r + M_d u)
    have h3 : basisTailShiftProj e d (basisHeadIncl e d u) = 0 :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisHeadIncl e d) u
    have h4 : basisTailShiftProj e d (basisTailShiftIncl e d (r + M_d u)) = r + M_d u :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl e d) (r + M_d u)
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
    · dsimp only
      rw [map_add, h1, h2, add_zero]
    · dsimp only
      rw [map_add (basisTailShiftProj e d), h3, h4, zero_add,
        map_add (basisHeadProj e d), h1, h2, add_zero, add_sub_cancel_right]
  right_inv := fun ⟨x, y, z⟩ ↦ by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [sub_add_cancel]
    exact basisHeadIncl_add_basisTailShiftIncl_eq e d z
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def zBasisCutoffCLE {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) :
    WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (MVJointIdx dX dY d)) H_Z).trans
    ((equivMVObs dX dY d).prodCongr (ContinuousLinearEquiv.refl ℝ H_Z))).trans
    ((zBasisProdCLE e dX dY d M_d).trans
      (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z))

private noncomputable def zBasisLiftEquiv {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z) :
    (EuclideanSpace ℝ (Fin d) × H_Z) ≃ᵐ H_Z where
  toFun ur := basisHeadIncl e d ur.1 + basisTailShiftIncl e d (ur.2 + M_d ur.1 + c₀)
  invFun z := (basisHeadProj e d z, basisTailShiftProj e d z - M_d (basisHeadProj e d z) - c₀)
  left_inv := fun ⟨u, r⟩ ↦ by
    have h1 : basisHeadProj e d (basisHeadIncl e d u) = u :=
      DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl e d) u
    have h2 : basisHeadProj e d (basisTailShiftIncl e d (r + M_d u + c₀)) = 0 :=
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl e d) (r + M_d u + c₀)
    have h3 : basisTailShiftProj e d (basisHeadIncl e d u) = 0 :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisHeadIncl e d) u
    have h4 : basisTailShiftProj e d (basisTailShiftIncl e d (r + M_d u + c₀)) = r + M_d u + c₀ :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl e d) (r + M_d u + c₀)
    refine Prod.ext ?_ ?_
    · dsimp only; rw [map_add, h1, h2, add_zero]
    · dsimp only
      rw [map_add (basisTailShiftProj e d), h3, h4, zero_add,
        map_add (basisHeadProj e d), h1, h2, add_zero]
      abel
  right_inv z := by
    dsimp only
    have hsub : basisTailShiftProj e d z - M_d (basisHeadProj e d z) - c₀ +
        M_d (basisHeadProj e d z) + c₀ = basisTailShiftProj e d z := by abel
    rw [hsub, basisHeadIncl_add_basisTailShiftIncl_eq]
  measurable_toFun :=
    ((basisHeadIncl e d).continuous.measurable.comp measurable_fst).add
      ((basisTailShiftIncl e d).continuous.measurable.comp
        ((measurable_snd.add (M_d.continuous.measurable.comp measurable_fst)).add
          measurable_const))
  measurable_invFun :=
    (basisHeadProj e d).continuous.measurable.prodMk
      (((basisTailShiftProj e d).continuous.measurable.sub
        (M_d.continuous.measurable.comp (basisHeadProj e d).continuous.measurable)).sub
        measurable_const)

private noncomputable def zBasisLiftMap {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z)
    (qr : MVObs dX dY d × H_Z) :
    EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z :=
  (qr.1.1, qr.1.2.1, zBasisLiftEquiv e d M_d c₀ (qr.1.2.2, qr.2))

private theorem measurable_zBasisLiftMap {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z) :
    Measurable (zBasisLiftMap e dX dY d M_d c₀) :=
  (measurable_fst.comp measurable_fst).prodMk
    (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
      ((zBasisLiftEquiv e d M_d c₀).measurable.comp
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))

private theorem isCondIndepLaw_zBasisLiftMap {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z)
    (ν_res : Measure H_Z) [IsProbabilityMeasure ν_res]
    (P_d : Measure (MVObs dX dY d)) [IsProbabilityMeasure P_d]
    (hci_d : IsCondIndepLaw P_d) :
    IsCondIndepLaw ((P_d.prod ν_res).map (zBasisLiftMap e dX dY d M_d c₀)) := by
  have h1 := condIndepRV_prod_aux_cond hci_d ν_res
  let reord : (MVObs dX dY d × H_Z) ≃ᵐ
      (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) ×
        (EuclideanSpace ℝ (Fin d) × H_Z)) :=
    { toFun := fun w ↦ (w.1.1, w.1.2.1, (w.1.2.2, w.2))
      invFun := fun p ↦ ((p.1, p.2.1, p.2.2.1), p.2.2.2)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun :=
        (measurable_fst.comp measurable_fst).prodMk
          (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
      measurable_invFun :=
        (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)) }
  have : IsProbabilityMeasure ((P_d.prod ν_res).map reord) :=
    (Measure.isProbabilityMeasure_map_iff reord.measurable.aemeasurable).2 inferInstance
  have hci_reord : IsCondIndepLaw ((P_d.prod ν_res).map reord) :=
    (isCondIndepLaw_map_iff (measurable_fst.comp measurable_fst)
      ((measurable_fst.comp measurable_snd).comp measurable_fst)
      (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)).2 h1
  have htri := isCondIndepLaw_map_triangular hci_reord
    (φX := fun q ↦ q.1) (φY := fun q ↦ q.1) measurable_fst measurable_fst
    (zBasisLiftEquiv e d M_d c₀)
  have htri_m : Measurable (fun p :
      EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × (EuclideanSpace ℝ (Fin d) × H_Z) ↦
      ((p.1, p.2.2).1, (p.2.1, p.2.2).1, zBasisLiftEquiv e d M_d c₀ p.2.2)) :=
    measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((zBasisLiftEquiv e d M_d c₀).measurable.comp (measurable_snd.comp measurable_snd)))
  rw [Measure.map_map htri_m reord.measurable] at htri
  exact htri

private theorem zBasisLiftMap_mem_nonsingular {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z)
    (ν_res : Measure H_Z) [IsGaussian ν_res]
    (hker_ν : LinearMap.ker (covOp ν_res (id : H_Z → H_Z)).toLinearMap = ⊥)
    {P_d : Measure (MVObs dX dY d)}
    (hPd_ns : P_d ∈ mvNonsingularGaussianClass dX dY d) :
    ((P_d.prod ν_res).map (zBasisLiftMap e dX dY d M_d c₀)) ∈
      hilbertNonsingularGaussianClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z := by
  have hPd_ns_hilb : P_d ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) := by
    rw [hilbertNonsingularGaussianClass_euclidean_eq]; exact hPd_ns
  have : IsGaussian (P_d.map packJointHilbert) := hPd_ns_hilb.1
  have : IsProbabilityMeasure P_d :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hPd_ns_hilb
  let liftMap := zBasisLiftMap e dX dY d M_d c₀
  have hlift_m := measurable_zBasisLiftMap e dX dY d M_d c₀
  let P_lift := (P_d.prod ν_res).map liftMap
  let T_cle := zBasisCutoffCLE e dX dY d M_d
  let b_lift : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
      WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) :=
    packJointHilbert (0, 0, basisTailShiftIncl e d c₀)
  let eFlat : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
      WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d))) ≃L[ℝ]
      EuclideanSpace ℝ (MVJointIdx dX dY d) :=
    (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY))
      (EuclideanSpace ℝ (Fin d))).symm.trans (equivMVObs dX dY d).symm
  have hPd_flat := isGaussian_and_ker_covOp_comp (P := P_d) measurable_packJointHilbert
    hPd_ns_hilb.2 eFlat.toContinuousLinearMap (ker_adjoint_cle_eq_bot eFlat)
  have hPd_flat_eq : (fun q ↦ eFlat.toContinuousLinearMap (packJointHilbert q)) =
      (equivMVObs dX dY d).symm := by
    ext q; dsimp [eFlat]; rw [← jointHilbertCLE_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hPd_flat_eq] at hPd_flat
  have : IsGaussian (P_d.map (equivMVObs dX dY d).symm) := hPd_flat.1
  have : IsGaussian (ν_res.map (id : H_Z → H_Z)) := by rw [Measure.map_id]; infer_instance
  have hW_G_ker := isGaussian_and_ker_covOp_prod_inl_add_inr P_d ν_res
    (equivMVObs dX dY d).symm.continuous.measurable measurable_id hPd_flat.2 hker_ν
  let W_pair : MVObs dX dY d × H_Z →
      WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z) :=
    fun qr ↦ inlL2 ((equivMVObs dX dY d).symm qr.1) + inrL2 ((id : H_Z → H_Z) qr.2)
  have hW_m : Measurable W_pair :=
    (inlL2.continuous.measurable.comp
      ((equivMVObs dX dY d).symm.continuous.measurable.comp measurable_fst)).add
      (inrL2.continuous.measurable.comp measurable_snd)
  have : IsGaussian ((P_d.prod ν_res).map W_pair) := hW_G_ker.1
  have haff := isGaussian_and_ker_covOp_affine (P := P_d.prod ν_res) hW_m hW_G_ker.2
    T_cle.toContinuousLinearMap b_lift (ker_adjoint_cle_eq_bot T_cle)
  have hpack_lift : (packJointHilbert ∘ liftMap) =
      fun qr ↦ T_cle.toContinuousLinearMap (W_pair qr) + b_lift := by
    ext ⟨⟨x, y, u⟩, r⟩
    change packJointHilbert (liftMap ((x, y, u), r)) = _
    have hw_prod : (WithLp.prodContinuousLinearEquiv 2 ℝ _ H_Z) (W_pair ((x, y, u), r)) =
        ((equivMVObs dX dY d).symm (x, y, u), r) := by
      ext1 <;> simp [W_pair, inlL2, inrL2]
    dsimp only [T_cle, zBasisCutoffCLE, b_lift, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply]
    rw [hw_prod]
    dsimp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    rw [(equivMVObs dX dY d).apply_symm_apply]
    rw [← jointHilbertCLE_apply (0, 0, basisTailShiftIncl e d c₀), ← map_add]
    rw [← jointHilbertCLE_apply]
    congr 1
    refine Prod.ext (by simp [liftMap, zBasisLiftMap, zBasisProdCLE])
      (Prod.ext (by simp [liftMap, zBasisLiftMap, zBasisProdCLE]) ?_)
    change basisHeadIncl e d u + basisTailShiftIncl e d (r + M_d u + c₀) =
      (basisHeadIncl e d u + basisTailShiftIncl e d (r + M_d u)) + basisTailShiftIncl e d c₀
    simp only [map_add, add_assoc]
  have hmap_Plift : P_lift.map packJointHilbert =
      (P_d.prod ν_res).map (fun qr ↦ T_cle.toContinuousLinearMap (W_pair qr) + b_lift) := by
    dsimp only [P_lift]
    rw [Measure.map_map measurable_packJointHilbert hlift_m, hpack_lift]
  have hGPlift : IsGaussian (P_lift.map packJointHilbert) := by rw [hmap_Plift]; exact haff.1
  have : IsGaussian (P_lift.map packJointHilbert) := hGPlift
  refine ⟨hGPlift, ?_⟩
  have hlp_l : MemLp (packJointHilbert : _ → _) 2 P_lift :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hW_lp : MemLp W_pair 2 (P_d.prod ν_res) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW_m.aemeasurable).1 IsGaussian.memLp_two_id
  have hlp_r : MemLp (fun qr ↦ T_cle.toContinuousLinearMap (W_pair qr) + b_lift) 2
      (P_d.prod ν_res) :=
    (T_cle.toContinuousLinearMap.comp_memLp' hW_lp).add (memLp_const b_lift)
  rw [covOp_eq_centeredCovarianceOperator hlp_l, hmap_Plift,
    ← covOp_eq_centeredCovarianceOperator hlp_r]
  exact haff.2

private theorem zBasisLiftMap_exists_reg {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z)
    (ν_res : Measure H_Z) [IsGaussian ν_res]
    (hker_ν : LinearMap.ker (covOp ν_res (id : H_Z → H_Z)).toLinearMap = ⊥)
    {P_d : Measure (MVObs dX dY d)}
    (hPd_ns : P_d ∈ mvNonsingularGaussianClass dX dY d) :
    let P_lift := (P_d.prod ν_res).map (zBasisLiftMap e dX dY d M_d c₀)
    ∃ (BX : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dX))
        (BY : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dY)),
      BX ∘L covOp P_lift (fun p ↦ p.2.2) =
        crossCovOp P_lift (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      BY ∘L covOp P_lift (fun p ↦ p.2.2) =
        crossCovOp P_lift (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  intro P_lift
  have hPd_ns_hilb : P_d ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) := by
    rw [hilbertNonsingularGaussianClass_euclidean_eq]; exact hPd_ns
  have : IsGaussian (P_d.map packJointHilbert) := hPd_ns_hilb.1
  have : IsProbabilityMeasure P_d :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hPd_ns_hilb
  let liftMap := zBasisLiftMap e dX dY d M_d c₀
  have hlift_m := measurable_zBasisLiftMap e dX dY d M_d c₀
  have : IsProbabilityMeasure P_lift :=
    (Measure.isProbabilityMeasure_map_iff hlift_m.aemeasurable).2 inferInstance
  have hPlift_ns := zBasisLiftMap_mem_nonsingular e dX dY d M_d c₀ ν_res hker_ν hPd_ns
  have : IsGaussian (P_lift.map packJointHilbert) := hPlift_ns.1
  have hZ_d_G_ker :
      LinearMap.ker (covOp P_d (fun q : MVObs dX dY d ↦ q.2.2)).toLinearMap = ⊥ := by
    let πZd : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) ∘L
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
          (WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d)))
    have h1 := isGaussian_and_ker_covOp_comp (P := P_d) measurable_packJointHilbert hPd_ns_hilb.2
      πZd (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
        apply ContinuousLinearMap.ext; intro u; dsimp [πZd]
        rw [ContinuousLinearMap.adjoint_comp, adjoint_sndL2, adjoint_sndL2]
        simp [inrL2]))
    have hfn : (fun q : MVObs dX dY d ↦ πZd (packJointHilbert q)) = fun q ↦ q.2.2 := by
      funext q; simp [πZd, packJointHilbert, inlL2, inrL2]
    rw [hfn] at h1; exact h1.2
  let eCov : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofInjectiveEndo (covOp P_d (fun q : MVObs dX dY d ↦ q.2.2)).toLinearMap
        (LinearMap.ker_eq_bot.1 hZ_d_G_ker))
  let BX_d : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dX) :=
    crossCovOp P_d (fun q : MVObs dX dY d ↦ q.1) (fun q ↦ q.2.2) ∘L
      (eCov.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let BY_d : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dY) :=
    crossCovOp P_d (fun q : MVObs dX dY d ↦ q.2.1) (fun q ↦ q.2.2) ∘L
      (eCov.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hBXd : BX_d ∘L covOp P_d (fun q : MVObs dX dY d ↦ q.2.2) =
      crossCovOp P_d (fun q : MVObs dX dY d ↦ q.1) (fun q ↦ q.2.2) := by
    apply ContinuousLinearMap.ext; intro u
    exact congrArg (crossCovOp P_d (fun q : MVObs dX dY d ↦ q.1) (fun q ↦ q.2.2))
      (eCov.symm_apply_apply u)
  have hBYd : BY_d ∘L covOp P_d (fun q : MVObs dX dY d ↦ q.2.2) =
      crossCovOp P_d (fun q : MVObs dX dY d ↦ q.2.1) (fun q ↦ q.2.2) := by
    apply ContinuousLinearMap.ext; intro u
    exact congrArg (crossCovOp P_d (fun q : MVObs dX dY d ↦ q.2.1) (fun q ↦ q.2.2))
      (eCov.symm_apply_apply u)
  let μ := P_d.prod ν_res
  let L_Z : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z :=
    basisHeadIncl e d + basisTailShiftIncl e d ∘L M_d
  have hJ_Plift : MemLp (packJointHilbert : _ → _) 2 P_lift :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ p.1)
      2 P_lift := memLp_fst_of_pack hJ_Plift
  have hY_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ p.2.1)
      2 P_lift := memLp_snd_fst_of_pack hJ_Plift
  have hZ_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ p.2.2)
      2 P_lift := memLp_snd_snd_of_pack hJ_Plift
  have hhead_cov : basisHeadProj e d ∘L covOp P_lift (fun p ↦ p.2.2) =
      crossCovOp P_lift (fun p ↦ basisHeadProj e d p.2.2) (fun p ↦ p.2.2) := by
    have h := crossCovOp_affine hZ_lp hZ_lp (basisHeadProj e d)
      (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at h
    exact h.symm
  have hhead_lift : (fun qr : MVObs dX dY d × H_Z ↦ basisHeadProj e d (liftMap qr).2.2) =
      fun qr ↦ qr.1.2.2 := by
    funext ⟨⟨x, y, u⟩, r⟩
    have h1 : basisHeadProj e d (basisHeadIncl e d u) = u :=
      DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl e d) u
    have h2 : basisHeadProj e d (basisTailShiftIncl e d (r + M_d u + c₀)) = 0 :=
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl e d) (r + M_d u + c₀)
    change basisHeadProj e d (basisHeadIncl e d u + basisTailShiftIncl e d (r + M_d u + c₀)) = u
    rw [map_add, h1, h2, add_zero]
  have hZ_decomp : (fun qr : MVObs dX dY d × H_Z ↦ (liftMap qr).2.2) =
      fun qr ↦ (L_Z qr.1.2.2 + basisTailShiftIncl e d c₀) + basisTailShiftIncl e d qr.2 := by
    funext ⟨⟨x, y, u⟩, r⟩
    dsimp [liftMap, zBasisLiftMap, zBasisLiftEquiv, L_Z]
    simp only [map_add, add_apply, ContinuousLinearMap.comp_apply]
    abel
  have hJ_Pd : MemLp (packJointHilbert : MVObs dX dY d → _) 2 P_d :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hqX_lp : MemLp (fun q : MVObs dX dY d ↦ q.1) 2 P_d := memLp_fst_of_pack hJ_Pd
  have hqY_lp : MemLp (fun q : MVObs dX dY d ↦ q.2.1) 2 P_d := memLp_snd_fst_of_pack hJ_Pd
  have hqZ_lp : MemLp (fun q : MVObs dX dY d ↦ q.2.2) 2 P_d := memLp_snd_snd_of_pack hJ_Pd
  have hfst_map : μ.map Prod.fst = P_d := by
    change (P_d.prod ν_res).map Prod.fst = P_d
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_map : μ.map Prod.snd = ν_res := by
    change (P_d.prod ν_res).map Prod.snd = ν_res
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hr_lp : MemLp (Prod.snd : MVObs dX dY d × H_Z → H_Z) 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [hsnd_map]; exact IsGaussian.memLp_two_id)
  have hsplit_cc : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
      {U : MVObs dX dY d → F} (hU_m : Measurable U) (hU_lp : MemLp U 2 P_d)
      [IsGaussian (P_d.map U)],
      crossCovOp μ (fun qr ↦ U qr.1) (fun qr ↦ (liftMap qr).2.2) =
        crossCovOp P_d U (fun q ↦ q.2.2) ∘L adjoint L_Z := by
    intro F _ _ _ _ _ _ U hU_m hU_lp _
    have hU_μ : MemLp (fun qr : MVObs dX dY d × H_Z ↦ U qr.1) 2 μ :=
      (memLp_map_measure_iff aestronglyMeasurable_id (hU_m.comp measurable_fst).aemeasurable).1
        (by
          rw [← Measure.map_map hU_m measurable_fst, hfst_map]
          exact IsGaussian.memLp_two_id)
    have hqZ_μ : MemLp (fun qr : MVObs dX dY d × H_Z ↦ qr.1.2.2) 2 μ :=
      (memLp_map_measure_iff measurable_proj3.aestronglyMeasurable measurable_fst.aemeasurable).1
        (by rw [hfst_map]; exact hqZ_lp)
    have hZ1_μ : MemLp (fun qr : MVObs dX dY d × H_Z ↦
        L_Z qr.1.2.2 + basisTailShiftIncl e d c₀) 2 μ :=
      (memLp_comp_clm L_Z hqZ_μ).add (memLp_const _)
    have hZ2_μ : MemLp (fun qr : MVObs dX dY d × H_Z ↦ basisTailShiftIncl e d qr.2) 2 μ :=
      memLp_comp_clm (basisTailShiftIncl e d) hr_lp
    have : IsGaussian (ν_res.map (id : H_Z → H_Z)) := by rw [Measure.map_id]; infer_instance
    have hcc_Ur0 : crossCovOp μ (fun qr ↦ U qr.1) Prod.snd = 0 :=
      crossCovOp_prod_comp_fst_snd_eq_zero P_d ν_res hU_m measurable_id
    have hcc_Z2 : crossCovOp μ (fun qr ↦ U qr.1) (fun qr ↦ basisTailShiftIncl e d qr.2) = 0 := by
      have h := crossCovOp_affine hU_μ hr_lp (ContinuousLinearMap.id ℝ F)
        (basisTailShiftIncl e d) 0 0
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
      rw [h, hcc_Ur0, ContinuousLinearMap.zero_comp]
    have hsum_cc : crossCovOp μ (fun qr ↦ U qr.1)
        (fun qr ↦ (L_Z qr.1.2.2 + basisTailShiftIncl e d c₀) + basisTailShiftIncl e d qr.2) =
        crossCovOp μ (fun qr ↦ U qr.1)
          (fun qr ↦ L_Z qr.1.2.2 + basisTailShiftIncl e d c₀) := by
      rw [crossCovOp_add_right hU_μ hZ1_μ hZ2_μ, hcc_Z2, add_zero]
    rw [hZ_decomp, hsum_cc]
    have haff1 := crossCovOp_affine hU_μ hqZ_μ (ContinuousLinearMap.id ℝ F) L_Z 0
      (basisTailShiftIncl e d c₀)
    simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at haff1
    rw [haff1]
    congr 1
    have hpull := crossCovOp_map_eq (μ := μ) measurable_fst hU_m measurable_proj3
      (by rw [hfst_map]; exact hU_lp) (by rw [hfst_map]; exact hqZ_lp)
    rw [hfst_map] at hpull
    exact hpull.symm
  have : IsGaussian (P_d.map fun q ↦ q.2.2) := by
    have heq : (fun q : MVObs dX dY d ↦ q.2.2) =
        fun q ↦ (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) ∘L
          WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
            (WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d))))
          (packJointHilbert q) := by
      funext q; simp [packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert _
  have : IsGaussian (P_d.map fun q ↦ q.1) := by
    have heq : (fun q : MVObs dX dY d ↦ q.1) =
        fun q ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin dX))
          (WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d)))
          (packJointHilbert q) := by
      funext q; simp [packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert _
  have : IsGaussian (P_d.map fun q ↦ q.2.1) := by
    have heq : (fun q : MVObs dX dY d ↦ q.2.1) =
        fun q ↦ (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) ∘L
          WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
            (WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin d))))
          (packJointHilbert q) := by
      funext q; simp [packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert _
  have hhead_m : Measurable
      (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
        basisHeadProj e d p.2.2) :=
    (basisHeadProj e d).continuous.measurable.comp measurable_proj3
  have hpY_m : Measurable
      (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hqY_m : Measurable (fun q : MVObs dX dY d ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  refine ⟨BX_d ∘L basisHeadProj e d, BY_d ∘L basisHeadProj e d, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, hhead_cov]
    dsimp only [P_lift]
    rw [crossCovOp_map_eq hlift_m hhead_m measurable_proj3
        (memLp_comp_clm (basisHeadProj e d) hZ_lp) hZ_lp,
      hhead_lift, crossCovOp_map_eq hlift_m measurable_fst measurable_proj3 hX_lp hZ_lp]
    exact (congrArg (BX_d ∘L ·) (hsplit_cc measurable_proj3 hqZ_lp)).trans
      ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (· ∘L adjoint L_Z) hBXd).trans (hsplit_cc measurable_fst hqX_lp).symm))
  · rw [ContinuousLinearMap.comp_assoc, hhead_cov]
    dsimp only [P_lift]
    rw [crossCovOp_map_eq hlift_m hhead_m measurable_proj3
        (memLp_comp_clm (basisHeadProj e d) hZ_lp) hZ_lp,
      hhead_lift, crossCovOp_map_eq hlift_m hpY_m measurable_proj3 hY_lp hZ_lp]
    exact (congrArg (BY_d ∘L ·) (hsplit_cc measurable_proj3 hqZ_lp)).trans
      ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (· ∘L adjoint L_Z) hBYd).trans (hsplit_cc hqY_m hqY_lp).symm))

private theorem zBasisLiftMap_tail_condIndep {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    (M_d : EuclideanSpace ℝ (Fin d) →L[ℝ] H_Z) (c₀ : H_Z)
    (ν_res : Measure H_Z) [IsProbabilityMeasure ν_res]
    (P_d : Measure (MVObs dX dY d)) [IsProbabilityMeasure P_d] :
    let P_lift := (P_d.prod ν_res).map (zBasisLiftMap e dX dY d M_d c₀)
    CondIndepRV P_lift (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
      (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ) := by
  intro P_lift
  let liftMap := zBasisLiftMap e dX dY d M_d c₀
  have hlift_m := measurable_zBasisLiftMap e dX dY d M_d c₀
  have : IsProbabilityMeasure P_lift :=
    (Measure.isProbabilityMeasure_map_iff hlift_m.aemeasurable).2 inferInstance
  have hbase := condIndepRV_fst_snd_given_fst P_d ν_res
    (U := fun q : MVObs dX dY d ↦ (q.1, q.2.1))
    (V := fun q : MVObs dX dY d ↦ q.2.2)
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    measurable_proj3
  have hcomp := condIndepRV_prod_self_comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_fst)
    measurable_snd
    (measurable_proj3.comp measurable_fst)
    hbase
    (φX := fun a ↦ a.1)
    (φY := fun b : H_Z × EuclideanSpace ℝ (Fin d) ↦
      fun k : ℕ ↦ ⟪b.1 + M_d b.2 + c₀, e k⟫_ℝ)
    measurable_fst
    (Measurable.of_eval fun k ↦ by fun_prop)
    ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv)
  have hpull_iff :
      CondIndepRV P_lift (fun p ↦ (p.1, p.2.1))
        (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
        (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ) ↔
      CondIndepRV (P_d.prod ν_res)
        (fun qr ↦ ((liftMap qr).1, (liftMap qr).2.1))
        (fun qr (k : ℕ) ↦ ⟪(liftMap qr).2.2, e (d + k)⟫_ℝ)
        (fun qr (i : Fin d) ↦ ⟪(liftMap qr).2.2, e i⟫_ℝ) := by
    let m1 : Measurable (fun p :
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    let m2 : Measurable (fun p :
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
        fun k : ℕ ↦ ⟪p.2.2, e (d + k)⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        measurable_proj3
    let m3 : Measurable (fun p :
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
        fun i : Fin d ↦ ⟪p.2.2, e i⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        measurable_proj3
    rw [← isCondIndepLaw_map_iff (P := P_lift) m1 m2 m3]
    dsimp only [P_lift]
    rw [Measure.map_map (m1.prodMk (m2.prodMk m3)) hlift_m]
    exact isCondIndepLaw_map_iff
      (X := fun qr ↦ ((liftMap qr).1, (liftMap qr).2.1))
      (Y := fun qr (k : ℕ) ↦ ⟪(liftMap qr).2.2, e (d + k)⟫_ℝ)
      (Z := fun qr (i : Fin d) ↦ ⟪(liftMap qr).2.2, e i⟫_ℝ)
      (m1.comp hlift_m) (m2.comp hlift_m) (m3.comp hlift_m)
  rw [hpull_iff]
  have htail_eq : (fun qr : MVObs dX dY d × H_Z ↦ fun k : ℕ ↦ ⟪(liftMap qr).2.2, e (d + k)⟫_ℝ) =
      fun qr (k : ℕ) ↦ ⟪qr.2 + M_d qr.1.2.2 + c₀, e k⟫_ℝ := by
    funext ⟨⟨x, y, u⟩, r⟩ k
    change ⟪basisHeadIncl e d u + basisTailShiftIncl e d (r + M_d u + c₀), e (d + k)⟫_ℝ = _
    rw [← inner_basisTailShiftProj e d, map_add]
    have h3 : basisTailShiftProj e d (basisHeadIncl e d u) = 0 :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisHeadIncl e d) u
    have h4 : basisTailShiftProj e d (basisTailShiftIncl e d (r + M_d u + c₀)) =
        r + M_d u + c₀ :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl e d) (r + M_d u + c₀)
    rw [h3, h4, zero_add]
  have hhead_eq : (fun qr : MVObs dX dY d × H_Z ↦ fun i : Fin d ↦ ⟪(liftMap qr).2.2, e i⟫_ℝ) =
      fun qr ↦ (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv qr.1.2.2 := by
    funext ⟨⟨x, y, u⟩, r⟩ i
    rw [← basisHeadProj_apply_ofLp e d (liftMap ((x, y, u), r)).2.2 i]
    change (basisHeadProj e d
      (basisHeadIncl e d u + basisTailShiftIncl e d (r + M_d u + c₀))).ofLp i = _
    rw [map_add]
    have h1 : basisHeadProj e d (basisHeadIncl e d u) = u :=
      DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl e d) u
    have h2 : basisHeadProj e d (basisTailShiftIncl e d (r + M_d u + c₀)) = 0 :=
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl e d) (r + M_d u + c₀)
    rw [h1, h2, add_zero]
    rfl
  rw [htail_eq, hhead_eq]
  exact hcomp

/-- Single-cutoff $Z$-head/tail projection-and-lifting lemma: at any cutoff $d$ where
$(X, Y) \perp\!\!\!\perp_{Q_0} Z_{\ge d} \mid Z_{< d}$, projecting $Z \mapsto Z_{< d} \in
\mathbb{R}^d$ yields a finite-dimensional non-singular Gaussian alternative $Q_d$, and lifting via
an independent Gaussian tail residual $\nu_{\mathrm{res}}$ maps $Q_d$ back to $Q_0$ and maps every
$P_d \in \mathcal{P}_0^{Q_d}$ into $\mathcal{P}_0^{Q_0}$ with bounded $Z$-regression operators and
cutoff-$d$ conditional independence. -/
theorem exists_zBasis_cutoff_lift {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (dX dY d : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)}
    (hQ₀ : Q₀ ∈ altClass
      (hilbertNonsingularGaussianClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z))
    (hCI_d : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
      (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ)) :
    let projZ : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z → MVObs dX dY d :=
      fun p ↦ (p.1, p.2.1, basisHeadProj e d p.2.2)
    let Q_d : Measure (MVObs dX dY d) := Q₀.map projZ
    ∃ (ν_res : Measure H_Z)
      (liftMap : MVObs dX dY d × H_Z →
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z),
      IsProbabilityMeasure ν_res ∧
      Measurable liftMap ∧
      Q_d ∈ altClass (mvNonsingularGaussianClass dX dY d) ∧
      (Q_d.prod ν_res).map liftMap = Q₀ ∧
      ∀ P_d ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY d) Q_d,
        let P_lift := (P_d.prod ν_res).map liftMap
        P_lift ∈ marginalMatchedNullClass
          (hilbertNonsingularGaussianClass
            (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z) Q₀ ∧
        (∃ (BX : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dX))
            (BY : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dY)),
          BX ∘L covOp P_lift (fun p ↦ p.2.2) =
            crossCovOp P_lift (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
          BY ∘L covOp P_lift (fun p ↦ p.2.2) =
            crossCovOp P_lift (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ∧
        CondIndepRV P_lift (fun p ↦ (p.1, p.2.1))
          (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
          (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ) := by
  intro projZ Q_d
  rcases mem_altClass.1 hQ₀ with ⟨hQ₀_ns, hQ₀_not_ci⟩
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_ns.1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  let Z_head : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ basisHeadProj e d p.2.2
  let Z_tail : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) → H_Z :=
    fun p ↦ basisTailShiftProj e d p.2.2
  have hZh_m : Measurable Z_head :=
    (basisHeadProj e d).continuous.measurable.comp (measurable_snd.comp measurable_snd)
  have hZt_m : Measurable Z_tail :=
    (basisTailShiftProj e d).continuous.measurable.comp (measurable_snd.comp measurable_snd)
  let π_Z : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
      WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) →L[ℝ] H_Z :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dY)) H_Z ∘L
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
        (WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z))
  have hπ_Z_adj : π_Z ∘L adjoint π_Z = ContinuousLinearMap.id ℝ H_Z := by
    ext z
    dsimp only [π_Z]
    rw [ContinuousLinearMap.adjoint_comp, adjoint_sndL2, adjoint_sndL2]
    simp [inrL2]
  have hZ_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) measurable_packJointHilbert hQ₀_ns.2
    π_Z (ker_adjoint_eq_bot_of_comp_adjoint_eq_id hπ_Z_adj)
  have hZ_fun : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
      π_Z (packJointHilbert p)) = fun p ↦ p.2.2 := by
    ext p; simp [π_Z, packJointHilbert, inlL2, inrL2]
  rw [hZ_fun] at hZ_G_ker
  have : IsGaussian (Q₀.map fun p ↦ p.2.2) := hZ_G_ker.1
  have hZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
      p.2.2) := measurable_snd.comp measurable_snd
  let hsplit_cle : H_Z ≃L[ℝ] WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)) :=
    (basisSplitCLE e d).trans
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) H_Z).trans
        ((ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin d)) H_Z).trans
          (WithLp.prodContinuousLinearEquiv 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))).symm))
  have hsplit_eq : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
      (inlL2 (Z_tail p) + inrL2 (Z_head p) : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) =
      fun p ↦ hsplit_cle.toContinuousLinearMap p.2.2 := by
    ext p
    apply (WithLp.equiv 2 _).injective; ext1 <;>
      simp [hsplit_cle, Z_tail, Z_head, inlL2, inrL2]
  have hsplit_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hZ_m hZ_G_ker.2
    hsplit_cle.toContinuousLinearMap (ker_adjoint_cle_eq_bot hsplit_cle)
  have hGZ_split : IsGaussian (Q₀.map fun p ↦
      (inlL2 (Z_tail p) + inrL2 (Z_head p) : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) := by
    rw [hsplit_eq]; exact hsplit_G_ker.1
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (Z_tail p) + inrL2 (Z_head p) : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) :=
    hGZ_split
  have hZh_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hZ_m hZ_G_ker.2 (basisHeadProj e d)
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_basisHeadProj]; exact basisHeadProj_comp_basisHeadIncl e d))
  obtain ⟨M_d, hMd, _, _⟩ := prop7_gaussian_condDistrib_finDim_general Q₀ hZt_m hZh_m hZh_G_ker.2
  let R_d : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) → H_Z :=
    fun p ↦ Z_tail p - Q₀[Z_tail] - M_d (Z_head p - Q₀[Z_head])
  have hRd_m : Measurable R_d :=
    (hZt_m.sub measurable_const).sub (M_d.continuous.measurable.comp (hZh_m.sub measurable_const))
  let c₀ : H_Z := Q₀[Z_tail] - M_d Q₀[Z_head]
  let T_cle := zBasisCutoffCLE e dX dY d M_d
  let b_lift : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
      WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) :=
    packJointHilbert (0, 0, basisTailShiftIncl e d c₀)
  have hT_symm_pack : ∀ p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z,
      T_cle.symm (packJointHilbert p - b_lift) =
        inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) := fun p ↦ by
    have h2 : basisHeadProj e d (basisTailShiftIncl e d c₀) = 0 :=
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl e d) c₀
    have h4 : basisTailShiftProj e d (basisTailShiftIncl e d c₀) = c₀ :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl e d) c₀
    have hsub_pack : packJointHilbert p - b_lift =
        jointHilbertCLE _ _ _ (p.1, p.2.1, p.2.2 - basisTailShiftIncl e d c₀) := by
      dsimp only [b_lift]
      rw [← jointHilbertCLE_apply, ← jointHilbertCLE_apply, ← map_sub]
      rcases p with ⟨_, _, _⟩; congr 1; ext <;> simp
    rw [hsub_pack]
    dsimp only [T_cle, zBasisCutoffCLE, ContinuousLinearEquiv.symm_trans_apply]
    rw [(jointHilbertCLE _ _ _).symm_apply_apply]
    have hprod_inv : (zBasisProdCLE e dX dY d M_d).symm
        (p.1, p.2.1, p.2.2 - basisTailShiftIncl e d c₀) = (projZ p, R_d p) := by
      change ((p.1, p.2.1, basisHeadProj e d (p.2.2 - basisTailShiftIncl e d c₀)),
        basisTailShiftProj e d (p.2.2 - basisTailShiftIncl e d c₀) -
          M_d (basisHeadProj e d (p.2.2 - basisTailShiftIncl e d c₀))) = (projZ p, R_d p)
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
      · dsimp only [projZ]; rw [map_sub, h2, sub_zero]
      · rw [map_sub (basisTailShiftProj e d), h4, map_sub (basisHeadProj e d), h2, sub_zero]
        dsimp only [R_d, Z_tail, Z_head, c₀]; rw [map_sub]; abel
    rw [hprod_inv]
    apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2]
  have hpair_G_ker : IsGaussian (Q₀.map fun p ↦
        (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) :
          WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z))) ∧
      LinearMap.ker (covOp Q₀ (fun p ↦
        (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) :
          WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z)))).toLinearMap = ⊥ := by
    have hfn : (fun p ↦ (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) :
        WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z))) =
        fun p ↦ T_cle.symm.toContinuousLinearMap (packJointHilbert p) + (-T_cle.symm b_lift) := by
      ext p; rw [← hT_symm_pack p, map_sub, sub_eq_add_neg]; rfl
    rw [hfn]
    exact isGaussian_and_ker_covOp_affine measurable_packJointHilbert hQ₀_ns.2
      T_cle.symm.toContinuousLinearMap (-T_cle.symm b_lift) (ker_adjoint_cle_eq_bot T_cle.symm)
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) :
        WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z))) := hpair_G_ker.1
  have hproj_m : Measurable projZ :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hZh_m)
  have hpair_m : Measurable (fun p ↦
      (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p) :
        WithLp 2 (EuclideanSpace ℝ (MVJointIdx dX dY d) × H_Z))) :=
    (inlL2.continuous.measurable.comp
      ((equivMVObs dX dY d).symm.continuous.measurable.comp hproj_m)).add
      (inrL2.continuous.measurable.comp hRd_m)
  let ν_res : Measure H_Z := Q₀.map R_d
  have hRd_G_ker : IsGaussian ν_res ∧ LinearMap.ker (covOp Q₀ R_d).toLinearMap = ⊥ := by
    have h1 := isGaussian_and_ker_covOp_comp (P := Q₀) hpair_m
      hpair_G_ker.2 (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (MVJointIdx dX dY d)) H_Z)
      (ker_adjoint_eq_bot_of_comp_adjoint_eq_id
        (by rw [adjoint_sndL2]; ext z; simp [inrL2]))
    have hfn : (fun p ↦ WithLp.sndL 2 ℝ (EuclideanSpace ℝ (MVJointIdx dX dY d)) H_Z
        (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p))) = R_d := by
      ext p; simp [inlL2, inrL2]
    rwa [hfn] at h1
  have : IsGaussian ν_res := hRd_G_ker.1
  have hQd_ns : Q_d ∈ mvNonsingularGaussianClass dX dY d := by
    have h1 := isGaussian_and_ker_covOp_comp (P := Q₀) hpair_m
      hpair_G_ker.2 (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (MVJointIdx dX dY d)) H_Z)
      (ker_adjoint_eq_bot_of_comp_adjoint_eq_id
        (by rw [adjoint_fstL2]; ext z; simp [inlL2]))
    have hfn : (fun p ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (MVJointIdx dX dY d)) H_Z
        (inlL2 ((equivMVObs dX dY d).symm (projZ p)) + inrL2 (R_d p))) =
        fun p ↦ (equivMVObs dX dY d).symm (projZ p) := by
      ext p; simp [inlL2, inrL2]
    rw [hfn] at h1
    have : IsGaussian (Q₀.map fun p ↦ (equivMVObs dX dY d).symm (projZ p)) := h1.1
    have hfl_m : Measurable (fun p ↦ (equivMVObs dX dY d).symm (projZ p)) :=
      (equivMVObs dX dY d).symm.continuous.measurable.comp hproj_m
    have hfl_lp : MemLp (fun p ↦ (equivMVObs dX dY d).symm (projZ p)) 2 Q₀ :=
      (memLp_map_measure_iff aestronglyMeasurable_id hfl_m.aemeasurable).1 IsGaussian.memLp_two_id
    have hker_map : LinearMap.ker
        (covOp (Q₀.map fun p ↦ (equivMVObs dX dY d).symm (projZ p)) id).toLinearMap = ⊥ := by
      rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
        ← covOp_eq_centeredCovarianceOperator hfl_lp]
      exact h1.2
    obtain ⟨S_Q, hS_Q, hEq_Q⟩ := exists_multivariateGaussian_posDef_of_ker_covOp_eq_bot
      (Q₀.map fun p ↦ (equivMVObs dX dY d).symm (projZ p)) hker_map
    rw [mem_mvNonsingularGaussianClass]
    refine ⟨∫ x, x ∂Q₀.map (fun p ↦ (equivMVObs dX dY d).symm (projZ p)), S_Q, hS_Q, ?_⟩
    rw [← hEq_Q, Measure.map_map (equivMVObs dX dY d).continuous.measurable hfl_m]
    have hcomp : ((equivMVObs dX dY d) ∘ fun p ↦ (equivMVObs dX dY d).symm (projZ p)) = projZ := by
      funext p; exact (equivMVObs dX dY d).apply_symm_apply (projZ p)
    rw [hcomp]
  have hRd_Zh_ind : IndepFun R_d Z_head Q₀ := by
    let S_tz : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
        WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)) := fun p ↦ inlL2 (Z_tail p) + inrL2 (Z_head p)
    have hStz_m : Measurable S_tz :=
      (inlL2.continuous.measurable.comp hZt_m).add (inrL2.continuous.measurable.comp hZh_m)
    let L_rz : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)) →L[ℝ]
        WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)) :=
      inlL2 ∘L (WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) -
        M_d ∘L WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))) +
        inrL2 ∘L WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))
    have hGRZ : IsGaussian (Q₀.map fun p ↦
        (inlL2 (R_d p) + inrL2 (Z_head p) : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) := by
      have heq : (fun p ↦ (inlL2 (R_d p) + inrL2 (Z_head p) :
          WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) =
          fun p ↦ L_rz (S_tz p) + (-inlL2 c₀) := by
        ext p
        apply (WithLp.equiv 2 _).injective; ext1
        · simp [L_rz, S_tz, R_d, c₀, inlL2, inrL2, map_sub]; abel
        · simp [L_rz, S_tz, inlL2, inrL2]
      rw [heq]
      exact isGaussian_map_clm_add_const hStz_m L_rz (-inlL2 c₀)
    have : IsGaussian (Q₀.map fun p ↦
        (inlL2 (R_d p) + inrL2 (Z_head p) : WithLp 2 (H_Z × EuclideanSpace ℝ (Fin d)))) := hGRZ
    refine (prop5_gaussian_indep_iff_crossCov_zero Q₀ hRd_m hZh_m).2 ?_
    have hS_lp : MemLp S_tz 2 Q₀ :=
      (memLp_map_measure_iff aestronglyMeasurable_id hStz_m.aemeasurable).1
        IsGaussian.memLp_two_id
    have haff := crossCovOp_affine hS_lp hS_lp
      (WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) -
        M_d ∘L WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)))
      (WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))) (-c₀) 0
    have hR_eq : (fun p ↦ (WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) -
        M_d ∘L WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))) (S_tz p) + (-c₀)) = R_d := by
      ext p; simp [S_tz, R_d, c₀, inlL2, inrL2, map_sub]; abel
    have hZ_eq : (fun p ↦ WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) (S_tz p) + 0) =
        Z_head := by
      ext p; simp [S_tz, inlL2, inrL2]
    rw [hR_eq, hZ_eq, adjoint_sndL2] at haff
    rw [haff, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
    have hc12 : WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) ∘L
        crossCovOp Q₀ S_tz S_tz ∘L inrL2 = crossCovOp Q₀ Z_tail Z_head := by
      have h := crossCovOp_affine hS_lp hS_lp
        (WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)))
        (WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))) 0 0
      have h1 : (fun p ↦ WithLp.fstL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) (S_tz p) + 0) =
          Z_tail := by
        ext p; simp [S_tz, inlL2, inrL2]
      rw [h1, hZ_eq, adjoint_sndL2] at h; exact h.symm
    have hc22 : WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)) ∘L
        crossCovOp Q₀ S_tz S_tz ∘L inrL2 = covOp Q₀ Z_head := by
      have h := crossCovOp_affine hS_lp hS_lp
        (WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d)))
        (WithLp.sndL 2 ℝ H_Z (EuclideanSpace ℝ (Fin d))) 0 0
      rw [hZ_eq, adjoint_sndL2] at h; exact h.symm
    rw [hc12, hc22, hMd, sub_self]
  have hCI_Rd : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1)) R_d Z_head := by
    have h1 := hCI_d.comp_right (measurable_seqToHilbert e)
    have hseq : (fun p ↦ seqToHilbert e (fun k : ℕ ↦ ⟪p.2.2, e (d + k)⟫_ℝ)) = Z_tail := by
      ext p; exact seqToHilbert_inner_tail e d p.2.2
    rw [hseq] at h1
    let eHead : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.toMeasurableEquiv
    have h2 : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1)) Z_tail Z_head :=
      h1.of_mutual_cond eHead.measurable eHead.symm.measurable
        (fun p ↦ by ext i; exact basisHeadProj_apply_ofLp e d p.2.2 i)
        (fun p ↦ funext fun i ↦ (basisHeadProj_apply_ofLp e d p.2.2 i).symm)
    exact condIndepRV_prod_self_comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hZt_m hZh_m h2
      (φX := fun q ↦ q.1)
      (φY := fun q : H_Z × EuclideanSpace ℝ (Fin d) ↦ q.1 - Q₀[Z_tail] - M_d (q.2 - Q₀[Z_head]))
      measurable_fst
      ((measurable_fst.sub measurable_const).sub
        (M_d.continuous.measurable.comp (measurable_snd.sub measurable_const)))
      (MeasurableEquiv.refl _)
  have hprod_Q : Q₀.map (fun p ↦ (projZ p, R_d p)) = Q_d.prod ν_res := by
    have h := map_prod_eq_prod_of_condIndepRV_of_indepFun
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hZh_m hRd_m hCI_Rd hRd_Zh_ind
    let assoc : ((EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) ×
        EuclideanSpace ℝ (Fin d)) ≃ᵐ MVObs dX dY d :=
      MeasurableEquiv.prodAssoc
    have h1 := congrArg (fun μ ↦ μ.map (Prod.map assoc id)) h
    rw [Measure.map_map (assoc.measurable.prodMap measurable_id)
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hZh_m).prodMk hRd_m),
      ← Measure.map_prod_map _ _ assoc.measurable measurable_id, Measure.map_id,
      Measure.map_map assoc.measurable
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hZh_m)] at h1
    exact h1
  let liftMap := zBasisLiftMap e dX dY d M_d c₀
  have hlift_m := measurable_zBasisLiftMap e dX dY d M_d c₀
  have hlift_Q : (Q_d.prod ν_res).map liftMap = Q₀ := by
    have hprojR_m : Measurable (fun p ↦ (projZ p, R_d p)) :=
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hZh_m)).prodMk hRd_m
    rw [← hprod_Q, Measure.map_map hlift_m hprojR_m]
    have hcomp : (liftMap ∘ fun p ↦ (projZ p, R_d p)) = id := by
      funext ⟨x, y, z⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change basisHeadIncl e d (Z_head (x, y, z)) +
        basisTailShiftIncl e d (R_d (x, y, z) + M_d (Z_head (x, y, z)) + c₀) = z
      have hsub : R_d (x, y, z) + M_d (Z_head (x, y, z)) + c₀ = Z_tail (x, y, z) := by
        dsimp only [R_d, c₀]; rw [map_sub]; abel
      rw [hsub]
      exact basisHeadIncl_add_basisTailShiftIncl_eq e d z
    rw [hcomp, Measure.map_id]
  have : IsProbabilityMeasure Q_d := by
    rcases (mem_mvNonsingularGaussianClass dX dY d).1 hQd_ns with ⟨m, S, _, hEq⟩
    rw [hEq]
    exact (Measure.isProbabilityMeasure_map_iff
      (equivMVObs dX dY d).continuous.measurable.aemeasurable).2 inferInstance
  have hQd_not_ci : ¬ IsCondIndepLaw Q_d := fun hci ↦
    hQ₀_not_ci (by
      rw [← hlift_Q]
      exact isCondIndepLaw_zBasisLiftMap e dX dY d M_d c₀ ν_res Q_d hci)
  have hRd_lp0 : MemLp R_d 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hRd_m.aemeasurable).1
      (by change MemLp id 2 ν_res; exact IsGaussian.memLp_two_id)
  have hker_ν : LinearMap.ker (covOp ν_res (id : H_Z → H_Z)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      ← covOp_eq_centeredCovarianceOperator hRd_lp0]
    exact hRd_G_ker.2
  refine ⟨ν_res, liftMap, inferInstance, hlift_m,
    mem_altClass.2 ⟨hQd_ns, hQd_not_ci⟩, hlift_Q, fun P_d hPd ↦ ?_⟩
  rw [mem_marginalMatchedNullClass] at hPd
  have hPd_ns_hilb : P_d ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin d)) := by
    rw [hilbertNonsingularGaussianClass_euclidean_eq]; exact hPd.1.1
  have : IsProbabilityMeasure P_d :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hPd_ns_hilb
  have hPlift_ns := zBasisLiftMap_mem_nonsingular e dX dY d M_d c₀ ν_res hker_ν hPd.1.1
  have hPlift_Z : ((P_d.prod ν_res).map liftMap).map (fun p ↦ p.2.2) = Q₀.map (fun p ↦ p.2.2) := by
    have hZ_lift : ∀ (μ : Measure (MVObs dX dY d)) [IsProbabilityMeasure μ],
        ((μ.prod ν_res).map liftMap).map (fun p ↦ p.2.2) =
          ((μ.map fun q ↦ q.2.2).prod ν_res).map (zBasisLiftEquiv e d M_d c₀) := fun μ _ ↦ by
      rw [Measure.map_map measurable_proj3 hlift_m]
      have hfn : ((fun p : _ × _ × H_Z ↦ p.2.2) ∘ liftMap) =
          (zBasisLiftEquiv e d M_d c₀) ∘ Prod.map (fun q : MVObs dX dY d ↦ q.2.2) id := rfl
      rw [hfn, ← Measure.map_map (zBasisLiftEquiv e d M_d c₀).measurable
          (measurable_proj3.prodMap measurable_id),
        ← Measure.map_prod_map _ _ measurable_proj3 measurable_id,
        Measure.map_id]
    rw [hZ_lift P_d, hPd.2, ← hZ_lift Q_d, hlift_Q]
  exact ⟨mem_marginalMatchedNullClass.2
      ⟨⟨hPlift_ns, isCondIndepLaw_zBasisLiftMap e dX dY d M_d c₀ ν_res P_d hPd.1.2⟩,
        hPlift_Z⟩,
    zBasisLiftMap_exists_reg e dX dY d M_d c₀ ν_res hker_ν hPd.1.1,
    zBasisLiftMap_tail_condIndep e dX dY d M_d c₀ ν_res P_d⟩

end Papers.arxiv_2101_07108
