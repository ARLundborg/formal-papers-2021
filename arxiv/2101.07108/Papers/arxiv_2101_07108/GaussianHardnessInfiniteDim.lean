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

public import Papers.arxiv_2101_07108.GaussianHardnessYProjection

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic

/-!
# Infinite-Dimensional Gaussian Conditional Independence Hardness (Theorem 1)

Formalization of **Theorem 1** (`thm:main-hardness-theorem`, `article.tex:420–427, 2034–2048`) of
Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with
Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), together with the unconditional
non-vacuity witness **`thm1_nonvacuous`** on
$\mathbb{R}^1 \times \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-- **Theorem 1 (`thm:main-hardness-theorem`, `article.tex:420–427, 2034–2048`)**:
Let $H_X, H_Y, H_Z$ be separable real Hilbert spaces with $H_Z$ infinite-dimensional and at least
one of $H_X$ or $H_Y$ finite-dimensional, and let $\mathcal{P} =
\mathrm{hilbertGaussianFLMClass}\;H_X\;H_Y\;H_Z$. For any alternative $Q_0 \in
\mathrm{altClass}\;\mathcal{P}$, any sample size $n \in \mathbb{N}$, and any measurable test
$\psi_n : (\mathrm{Fin}\;n \to H_X \times H_Y \times H_Z) \to \mathbb{R}$ taking values in $[0, 1]$,
the power of $\psi_n$ against $Q_0^{\otimes n}$ is at most its size over $\mathcal{P}_0^{Q_0}$:
\[
  \mathbb{E}_{Q_0^{\otimes n}}[\psi_n] \le
    \sup_{P_0 \in \mathcal{P}_0^{Q_0}} \mathbb{E}_{P_0^{\otimes n}}[\psi_n].
\] -/
private theorem thm1_finDimX_hard {X₀ Y₀ H_Z : Type*}
    [NormedAddCommGroup X₀] [InnerProductSpace ℝ X₀] [CompleteSpace X₀]
    [SecondCountableTopology X₀] [MeasurableSpace X₀] [BorelSpace X₀]
    [FiniteDimensional ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [SecondCountableTopology Y₀] [MeasurableSpace Y₀] [BorelSpace Y₀]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfZ : ¬ FiniteDimensional ℝ H_Z) (n : ℕ)
    {Q : Measure (X₀ × Y₀ × H_Z)}
    (hQ : Q ∈ altClass (hilbertGaussianFLMClass X₀ Y₀ H_Z))
    {φ : (Fin n → X₀ × Y₀ × H_Z) → ℝ} (hφ : IsTestFunction φ)
    {α₀ : ℝ}
    (hsz : ∀ P₀ ∈ marginalMatchedNullClass (hilbertGaussianFLMClass X₀ Y₀ H_Z) Q,
      rejectionProb (iidSampleLaw n P₀) φ ≤ α₀) :
    rejectionProb (iidSampleLaw n Q) φ ≤ α₀ := by
  have hφ_iff := (isTestFunction_iff φ).1 hφ
  let dX := Module.finrank ℝ X₀
  let eX : X₀ ≃L[ℝ] EuclideanSpace ℝ (Fin dX) :=
    (stdOrthonormalBasis ℝ X₀).repr.toContinuousLinearEquiv
  let trX : X₀ × Y₀ × H_Z → EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z :=
    fun p ↦ (eX p.1, p.2.1, p.2.2)
  let trX_inv : EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z → X₀ × Y₀ × H_Z :=
    fun p ↦ (eX.symm p.1, p.2.1, p.2.2)
  have htrX_m : Measurable trX :=
    (eX.continuous.measurable.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_proj3)
  have htrX_inv_m : Measurable trX_inv :=
    (eX.symm.continuous.measurable.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_proj3)
  rcases mem_altClass.1 hQ with ⟨hQ_flm, hQ_not_ci⟩
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
      (mem_hilbertGaussianFLMClass.1 hQ_flm).1
  let Q_e := Q.map trX
  have : IsProbabilityMeasure Q_e :=
    (Measure.isProbabilityMeasure_map_iff htrX_m.aemeasurable).2 inferInstance
  have hQe_back : Q_e.map trX_inv = Q := by
    dsimp only [Q_e]; rw [Measure.map_map htrX_inv_m htrX_m]
    have hc : (trX_inv ∘ trX) = id := by
      funext ⟨x, y, z⟩; exact Prod.ext (eX.symm_apply_apply x) rfl
    rw [hc, Measure.map_id]
  have hQe_alt : Q_e ∈ altClass
      (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) Y₀ H_Z) := by
    refine mem_altClass.2 ⟨map_fst_cle_mem_hilbertGaussianFLMClass eX hQ_flm, fun hci ↦ ?_⟩
    have h0 := isCondIndepLaw_map_triangular hci
      (φX := fun q ↦ eX.symm q.1) (φY := fun q ↦ q.1)
      (eX.symm.continuous.measurable.comp measurable_fst) measurable_fst
      (MeasurableEquiv.refl H_Z)
    change IsCondIndepLaw (Q_e.map trX_inv) at h0
    rw [hQe_back] at h0
    exact hQ_not_ci h0
  let Fn_inv : (Fin n → EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z) → (Fin n → X₀ × Y₀ × H_Z) :=
    fun w t ↦ trX_inv (w t)
  have hFn_m : Measurable Fn_inv :=
    measurable_pi_iff.2 fun t ↦ htrX_inv_m.comp (measurable_pi_apply t)
  let φ_e : (Fin n → EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z) → ℝ := φ ∘ Fn_inv
  have hφ_e : IsTestFunction φ_e :=
    (isTestFunction_iff φ_e).2 ⟨hφ_iff.1.comp hFn_m, fun w ↦ hφ_iff.2 (Fn_inv w)⟩
  have hrej_e : ∀ (P_e : Measure (EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z))
      [IsProbabilityMeasure P_e],
      rejectionProb (iidSampleLaw n P_e) φ_e =
        rejectionProb (iidSampleLaw n (P_e.map trX_inv)) φ := by
    intro P_e _
    have : IsProbabilityMeasure (P_e.map trX_inv) :=
      (Measure.isProbabilityMeasure_map_iff htrX_inv_m.aemeasurable).2 inferInstance
    have hmn : (iidSampleLaw n P_e).map Fn_inv = iidSampleLaw n (P_e.map trX_inv) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨htrX_inv_m, rfl⟩).map_eq
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmn,
      integral_map hFn_m.aemeasurable hφ_iff.1.aestronglyMeasurable]
    rfl
  have hsz_e : ∀ P_e ∈ marginalMatchedNullClass
      (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) Y₀ H_Z) Q_e,
      rejectionProb (iidSampleLaw n P_e) φ_e ≤ α₀ := by
    intro P_e hPe
    rw [mem_marginalMatchedNullClass] at hPe
    have : IsProbabilityMeasure P_e :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
        (mem_hilbertGaussianFLMClass.1 hPe.1.1).1
    rw [hrej_e P_e]
    refine hsz (P_e.map trX_inv) (mem_marginalMatchedNullClass.2
      ⟨⟨map_fst_cle_mem_hilbertGaussianFLMClass eX.symm hPe.1.1,
        isCondIndepLaw_map_triangular hPe.1.2
          (φX := fun q ↦ eX.symm q.1) (φY := fun q ↦ q.1)
          (eX.symm.continuous.measurable.comp measurable_fst) measurable_fst
          (MeasurableEquiv.refl H_Z)⟩, ?_⟩)
    rw [Measure.map_map measurable_proj3 htrX_inv_m, ← hQe_back,
      Measure.map_map measurable_proj3 htrX_inv_m]
    exact hPe.2
  rw [← hQe_back, ← hrej_e Q_e]
  by_cases hfinY : FiniteDimensional ℝ Y₀
  · have : FiniteDimensional ℝ Y₀ := hfinY
    let dY := Module.finrank ℝ Y₀
    let eY : Y₀ ≃L[ℝ] EuclideanSpace ℝ (Fin dY) :=
      (stdOrthonormalBasis ℝ Y₀).repr.toContinuousLinearEquiv
    let sw1 : EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z → Y₀ × EuclideanSpace ℝ (Fin dX) × H_Z :=
      fun p ↦ (p.2.1, p.1, p.2.2)
    let sw2 : EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dX) × H_Z →
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z :=
      fun p ↦ (p.2.1, p.1, p.2.2)
    let trY : EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z →
        EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z :=
      fun p ↦ (p.1, eY p.2.1, p.2.2)
    let trY_inv : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z →
        EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z :=
      fun p ↦ (p.1, eY.symm p.2.1, p.2.2)
    have htrY_m : Measurable trY :=
      measurable_fst.prodMk
        ((eY.continuous.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          measurable_proj3)
    have htrY_inv_m : Measurable trY_inv :=
      measurable_fst.prodMk
        ((eY.symm.continuous.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          measurable_proj3)
    have htrY_flm : ∀ {P₁ : Measure (EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z)},
        P₁ ∈ hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) Y₀ H_Z →
          P₁.map trY ∈ hilbertGaussianFLMClass
            (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z := by
      intro P₁ hP₁
      have h1 := swapXY_mem_hilbertGaussianFLMClass hP₁
      have h2 := map_fst_cle_mem_hilbertGaussianFLMClass eY h1
      have h3 := swapXY_mem_hilbertGaussianFLMClass h2
      have hsw1_m : Measurable sw1 :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk measurable_proj3)
      have h2_m : Measurable (fun p : Y₀ × EuclideanSpace ℝ (Fin dX) × H_Z ↦
          (eY p.1, p.2.1, p.2.2)) :=
        (eY.continuous.measurable.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_proj3)
      have hsw2_m : Measurable sw2 :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk measurable_proj3)
      rw [Measure.map_map hsw2_m h2_m, Measure.map_map (hsw2_m.comp h2_m) hsw1_m] at h3
      exact h3
    have htrY_inv_flm : ∀ {P₂ : Measure
          (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)},
        P₂ ∈ hilbertGaussianFLMClass
            (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z →
          P₂.map trY_inv ∈ hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) Y₀ H_Z := by
      intro P₂ hP₂
      have h1 := swapXY_mem_hilbertGaussianFLMClass hP₂
      have h2 := map_fst_cle_mem_hilbertGaussianFLMClass eY.symm h1
      have h3 := swapXY_mem_hilbertGaussianFLMClass h2
      have hm1 : Measurable
          (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
            (p.2.1, p.1, p.2.2)) :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk measurable_proj3)
      have hm2 : Measurable
          (fun p : EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dX) × H_Z ↦
            (eY.symm p.1, p.2.1, p.2.2)) :=
        (eY.symm.continuous.measurable.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_proj3)
      have hm3 : Measurable (fun p : Y₀ × EuclideanSpace ℝ (Fin dX) × H_Z ↦
          (p.2.1, p.1, p.2.2)) :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk measurable_proj3)
      rw [Measure.map_map hm3 hm2, Measure.map_map (hm3.comp hm2) hm1] at h3
      exact h3
    let Q_ee := Q_e.map trY
    have : IsProbabilityMeasure Q_ee :=
      (Measure.isProbabilityMeasure_map_iff htrY_m.aemeasurable).2 inferInstance
    have hQee_back : Q_ee.map trY_inv = Q_e := by
      dsimp only [Q_ee]; rw [Measure.map_map htrY_inv_m htrY_m]
      have hc : (trY_inv ∘ trY) = id := by
        funext ⟨x, y, z⟩; exact Prod.ext rfl (Prod.ext (eY.symm_apply_apply y) rfl)
      rw [hc, Measure.map_id]
    have hQee_alt : Q_ee ∈ altClass
        (hilbertGaussianFLMClass
          (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z) := by
      refine mem_altClass.2 ⟨htrY_flm (mem_altClass.1 hQe_alt).1, fun hci ↦ ?_⟩
      have h0 := isCondIndepLaw_map_triangular hci
        (φX := fun q ↦ q.1) (φY := fun q ↦ eY.symm q.1)
        measurable_fst (eY.symm.continuous.measurable.comp measurable_fst)
        (MeasurableEquiv.refl H_Z)
      change IsCondIndepLaw (Q_ee.map trY_inv) at h0
      rw [hQee_back] at h0
      exact (mem_altClass.1 hQe_alt).2 h0
    let Gn_inv : (Fin n → EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
        (Fin n → EuclideanSpace ℝ (Fin dX) × Y₀ × H_Z) := fun w t ↦ trY_inv (w t)
    have hGn_m : Measurable Gn_inv :=
      measurable_pi_iff.2 fun t ↦ htrY_inv_m.comp (measurable_pi_apply t)
    let φ_ee := φ_e ∘ Gn_inv
    have hφ_e_iff := (isTestFunction_iff φ_e).1 hφ_e
    have hφ_ee : IsTestFunction φ_ee :=
      (isTestFunction_iff φ_ee).2 ⟨hφ_e_iff.1.comp hGn_m, fun w ↦ hφ_e_iff.2 (Gn_inv w)⟩
    have hrej_ee : ∀ (P₂ : Measure
          (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z))
        [IsProbabilityMeasure P₂],
        rejectionProb (iidSampleLaw n P₂) φ_ee =
          rejectionProb (iidSampleLaw n (P₂.map trY_inv)) φ_e := by
      intro P₂ _
      have : IsProbabilityMeasure (P₂.map trY_inv) :=
        (Measure.isProbabilityMeasure_map_iff htrY_inv_m.aemeasurable).2 inferInstance
      have hmn : (iidSampleLaw n P₂).map Gn_inv = iidSampleLaw n (P₂.map trY_inv) := by
        rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
        exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨htrY_inv_m, rfl⟩).map_eq
      rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmn,
        integral_map hGn_m.aemeasurable hφ_e_iff.1.aestronglyMeasurable]
      rfl
    rw [← hQee_back, ← hrej_ee Q_ee]
    refine thm8_gaussian_finiteDim_XY_infiniteDim_Z_hard hinfZ n dX dY hQee_alt hφ_ee
      fun P₂ hP₂ ↦ ?_
    rw [mem_marginalMatchedNullClass] at hP₂
    have : IsProbabilityMeasure P₂ :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
        (mem_hilbertGaussianFLMClass.1 hP₂.1.1).1
    rw [hrej_ee P₂]
    refine hsz_e (P₂.map trY_inv) (mem_marginalMatchedNullClass.2
      ⟨⟨htrY_inv_flm hP₂.1.1,
        isCondIndepLaw_map_triangular hP₂.1.2
          (φX := fun q ↦ q.1) (φY := fun q ↦ eY.symm q.1)
          measurable_fst (eY.symm.continuous.measurable.comp measurable_fst)
          (MeasurableEquiv.refl H_Z)⟩, ?_⟩)
    rw [Measure.map_map measurable_proj3 htrY_inv_m, ← hQee_back,
      Measure.map_map measurable_proj3 htrY_inv_m]
    exact hP₂.2
  · exact thm1_euclideanX_infiniteY_hard hfinY hinfZ n dX hQe_alt hφ_e hsz_e

theorem thm1_main_hardness_theorem {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfZ : ¬ FiniteDimensional ℝ H_Z)
    (hfinXY : FiniteDimensional ℝ H_X ∨ FiniteDimensional ℝ H_Y)
    (n : ℕ)
    {Q₀ : Measure (H_X × H_Y × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (hilbertGaussianFLMClass H_X H_Y H_Z))
    {ψ : (Fin n → H_X × H_Y × H_Z) → ℝ} (hψ : IsTestFunction ψ) :
    rejectionProb (iidSampleLaw n Q₀) ψ ≤
      testSize (iidSampleLaw n ''
        marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀) ψ := by
  let α : ℝ :=
    testSize (iidSampleLaw n ''
      marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀) ψ
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  have hbdd : BddAbove (Set.range fun ν :
      ↥(iidSampleLaw n '' marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀) ↦
        rejectionProb ν.1 ψ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨_, P, hP, rfl⟩, rfl⟩
    rw [mem_marginalMatchedNullClass, mem_hilbertGaussianFLMClass] at hP
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP.1.1.1
    dsimp only
    rw [rejectionProb_eq_integral]
    calc ∫ x, ψ x ∂iidSampleLaw n P
        ≤ ∫ _, (1 : ℝ) ∂iidSampleLaw n P :=
          integral_mono_of_nonneg (Eventually.of_forall fun s ↦ (hψ_iff.2 s).1)
            (integrable_const 1) (Eventually.of_forall fun s ↦ (hψ_iff.2 s).2)
      _ = 1 := by simp
  have hsize : ∀ P₀ ∈ marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α := fun P₀ hP₀ ↦ by
    dsimp only [α, testSize]
    exact le_ciSup_of_le hbdd ⟨iidSampleLaw n P₀, P₀, hP₀, rfl⟩ le_rfl
  rcases hfinXY with hfinX | hfinY
  · have : FiniteDimensional ℝ H_X := hfinX
    exact thm1_finDimX_hard hinfZ n hQ₀ hψ hsize
  · have : FiniteDimensional ℝ H_Y := hfinY
    let sw : H_X × H_Y × H_Z → H_Y × H_X × H_Z := fun p ↦ (p.2.1, p.1, p.2.2)
    let sw_inv : H_Y × H_X × H_Z → H_X × H_Y × H_Z := fun p ↦ (p.2.1, p.1, p.2.2)
    have hsw_m : Measurable sw :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk measurable_proj3)
    have hsw_inv_m : Measurable sw_inv :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk measurable_proj3)
    rcases mem_altClass.1 hQ₀ with ⟨hQ₀_flm, hQ₀_not_ci⟩
    have : IsProbabilityMeasure Q₀ :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
        (mem_hilbertGaussianFLMClass.1 hQ₀_flm).1
    let Q_sw := Q₀.map sw
    have : IsProbabilityMeasure Q_sw :=
      (Measure.isProbabilityMeasure_map_iff hsw_m.aemeasurable).2 inferInstance
    have hQsw_back : Q_sw.map sw_inv = Q₀ := by
      dsimp only [Q_sw]; rw [Measure.map_map hsw_inv_m hsw_m]
      have hc : (sw_inv ∘ sw) = id := by funext ⟨_, _, _⟩; rfl
      rw [hc, Measure.map_id]
    have hci_sw_iff : ∀ {P : Measure (H_Y × H_X × H_Z)} [IsProbabilityMeasure P],
        IsCondIndepLaw P → IsCondIndepLaw (P.map sw_inv) := by
      intro P _ hci
      have hsym : CondIndepRV P (fun p ↦ p.2.1) (fun p ↦ p.1) (fun p ↦ p.2.2) :=
        ((isCondIndepLaw_iff P).1 hci).symm
      exact (isCondIndepLaw_map_iff (measurable_fst.comp measurable_snd) measurable_fst
        measurable_proj3).2 hsym
    have hQsw_alt : Q_sw ∈ altClass (hilbertGaussianFLMClass H_Y H_X H_Z) :=
      mem_altClass.2 ⟨swapXY_mem_hilbertGaussianFLMClass hQ₀_flm,
        fun hci ↦ hQ₀_not_ci (by rw [← hQsw_back]; exact hci_sw_iff hci)⟩
    let Swn_inv : (Fin n → H_Y × H_X × H_Z) → (Fin n → H_X × H_Y × H_Z) :=
      fun w t ↦ sw_inv (w t)
    have hSwn_m : Measurable Swn_inv :=
      measurable_pi_iff.2 fun t ↦ hsw_inv_m.comp (measurable_pi_apply t)
    let ψ_sw : (Fin n → H_Y × H_X × H_Z) → ℝ := ψ ∘ Swn_inv
    have hψ_sw : IsTestFunction ψ_sw :=
      (isTestFunction_iff ψ_sw).2 ⟨hψ_iff.1.comp hSwn_m, fun w ↦ hψ_iff.2 (Swn_inv w)⟩
    have hrej_sw : ∀ (P' : Measure (H_Y × H_X × H_Z)) [IsProbabilityMeasure P'],
        rejectionProb (iidSampleLaw n P') ψ_sw =
          rejectionProb (iidSampleLaw n (P'.map sw_inv)) ψ := by
      intro P' _
      have : IsProbabilityMeasure (P'.map sw_inv) :=
        (Measure.isProbabilityMeasure_map_iff hsw_inv_m.aemeasurable).2 inferInstance
      have hmn : (iidSampleLaw n P').map Swn_inv = iidSampleLaw n (P'.map sw_inv) := by
        rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
        exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hsw_inv_m, rfl⟩).map_eq
      rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmn,
        integral_map hSwn_m.aemeasurable hψ_iff.1.aestronglyMeasurable]
      rfl
    have hgoal : rejectionProb (iidSampleLaw n Q₀) ψ =
        rejectionProb (iidSampleLaw n Q_sw) ψ_sw := by
      rw [hrej_sw Q_sw, hQsw_back]
    rw [hgoal]
    refine thm1_finDimX_hard hinfZ n hQsw_alt hψ_sw fun P' hP' ↦ ?_
    rw [mem_marginalMatchedNullClass] at hP'
    have : IsProbabilityMeasure P' :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
        (mem_hilbertGaussianFLMClass.1 hP'.1.1).1
    rw [hrej_sw P']
    refine hsize (P'.map sw_inv) (mem_marginalMatchedNullClass.2
      ⟨⟨swapXY_mem_hilbertGaussianFLMClass hP'.1.1, hci_sw_iff hP'.1.2⟩, ?_⟩)
    rw [Measure.map_map measurable_proj3 hsw_inv_m, ← hQsw_back,
      Measure.map_map measurable_proj3 hsw_inv_m]
    exact hP'.2

/-- Binary $\{0, 1\}$-valued corollary of **Theorem 1 (`article.tex:424`)**:
$\mathbb{P}_Q(\psi_n = 1) \le \sup_{P \in \mathcal{P}_0^Q} \mathbb{P}_P(\psi_n = 1)$. -/
theorem thm1_main_hardness_theorem_prob {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfZ : ¬ FiniteDimensional ℝ H_Z)
    (hfinXY : FiniteDimensional ℝ H_X ∨ FiniteDimensional ℝ H_Y)
    (n : ℕ)
    {Q₀ : Measure (H_X × H_Y × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (hilbertGaussianFLMClass H_X H_Y H_Z))
    {ψ : (Fin n → H_X × H_Y × H_Z) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bin : ∀ s, ψ s = 0 ∨ ψ s = 1) :
    (iidSampleLaw n Q₀).real {s | ψ s = 1} ≤
      ⨆ P₀ : marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀,
        (iidSampleLaw n P₀.1).real {s | ψ s = 1} := by
  have hR : MeasurableSet {s | ψ s = 1} := hψ_meas (measurableSet_singleton 1)
  have hψ_eq : ψ = ({s | ψ s = 1}).indicator fun _ ↦ (1 : ℝ) := by
    ext s
    rcases hψ_bin s with h0 | h1
    · simp [h0]
    · simp [h1]
  have hψ_test : IsTestFunction ψ := by
    rw [isTestFunction_iff]
    refine ⟨hψ_meas, fun s ↦ ?_⟩
    rcases hψ_bin s with h0 | h1
    · simp [h0]
    · simp [h1]
  have hQ₀_ns := (mem_hilbertGaussianFLMClass.1 (mem_altClass.1 hQ₀).1).1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  have hmain := thm1_main_hardness_theorem hinfZ hfinXY n hQ₀ hψ_test
  have hQ_rej : rejectionProb (iidSampleLaw n Q₀) ψ =
      (iidSampleLaw n Q₀).real {s | ψ s = 1} := by
    conv_lhs => rw [hψ_eq]
    exact rejectionProb_indicator (iidSampleLaw n Q₀) hR
  rw [hQ_rej] at hmain
  refine hmain.trans ?_
  unfold testSize
  have hbdd : BddAbove (Set.range fun P₀ :
      marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀ ↦
        (iidSampleLaw n P₀.1).real {s | ψ s = 1}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    rw [mem_marginalMatchedNullClass, mem_hilbertGaussianFLMClass] at hP
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP.1.1.1
    exact measureReal_le_one
  by_cases hne :
      Nonempty ↥(iidSampleLaw n ''
        marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀)
  · refine ciSup_le fun ⟨_, P, hP, rfl⟩ ↦ ?_
    have hP' := hP
    rw [mem_marginalMatchedNullClass, mem_hilbertGaussianFLMClass] at hP'
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP'.1.1.1
    have hP_rej : rejectionProb (iidSampleLaw n P) ψ =
        (iidSampleLaw n P).real {s | ψ s = 1} := by
      conv_lhs => rw [hψ_eq]
      exact rejectionProb_indicator (iidSampleLaw n P) hR
    dsimp only
    rw [hP_rej]
    exact le_ciSup_of_le hbdd ⟨P, hP⟩ le_rfl
  · have : IsEmpty
        ↥(iidSampleLaw n '' marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀) :=
      not_nonempty_iff.1 hne
    rw [Real.iSup_of_isEmpty]
    have : IsEmpty (marginalMatchedNullClass (hilbertGaussianFLMClass H_X H_Y H_Z) Q₀) :=
      ⟨fun ⟨P, hP⟩ ↦ hne ⟨⟨iidSampleLaw n P, P, hP, rfl⟩⟩⟩
    rw [Real.iSup_of_isEmpty]

/-! ## 4. Non-Vacuity Witness for Theorem 1 (`thm1_nonvacuous`) -/

section Thm1NonVacuous

private noncomputable def thm1WitSeqCov : SeqL2 →L[ℝ] SeqL2 :=
  hilbertBasisDiagCLM seqL2Basis (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)))

private noncomputable def thm1WitSeqLaw : Measure SeqL2 :=
  hilbertGaussian 0 thm1WitSeqCov

private noncomputable def thm1WitNullLaw :
    Measure (EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2) :=
  (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
    (thm1WitSeqLaw.prod thm1WitSeqLaw)

private noncomputable def thm1WitL0 : SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (innerSL ℝ (seqL2Basis 0)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private noncomputable def thm1WitShearCLE :
    (EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ _ _ +
        thm1WitL0 ∘L (ContinuousLinearMap.fst ℝ SeqL2 SeqL2 ∘L ContinuousLinearMap.snd ℝ _ _))
      (ContinuousLinearMap.snd ℝ _ _))
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ _ _ -
        thm1WitL0 ∘L (ContinuousLinearMap.fst ℝ SeqL2 SeqL2 ∘L ContinuousLinearMap.snd ℝ _ _))
      (ContinuousLinearMap.snd ℝ _ _))
    (fun ⟨x, y, z⟩ ↦ by simp)
    (fun ⟨x, y, z⟩ ↦ by simp)

private noncomputable def thm1WitAltLaw :
    Measure (EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2) :=
  thm1WitNullLaw.map thm1WitShearCLE

private theorem thm1WitSeqCov_props :
    thm1WitSeqCov.IsPositive ∧
    thm1WitSeqCov ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge SeqL2 SeqL2).finiteSubmodule ∧
    LinearMap.ker thm1WitSeqCov.toLinearMap = ⊥ := by
  have hpos_seq : ∀ k : ℕ, 0 < ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by positivity
  have hsum : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h ↦ Nat.succ.inj h)
  have hsum_abs : Summable (fun k : ℕ ↦ |((1 / 2 : ℝ) ^ (k + 1))|) := by
    simpa only [abs_of_pos (hpos_seq _)] using hsum
  refine ⟨isPositive_hilbertBasisDiagCLM seqL2Basis (fun k ↦ (hpos_seq k).le),
    hilbertBasisDiagCLM_mem_traceClass seqL2Basis hsum_abs, ?_⟩
  have hbdd : Memℓp (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1))) ∞ :=
    memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (hpos_seq k).le]
      exact pow_le_one₀ (by positivity) (by norm_num)⟩
  exact (ker_hilbertBasisDiagCLM_eq_bot_iff seqL2Basis hbdd).2 fun k ↦ (hpos_seq k).ne'

private theorem thm1WitNullLaw_mem_flm :
    thm1WitNullLaw ∈
      hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2 := by
  have hc_props := thm1WitSeqCov_props
  have : IsGaussian thm1WitSeqLaw := by unfold thm1WitSeqLaw; infer_instance
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hker_seq : LinearMap.ker (covOp thm1WitSeqLaw (id : SeqL2 → SeqL2)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id]
    unfold thm1WitSeqLaw
    rw [centeredCovarianceOperator_hilbertGaussian 0 hc_props.1 hc_props.2.1]
    exact hc_props.2.2
  have hker_μ1 : LinearMap.ker (covOp μ₁ (id : EuclideanSpace ℝ (Fin 1) → _)).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change covOp μ₁ id u = 0 at hu
    have hq : ⟪covOp μ₁ id u, u⟫_ℝ = 0 := by rw [hu, inner_zero_left]
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      inner_centeredCovarianceOperator,
      ProbabilityTheory.covarianceBilin_multivariateGaussian Matrix.PosDef.one.posSemidef] at hq
    simp only [Matrix.one_mulVec] at hq
    have hu0 : u.ofLp 0 = 0 := by
      have : u.ofLp 0 * u.ofLp 0 = 0 := by simpa [dotProduct] using hq
      exact mul_self_eq_zero.1 this
    apply WithLp.ofLp_injective; ext i; fin_cases i; exact hu0
  have hPG_yz := isGaussian_prod_hilbert thm1WitSeqLaw thm1WitSeqLaw
  have : IsGaussian ((thm1WitSeqLaw.prod thm1WitSeqLaw).map
      fun p : SeqL2 × SeqL2 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (SeqL2 × SeqL2))) := hPG_yz.1
  have hy_lp : MemLp (Prod.fst : SeqL2 × SeqL2 → SeqL2) 2 (thm1WitSeqLaw.prod thm1WitSeqLaw) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
      (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
  have hz_lp : MemLp (Prod.snd : SeqL2 × SeqL2 → SeqL2) 2 (thm1WitSeqLaw.prod thm1WitSeqLaw) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
  have hker_y : LinearMap.ker
      (covOp (thm1WitSeqLaw.prod thm1WitSeqLaw) Prod.fst).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator hy_lp, Measure.map_fst_prod, measure_univ, one_smul,
      ← Measure.map_id (μ := thm1WitSeqLaw),
      ← covOp_eq_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := thm1WitSeqLaw))]
    exact hker_seq
  have hker_z : LinearMap.ker
      (covOp (thm1WitSeqLaw.prod thm1WitSeqLaw) Prod.snd).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator hz_lp, Measure.map_snd_prod, measure_univ, one_smul,
      ← Measure.map_id (μ := thm1WitSeqLaw),
      ← covOp_eq_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := thm1WitSeqLaw))]
    exact hker_seq
  have hker_yz := ker_covOp_inl_add_inr_of_crossCov_zero hy_lp hz_lp hPG_yz.2.2.1 hker_y hker_z
  have hPG_xyz := isGaussian_prod_hilbert μ₁
    ((thm1WitSeqLaw.prod thm1WitSeqLaw).map
      fun p : SeqL2 × SeqL2 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (SeqL2 × SeqL2)))
  have hnull_map : thm1WitNullLaw.map packJointHilbert =
      (μ₁.prod ((thm1WitSeqLaw.prod thm1WitSeqLaw).map
        fun p : SeqL2 × SeqL2 ↦ (inlL2 p.1 + inrL2 p.2 : WithLp 2 (SeqL2 × SeqL2)))).map
        (fun q ↦ (inlL2 q.1 + inrL2 q.2 :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)))) := by
    unfold thm1WitNullLaw packJointHilbert
    dsimp only [μ₁]
    have h := map_inlL2_add_inrL2_prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (thm1WitSeqLaw.prod thm1WitSeqLaw) measurable_id (measurable_inlL2_add_inrL2 SeqL2 SeqL2)
    simpa only [Measure.map_id, id_eq] using h
  have hG_null : IsGaussian (thm1WitNullLaw.map packJointHilbert) := by
    rw [hnull_map]; exact hPG_xyz.1
  have : IsGaussian (thm1WitNullLaw.map packJointHilbert) := hG_null
  have : IsGaussian (thm1WitNullLaw.map fun ω ↦
      inlL2 ω.1 + inrL2 (inlL2 ω.2.1 + inrL2 ω.2.2)) := hG_null
  have : IsProbabilityMeasure thm1WitNullLaw := by unfold thm1WitNullLaw; infer_instance
  have hpYZ_m0 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) :=
    (measurable_inlL2_add_inrL2 SeqL2 SeqL2).comp measurable_snd
  have hp21_m0 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hnull_ns : thm1WitNullLaw ∈
      hilbertNonsingularGaussianClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2 := by
    refine ⟨hG_null, ?_⟩
    have hx_lp : MemLp (Prod.fst :
        EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 → EuclideanSpace ℝ (Fin 1)) 2
        thm1WitNullLaw :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
        (by
          unfold thm1WitNullLaw
          rw [Measure.map_fst_prod, measure_univ, one_smul]
          exact IsGaussian.memLp_two_id)
    have hyz_lp : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
        (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) 2 thm1WitNullLaw :=
      (memLp_map_measure_iff aestronglyMeasurable_id hpYZ_m0.aemeasurable).1
        (by
          unfold thm1WitNullLaw
          rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
              (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
              (fun q : SeqL2 × SeqL2 ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (SeqL2 × SeqL2))) ∘
                Prod.snd from rfl,
            ← Measure.map_map (measurable_inlL2_add_inrL2 SeqL2 SeqL2) measurable_snd,
            Measure.map_snd_prod, measure_univ, one_smul]
          exact IsGaussian.memLp_two_id)
    have hind_x_yz : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 → _)
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) thm1WitNullLaw := by
      unfold thm1WitNullLaw
      exact indepFun_comp_fst_snd μ₁ (thm1WitSeqLaw.prod thm1WitSeqLaw) measurable_id
        (measurable_inlL2_add_inrL2 SeqL2 SeqL2)
    have hcc_xyz0 : crossCovOp thm1WitNullLaw (Prod.fst : _ → _)
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) = 0 :=
      (prop5_gaussian_indep_iff_crossCov_zero thm1WitNullLaw measurable_fst hpYZ_m0).1 hind_x_yz
    have hkx : LinearMap.ker (covOp thm1WitNullLaw Prod.fst).toLinearMap = ⊥ := by
      rw [covOp_eq_centeredCovarianceOperator hx_lp]
      unfold thm1WitNullLaw
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      change LinearMap.ker (centeredCovarianceOperator μ₁).toLinearMap = ⊥
      rw [← Measure.map_id (μ := μ₁),
        ← covOp_eq_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := μ₁))]
      exact hker_μ1
    have hkyz : LinearMap.ker
        (covOp thm1WitNullLaw
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2)))).toLinearMap = ⊥ := by
      rw [covOp_eq_centeredCovarianceOperator hyz_lp]
      unfold thm1WitNullLaw
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
          (fun q : SeqL2 × SeqL2 ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (SeqL2 × SeqL2))) ∘
            Prod.snd from rfl,
        ← Measure.map_map (measurable_inlL2_add_inrL2 SeqL2 SeqL2) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← covOp_eq_centeredCovarianceOperator (memLp_inl_add_inr hy_lp hz_lp)]
      exact hker_yz
    exact ker_covOp_inl_add_inr_of_crossCov_zero hx_lp hyz_lp hcc_xyz0 hkx hkyz
  have hind_x_yz : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 → _)
      (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) thm1WitNullLaw := by
    unfold thm1WitNullLaw
    exact indepFun_comp_fst_snd μ₁ (thm1WitSeqLaw.prod thm1WitSeqLaw) measurable_id
      (measurable_inlL2_add_inrL2 SeqL2 SeqL2)
  have hcc_x_yz : crossCovOp thm1WitNullLaw (fun p ↦ p.1)
      (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) = 0 :=
    (prop5_gaussian_indep_iff_crossCov_zero thm1WitNullLaw measurable_fst hpYZ_m0).1 hind_x_yz
  have hJ0 : MemLp (packJointHilbert : _ → _) 2 thm1WitNullLaw :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hx0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.1) 2 thm1WitNullLaw :=
    memLp_fst_of_pack hJ0
  have hyz0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) 2 thm1WitNullLaw :=
    memLp_snd_pair_of_pack hJ0
  have hcc_xz : crossCovOp thm1WitNullLaw (fun p ↦ p.1) (fun p ↦ p.2.2) = 0 := by
    have h := crossCovOp_affine hx0 hyz0
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      (WithLp.sndL 2 ℝ SeqL2 SeqL2) 0 0
    simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
    have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
        WithLp.sndL 2 ℝ SeqL2 SeqL2 (inlL2 p.2.1 + inrL2 p.2.2)) = fun p ↦ p.2.2 := by
      funext p; simp [inlL2, inrL2]
    rw [hfn, hcc_x_yz, ContinuousLinearMap.zero_comp] at h
    exact h
  have hcc_yz : crossCovOp thm1WitNullLaw (fun p ↦ p.2.1) (fun p ↦ p.2.2) = 0 := by
    have hind_yz : IndepFun (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1)
        (fun p ↦ p.2.2) thm1WitNullLaw := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hp21_m0.aemeasurable
        measurable_proj3.aemeasurable]
      unfold thm1WitNullLaw
      have h1 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map
          (fun p ↦ (p.2.1, p.2.2)) = thm1WitSeqLaw.prod thm1WitSeqLaw := by
        simp
      have h2 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map (fun p ↦ p.2.1) =
          thm1WitSeqLaw := by
        rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) =
            Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      have h3 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map (fun p ↦ p.2.2) =
          thm1WitSeqLaw := by
        rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.2) =
            Prod.snd ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
      rw [h1, h2, h3]
    have : IsGaussian (thm1WitNullLaw.map fun p ↦
        (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) := by
      let L23 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ]
          WithLp 2 (SeqL2 × SeqL2) :=
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp 2 (SeqL2 × SeqL2))
      have heq : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
          fun p ↦ L23 (packJointHilbert p) := by
        funext p; simp [L23, packJointHilbert, inlL2, inrL2]
      rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L23
    exact (prop5_gaussian_indep_iff_crossCov_zero thm1WitNullLaw
      hp21_m0 measurable_proj3).1 hind_yz
  refine mem_hilbertGaussianFLMClass.2 ⟨hnull_ns, ⟨0, 0, ?_, ?_⟩, ?_,
    fun hfin ↦ (not_finiteDimensional_seqL2 hfin).elim⟩
  · rw [ContinuousLinearMap.zero_comp, hcc_xz]
  · rw [ContinuousLinearMap.zero_comp, hcc_yz]
  · intro _; refine ⟨0, ?_⟩; rw [ContinuousLinearMap.zero_comp, hcc_x_yz]

/-- **Non-vacuity witness for Theorem 1**: exhibits infinite-dimensional $H_Y = H_Z =
\ell^2(\mathbb{N}, \mathbb{R})$ (`SeqL2`), finite-dimensional $H_X = \mathbb{R}^1$, a concrete
alternative $Q_0 \in \mathrm{altClass}\;(\mathrm{hilbertGaussianFLMClass}\;(\mathbb{R}^1)\;
\mathrm{SeqL2}\;\mathrm{SeqL2})$, and a concrete $Z$-marginal-matched null
$P_0 \in \mathcal{P}_0^{Q_0}$, confirming that all hypotheses and classes in
`thm1_main_hardness_theorem` are simultaneously inhabited. -/
theorem thm1_nonvacuous :
    ¬ FiniteDimensional ℝ SeqL2 ∧
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)) ∧
    ∃ (Q₀ P₀ : Measure (EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2)),
      Q₀ ∈ altClass (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2) ∧
      P₀ ∈ marginalMatchedNullClass
        (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2) Q₀ := by
  have hc_props := thm1WitSeqCov_props
  have : IsGaussian thm1WitSeqLaw := by unfold thm1WitSeqLaw; infer_instance
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hnull_flm := thm1WitNullLaw_mem_flm
  have hnull_ns := (mem_hilbertGaussianFLMClass.1 hnull_flm).1
  have : IsGaussian (thm1WitNullLaw.map packJointHilbert) := hnull_ns.1
  have : IsGaussian (thm1WitNullLaw.map fun ω ↦
      inlL2 ω.1 + inrL2 (inlL2 ω.2.1 + inrL2 ω.2.2)) := hnull_ns.1
  have : IsProbabilityMeasure thm1WitNullLaw := by unfold thm1WitNullLaw; infer_instance
  have hp1_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.1) :=
    measurable_fst
  have hp21_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hpYZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) :=
    (measurable_inlL2_add_inrL2 SeqL2 SeqL2).comp measurable_snd
  have halt_ns : thm1WitAltLaw ∈
      hilbertNonsingularGaussianClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2 := by
    unfold thm1WitAltLaw
    simpa only [add_zero] using
      map_affine_mem_hilbertNonsingularGaussianClass hnull_ns thm1WitShearCLE 0
  have : IsGaussian (thm1WitAltLaw.map packJointHilbert) := halt_ns.1
  have : IsProbabilityMeasure thm1WitAltLaw :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass halt_ns
  have hshear_m : Measurable (thm1WitShearCLE :
      EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 → EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2) :=
    thm1WitShearCLE.continuous.measurable
  have hJa : MemLp (packJointHilbert : _ → _) 2 thm1WitAltLaw :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hxa : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.1) 2 thm1WitAltLaw :=
    memLp_fst_of_pack hJa
  have hyza : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) 2 thm1WitAltLaw :=
    memLp_snd_pair_of_pack hJa
  have hya : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) 2 thm1WitAltLaw :=
    memLp_snd_fst_of_pack hJa
  have hza : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.2) 2 thm1WitAltLaw :=
    memLp_snd_snd_of_pack hJa
  have hJ0 : MemLp (packJointHilbert : _ → _) 2 thm1WitNullLaw :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hx0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.1) 2 thm1WitNullLaw :=
    memLp_fst_of_pack hJ0
  have hyz0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) 2 thm1WitNullLaw :=
    memLp_snd_pair_of_pack hJ0
  have hy0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) 2 thm1WitNullLaw :=
    memLp_snd_fst_of_pack hJ0
  have hz0 : MemLp (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.2) 2 thm1WitNullLaw :=
    memLp_snd_snd_of_pack hJ0
  have hcc0_x_yz : crossCovOp thm1WitNullLaw (fun p ↦ p.1)
      (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) = 0 := by
    have hind : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 → _)
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) thm1WitNullLaw := by
      unfold thm1WitNullLaw
      exact indepFun_comp_fst_snd μ₁ (thm1WitSeqLaw.prod thm1WitSeqLaw) measurable_id
        (measurable_inlL2_add_inrL2 SeqL2 SeqL2)
    exact (prop5_gaussian_indep_iff_crossCov_zero thm1WitNullLaw hp1_m hpYZ_m).1 hind
  have hcc0_xz : crossCovOp thm1WitNullLaw (fun p ↦ p.1) (fun p ↦ p.2.2) = 0 := by
    have h1 := crossCovOp_affine hx0 hyz0
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      (WithLp.sndL 2 ℝ SeqL2 SeqL2) 0 0
    simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h1
    have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
        WithLp.sndL 2 ℝ SeqL2 SeqL2 (inlL2 p.2.1 + inrL2 p.2.2)) = fun p ↦ p.2.2 := by
      funext p; simp [inlL2, inrL2]
    rw [hfn, hcc0_x_yz, ContinuousLinearMap.zero_comp] at h1
    exact h1
  have hcc0_yz : crossCovOp thm1WitNullLaw (fun p ↦ p.2.1) (fun p ↦ p.2.2) = 0 := by
    have hind : IndepFun (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1)
        (fun p ↦ p.2.2) thm1WitNullLaw := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hp21_m.aemeasurable
        measurable_proj3.aemeasurable]
      unfold thm1WitNullLaw
      have h1 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map (fun p ↦ (p.2.1, p.2.2)) =
          thm1WitSeqLaw.prod thm1WitSeqLaw := by
        simp
      have h2 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map (fun p ↦ p.2.1) =
          thm1WitSeqLaw := by
        rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) =
            Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      have h3 : (μ₁.prod (thm1WitSeqLaw.prod thm1WitSeqLaw)).map (fun p ↦ p.2.2) =
          thm1WitSeqLaw := by
        rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.2) =
            Prod.snd ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
      rw [h1, h2, h3]
    have : IsGaussian (thm1WitNullLaw.map fun p ↦
        (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) := by
      let L23 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ]
          WithLp 2 (SeqL2 × SeqL2) :=
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp 2 (SeqL2 × SeqL2))
      have heq : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
          fun p ↦ L23 (packJointHilbert p) := by
        funext p; simp [L23, packJointHilbert, inlL2, inrL2]
      rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L23
    exact (prop5_gaussian_indep_iff_crossCov_zero thm1WitNullLaw
      hp21_m measurable_proj3).1 hind
  have halt_flm : thm1WitAltLaw ∈
      hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin 1)) SeqL2 SeqL2 := by
    refine mem_hilbertGaussianFLMClass.2 ⟨halt_ns, ⟨0, 0, ?_, ?_⟩, ?_,
      fun hfin ↦ (not_finiteDimensional_seqL2 hfin).elim⟩
    · rw [ContinuousLinearMap.zero_comp]
      have hp : crossCovOp thm1WitAltLaw (fun p ↦ p.1) (fun p ↦ p.2.2) =
          crossCovOp thm1WitNullLaw (fun p ↦ (thm1WitShearCLE p).1)
            (fun p ↦ (thm1WitShearCLE p).2.2) :=
        crossCovOp_map_eq hshear_m measurable_fst measurable_proj3 hxa hza
      rw [hp]
      change 0 = crossCovOp thm1WitNullLaw (fun p ↦ p.1 + thm1WitL0 p.2.1) (fun p ↦ p.2.2)
      rw [crossCovOp_add_left hx0 (memLp_comp_clm thm1WitL0 hy0) hz0, hcc0_xz, zero_add]
      have haff := crossCovOp_affine hy0 hz0 thm1WitL0 (ContinuousLinearMap.id ℝ SeqL2) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at haff
      rw [haff, hcc0_yz, ContinuousLinearMap.comp_zero]
    · rw [ContinuousLinearMap.zero_comp]
      have hp : crossCovOp thm1WitAltLaw (fun p ↦ p.2.1) (fun p ↦ p.2.2) =
          crossCovOp thm1WitNullLaw (fun p ↦ (thm1WitShearCLE p).2.1)
            (fun p ↦ (thm1WitShearCLE p).2.2) :=
        crossCovOp_map_eq hshear_m hp21_m measurable_proj3 hya hza
      rw [hp]
      exact hcc0_yz.symm
    · intro _
      refine ⟨thm1WitL0 ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2, ?_⟩
      unfold covOp
      have hYZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) :=
        (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
          (inrL2.continuous.measurable.comp measurable_proj3)
      have hp1 : crossCovOp thm1WitAltLaw
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2)))
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
          crossCovOp thm1WitNullLaw
            (fun p ↦ (inlL2 (thm1WitShearCLE p).2.1 + inrL2 (thm1WitShearCLE p).2.2 :
              WithLp 2 (SeqL2 × SeqL2)))
            (fun p ↦ (inlL2 (thm1WitShearCLE p).2.1 + inrL2 (thm1WitShearCLE p).2.2 :
              WithLp 2 (SeqL2 × SeqL2))) :=
        crossCovOp_map_eq hshear_m hYZ_m hYZ_m hyza hyza
      have hp2 : crossCovOp thm1WitAltLaw (fun p ↦ p.1)
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
          crossCovOp thm1WitNullLaw (fun p ↦ (thm1WitShearCLE p).1)
            (fun p ↦ (inlL2 (thm1WitShearCLE p).2.1 + inrL2 (thm1WitShearCLE p).2.2 :
              WithLp 2 (SeqL2 × SeqL2))) :=
        crossCovOp_map_eq hshear_m measurable_fst hYZ_m hxa hyza
      rw [hp1, hp2]
      change (thm1WitL0 ∘L WithLp.fstL 2 ℝ SeqL2 SeqL2) ∘L
          covOp thm1WitNullLaw (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
        crossCovOp thm1WitNullLaw (fun p ↦ p.1 + thm1WitL0 p.2.1)
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2)))
      rw [crossCovOp_add_left hx0 (memLp_comp_clm thm1WitL0 hy0) hyz0, hcc0_x_yz, zero_add]
      have haff0 := crossCovOp_affine hy0 hyz0 thm1WitL0
        (ContinuousLinearMap.id ℝ (WithLp 2 (SeqL2 × SeqL2))) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at haff0
      rw [haff0, ContinuousLinearMap.comp_assoc]
      congr 1
      have haff := crossCovOp_affine hyz0 hyz0 (WithLp.fstL 2 ℝ SeqL2 SeqL2)
        (ContinuousLinearMap.id ℝ (WithLp 2 (SeqL2 × SeqL2))) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at haff
      have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          WithLp.fstL 2 ℝ SeqL2 SeqL2 (inlL2 p.2.1 + inrL2 p.2.2)) = fun p ↦ p.2.1 := by
        funext p; simp [inlL2, inrL2]
      rw [hfn] at haff
      exact haff.symm
  refine ⟨not_finiteDimensional_seqL2, inferInstance, thm1WitAltLaw, thm1WitNullLaw, ?_, ?_⟩
  · refine mem_altClass.2 ⟨halt_flm, fun hci_alt ↦ ?_⟩
    have hci_rv : CondIndepRV thm1WitAltLaw (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) :=
      (isCondIndepLaw_iff _).1 hci_alt
    have hind_yz_alt : IndepFun (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1)
        (fun p ↦ p.2.2) thm1WitAltLaw := by
      have : IsGaussian (thm1WitAltLaw.map fun p ↦
          (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) := by
        let L23 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ]
            WithLp 2 (SeqL2 × SeqL2) :=
          WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp 2 (SeqL2 × SeqL2))
        have heq : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
            (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (SeqL2 × SeqL2))) =
            fun p ↦ L23 (packJointHilbert p) := by
          funext p; simp [L23, packJointHilbert, inlL2, inrL2]
        rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L23
      refine (prop5_gaussian_indep_iff_crossCov_zero thm1WitAltLaw
        hp21_m measurable_proj3).2 ?_
      have hp : crossCovOp thm1WitAltLaw (fun p ↦ p.2.1) (fun p ↦ p.2.2) =
          crossCovOp thm1WitNullLaw (fun p ↦ (thm1WitShearCLE p).2.1)
            (fun p ↦ (thm1WitShearCLE p).2.2) :=
        crossCovOp_map_eq hshear_m hp21_m measurable_proj3 hya hza
      rw [hp]
      exact hcc0_yz
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun
      hp1_m measurable_proj3 hp21_m
      hci_rv hind_yz_alt
    have hind_xy : IndepFun (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.1)
        (fun p ↦ p.2.1) thm1WitAltLaw := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hp1_m.aemeasurable hp21_m.aemeasurable]
      have h1 := congrArg (fun μ ↦ μ.map (Prod.map Prod.fst id)) hprod
      rw [Measure.map_map (measurable_fst.prodMap measurable_id)
          ((hp1_m.prodMk measurable_proj3).prodMk hp21_m),
        ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.map_map measurable_fst (hp1_m.prodMk measurable_proj3)] at h1
      exact h1
    have : IsGaussian (thm1WitAltLaw.map fun p ↦
        (inlL2 p.1 + inrL2 p.2.1 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × SeqL2))) := by
      let L_xy : WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (SeqL2 × SeqL2)) →L[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × SeqL2) :=
        inlL2 ∘L WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp 2 (SeqL2 × SeqL2)) +
          inrL2 ∘L (WithLp.fstL 2 ℝ SeqL2 SeqL2 ∘L
            WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp 2 (SeqL2 × SeqL2)))
      have heq : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          (inlL2 p.1 + inrL2 p.2.1 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × SeqL2))) =
          fun p ↦ L_xy (packJointHilbert p) := by
        funext p; apply (WithLp.equiv 2 _).injective; ext1 <;>
          simp [L_xy, packJointHilbert, inlL2, inrL2]
      rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L_xy
    have hcc_xy0 : crossCovOp thm1WitAltLaw (fun p ↦ p.1) (fun p ↦ p.2.1) = 0 :=
      (prop5_gaussian_indep_iff_crossCov_zero thm1WitAltLaw hp1_m hp21_m).1 hind_xy
    have hcc0_xy : crossCovOp thm1WitNullLaw (fun p ↦ p.1) (fun p ↦ p.2.1) = 0 := by
      have h := crossCovOp_affine hx0 hyz0
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (WithLp.fstL 2 ℝ SeqL2 SeqL2) 0 0
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
      have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦
          WithLp.fstL 2 ℝ SeqL2 SeqL2 (inlL2 p.2.1 + inrL2 p.2.2)) = fun p ↦ p.2.1 := by
        funext p; simp [inlL2, inrL2]
      rw [hfn, hcc0_x_yz, ContinuousLinearMap.zero_comp] at h
      exact h
    have hp_xy : crossCovOp thm1WitAltLaw (fun p ↦ p.1) (fun p ↦ p.2.1) =
        crossCovOp thm1WitNullLaw (fun p ↦ (thm1WitShearCLE p).1)
          (fun p ↦ (thm1WitShearCLE p).2.1) :=
      crossCovOp_map_eq hshear_m measurable_fst hp21_m hxa hya
    rw [hp_xy] at hcc_xy0
    change crossCovOp thm1WitNullLaw (fun p ↦ p.1 + thm1WitL0 p.2.1) (fun p ↦ p.2.1) = 0
      at hcc_xy0
    rw [crossCovOp_add_left hx0 (memLp_comp_clm thm1WitL0 hy0) hy0, hcc0_xy, zero_add]
      at hcc_xy0
    have haff_xy := crossCovOp_affine hy0 hy0 thm1WitL0 (ContinuousLinearMap.id ℝ SeqL2) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at haff_xy
    rw [haff_xy] at hcc_xy0
    have hcov_y : covOp thm1WitNullLaw (fun p ↦ p.2.1) = thm1WitSeqCov := by
      rw [covOp_eq_centeredCovarianceOperator hy0]
      have hmap_y : thm1WitNullLaw.map (fun p ↦ p.2.1) = thm1WitSeqLaw := by
        unfold thm1WitNullLaw
        rw [show (fun p : EuclideanSpace ℝ (Fin 1) × SeqL2 × SeqL2 ↦ p.2.1) =
            Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      rw [hmap_y]
      unfold thm1WitSeqLaw
      exact centeredCovarianceOperator_hilbertGaussian 0 hc_props.1 hc_props.2.1
    change (thm1WitL0 ∘L covOp thm1WitNullLaw (fun p ↦ p.2.1)) = 0 at hcc_xy0
    rw [hcov_y] at hcc_xy0
    have heval := congrArg (fun T : SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
      (T (seqL2Basis 0)).ofLp 0) hcc_xy0
    dsimp only [ContinuousLinearMap.comp_apply, zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
      at heval
    have hbdd : Memℓp (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1))) ∞ :=
      memℓp_infty ⟨1, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (by norm_num)⟩
    have hdiag : thm1WitSeqCov (seqL2Basis 0) = (1 / 2 : ℝ) • seqL2Basis 0 := by
      unfold thm1WitSeqCov
      rw [hilbertBasisDiagCLM_apply_basis seqL2Basis hbdd 0]
      norm_num
    rw [hdiag, map_smul] at heval
    have hL0_e0 : (thm1WitL0 (seqL2Basis 0)).ofLp 0 = 1 := by
      simp [thm1WitL0, EuclideanSpace.single, seqL2Basis.orthonormal.1 0]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hL0_e0, mul_one] at heval
    norm_num at heval
  · refine mem_marginalMatchedNullClass.2 ⟨⟨hnull_flm, ?_⟩, ?_⟩
    · unfold thm1WitNullLaw
      exact isCondIndepLaw_of_indep_prod μ₁ thm1WitSeqLaw thm1WitSeqLaw
    · unfold thm1WitAltLaw
      rw [Measure.map_map measurable_proj3 thm1WitShearCLE.continuous.measurable]
      rfl

end Thm1NonVacuous

end Papers.arxiv_2101_07108
