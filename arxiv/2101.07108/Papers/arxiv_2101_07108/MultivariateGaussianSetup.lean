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

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2101_07108.SimpleGaussianPowerBound

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Conditional Independence Setup and Block Density Helpers

General triangular-transformation invariance of conditional independence, multivariate Gaussian
testing carriers (`MVJointIdx`, `MVObs`, `equivMVObs`, `mvGaussianClass`,
`mvNonsingularGaussianClass`, `rectDiagMatrix`, `mvSimpleAltCovMatrix`, `mvSimpleAltLaw`), and
single-block rotated/generative Gaussian density helpers supporting Appendix A.1–A.2 of Lundborg,
Shah, and Peters (2021/2022) (`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2101_07108

/-! ## 1. Triangular-Transformation Invariance of Conditional Independence -/

/-- For measurable maps $X, Y, Z$ from a standard Borel probability space $\Omega$ into standard
Borel spaces (with $X_1, Y_1$ nonempty), the pushforward law of $(X, Y, Z)$ satisfies
`IsCondIndepLaw` if and only if `CondIndepRV P X Y Z` holds. -/
theorem isCondIndepLaw_map_iff {Ω X₁ Y₁ Z₁ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X₁] [StandardBorelSpace X₁] [Nonempty X₁]
    [MeasurableSpace Y₁] [StandardBorelSpace Y₁] [Nonempty Y₁]
    [MeasurableSpace Z₁] [StandardBorelSpace Z₁]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₁} {Y : Ω → Y₁} {Z : Ω → Z₁}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    IsCondIndepLaw (P.map fun ω ↦ (X ω, Y ω, Z ω)) ↔ CondIndepRV P X Y Z := by
  let F : Ω → X₁ × Y₁ × Z₁ := fun ω ↦ (X ω, Y ω, Z ω)
  have hF : Measurable F := hX.prodMk (hY.prodMk hZ)
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hπ₁ : Measurable (fun p : X₁ × Y₁ × Z₁ ↦ p.1) := measurable_fst
  have hπ₂ : Measurable (fun p : X₁ × Y₁ × Z₁ ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hπ₃ : Measurable (fun p : X₁ × Y₁ × Z₁ ↦ p.2.2) := measurable_snd.comp measurable_snd
  rw [isCondIndepLaw_iff, condIndepRV_iff_condIndepFun hπ₁ hπ₂ hπ₃,
    condIndepRV_iff_condIndepFun hX hY hZ,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hπ₁ hπ₂ hπ₃,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ]
  have hmap_triple :
      (P.map F).map (fun p : X₁ × Y₁ × Z₁ ↦ (p.2.2, p.1, p.2.1)) =
        P.map (fun ω ↦ (Z ω, X ω, Y ω)) := by
    rw [Measure.map_map (hπ₃.prodMk (hπ₁.prodMk hπ₂)) hF]
    rfl
  have hmap_Z : (P.map F).map (fun p : X₁ × Y₁ × Z₁ ↦ p.2.2) = P.map Z := by
    rw [Measure.map_map hπ₃ hF]
    rfl
  have hcd₁ : condDistrib (fun p : X₁ × Y₁ × Z₁ ↦ p.1) (fun p ↦ p.2.2) (P.map F) =ᵐ[P.map Z]
      condDistrib X Z P :=
    condDistrib_map hπ₃.aemeasurable hπ₁.aemeasurable hF.aemeasurable
  have hcd₂ : condDistrib (fun p : X₁ × Y₁ × Z₁ ↦ p.2.1) (fun p ↦ p.2.2) (P.map F) =ᵐ[P.map Z]
      condDistrib Y Z P :=
    condDistrib_map hπ₃.aemeasurable hπ₂.aemeasurable hF.aemeasurable
  have hcomp_eq :
      (Kernel.id ×ₖ (condDistrib (fun p : X₁ × Y₁ × Z₁ ↦ p.1) (fun p ↦ p.2.2) (P.map F) ×ₖ
          condDistrib (fun p : X₁ × Y₁ × Z₁ ↦ p.2.1) (fun p ↦ p.2.2) (P.map F))) ∘ₘ P.map Z =
        (Kernel.id ×ₖ (condDistrib X Z P ×ₖ condDistrib Y Z P)) ∘ₘ P.map Z := by
    apply Measure.comp_congr
    filter_upwards [hcd₁, hcd₂] with z hz₁ hz₂
    rw [Kernel.prod_apply, Kernel.prod_apply, hz₁, hz₂, ← Kernel.prod_apply, ← Kernel.prod_apply]
  rw [hmap_triple, hmap_Z, hcomp_eq]

/-- If $X \perp\!\!\!\perp_P Y \mid Z$, then for any measurable $\varphi_X : X_0 \times Z_0 \to X_1$
and $\varphi_Y : Y_0 \times Z_0 \to Y_1$ and any measurable equivalence
$e_Z : Z_0 \simeq_{\mathrm{m}} Z_1$, we have
$\varphi_X(X, Z) \perp\!\!\!\perp_P \varphi_Y(Y, Z) \mid e_Z(Z)$. -/
theorem condIndepRV_prod_self_comp {Ω X₀ Y₀ Z₀ X₁ Y₁ Z₁ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ₀ : MeasurableSpace Z₀]
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace Z₁]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : CondIndepRV P X Y Z)
    {φX : X₀ × Z₀ → X₁} {φY : Y₀ × Z₀ → Y₁} (hφX : Measurable φX) (hφY : Measurable φY)
    (eZ : Z₀ ≃ᵐ Z₁) :
    CondIndepRV P (fun ω ↦ φX (X ω, Z ω)) (fun ω ↦ φY (Y ω, Z ω)) (fun ω ↦ eZ (Z ω)) := by
  have hCI' : X ⟂ᵢ[Z, hZ; P] Y := (condIndepRV_iff_condIndepFun hX hY hZ).1 hCI
  have hm' : mZ₀.comap Z ≤ mΩ := hZ.comap_le
  let rectXZ : Set (Set (X₀ × Z₀)) :=
    Set.image2 (· ×ˢ ·) {A : Set X₀ | MeasurableSet A} {C : Set Z₀ | MeasurableSet C}
  let rectYZ : Set (Set (Y₀ × Z₀)) :=
    Set.image2 (· ×ˢ ·) {B : Set Y₀ | MeasurableSet B} {D : Set Z₀ | MeasurableSet D}
  let p₁ : Set (Set Ω) := Set.preimage (fun ω ↦ (X ω, Z ω)) '' rectXZ
  let p₂ : Set (Set Ω) := Set.preimage (fun ω ↦ (Y ω, Z ω)) '' rectYZ
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨_, ⟨A₁, hA₁, C₁, hC₁, rfl⟩, rfl⟩ _ ⟨_, ⟨A₂, hA₂, C₂, hC₂, rfl⟩, rfl⟩ _
    refine ⟨(A₁ ∩ A₂) ×ˢ (C₁ ∩ C₂), ⟨A₁ ∩ A₂, hA₁.inter hA₂, C₁ ∩ C₂, hC₁.inter hC₂, rfl⟩, ?_⟩
    ext ω; simp [and_left_comm, and_assoc]
  have hp₂_pi : IsPiSystem p₂ := by
    rintro _ ⟨_, ⟨B₁, hB₁, D₁, hD₁, rfl⟩, rfl⟩ _ ⟨_, ⟨B₂, hB₂, D₂, hD₂, rfl⟩, rfl⟩ _
    refine ⟨(B₁ ∩ B₂) ×ˢ (D₁ ∩ D₂), ⟨B₁ ∩ B₂, hB₁.inter hB₂, D₁ ∩ D₂, hD₁.inter hD₂, rfl⟩, ?_⟩
    ext ω; simp [and_left_comm, and_assoc]
  have hgen₁ : MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance =
      MeasurableSpace.generateFrom p₁ := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hgen₂ : MeasurableSpace.comap (fun ω ↦ (Y ω, Z ω)) inferInstance =
      MeasurableSpace.generateFrom p₂ := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hp₁_meas : ∀ s ∈ p₁, MeasurableSet s := by
    rintro _ ⟨_, ⟨A, hA, C, hC, rfl⟩, rfl⟩
    exact (hX.prodMk hZ) (hA.prod hC)
  have hp₂_meas : ∀ t ∈ p₂, MeasurableSet t := by
    rintro _ ⟨_, ⟨B, hB, D, hD, rfl⟩, rfl⟩
    exact (hY.prodMk hZ) (hB.prod hD)
  have hpull : ∀ {E : Set Ω} {C : Set Z₀}, MeasurableSet E → MeasurableSet C →
      (P⟦(Z ⁻¹' C) ∩ E | mZ₀.comap Z⟧) =ᵐ[P]
        fun ω ↦ (Z ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) ω * (P⟦E | mZ₀.comap Z⟧) ω := by
    intro E C hE hC
    let indC : Ω → ℝ := (Z ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))
    let indE : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hindC_sm : StronglyMeasurable[mZ₀.comap Z] indC := by
      have h1 : StronglyMeasurable (C.indicator fun _ : Z₀ ↦ (1 : ℝ)) :=
        stronglyMeasurable_const.indicator hC
      exact h1.comp_measurable (Measurable.of_comap_le le_rfl)
    have hindE_int : Integrable indE P := integrable_const (1 : ℝ) |>.indicator hE
    have hprod_eq : ((Z ⁻¹' C) ∩ E).indicator (fun _ ↦ (1 : ℝ)) = indC * indE := by
      ext ω; by_cases h1 : Z ω ∈ C <;> by_cases h2 : ω ∈ E <;> simp [indC, indE, h1, h2]
    have hprod_int : Integrable (indC * indE) P := by
      rw [← hprod_eq]
      exact (integrable_const (1 : ℝ)).indicator ((hZ hC).inter hE)
    change P[((Z ⁻¹' C) ∩ E).indicator (fun _ ↦ (1 : ℝ)) | mZ₀.comap Z] =ᵐ[P] _
    rw [hprod_eq]
    exact condExp_mul_of_stronglyMeasurable_left hindC_sm hprod_int hindE_int
  have hsets : CondIndepSets (mZ₀.comap Z) hm' p₁ p₂ P := by
    rw [condIndepSets_iff (mZ₀.comap Z) hm' p₁ p₂ hp₁_meas hp₂_meas P]
    rintro _ _ ⟨_, ⟨A, hA, C, hC, rfl⟩, rfl⟩ ⟨_, ⟨B, hB, D, hD, rfl⟩, rfl⟩
    have hs_eq : (fun ω ↦ (X ω, Z ω)) ⁻¹' (A ×ˢ C) = Z ⁻¹' C ∩ X ⁻¹' A := by
      ext ω; simp [and_comm]
    have ht_eq : (fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ D) = Z ⁻¹' D ∩ Y ⁻¹' B := by
      ext ω; simp [and_comm]
    have hst_eq : (Z ⁻¹' C ∩ X ⁻¹' A) ∩ (Z ⁻¹' D ∩ Y ⁻¹' B) =
        Z ⁻¹' (C ∩ D) ∩ (X ⁻¹' A ∩ Y ⁻¹' B) := by
      ext ω; simp [and_left_comm, and_assoc]
    rw [hs_eq, ht_eq, hst_eq]
    have hAB := (condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY).1 hCI' A B hA hB
    filter_upwards [hpull ((hX hA).inter (hY hB)) (hC.inter hD),
      hpull (hX hA) hC, hpull (hY hB) hD, hAB] with ω h1 h2 h3 h4
    have hCD : (Z ⁻¹' (C ∩ D)).indicator (fun _ ↦ (1 : ℝ)) ω =
        (Z ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) ω * (Z ⁻¹' D).indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hc : Z ω ∈ C <;> by_cases hd : Z ω ∈ D <;> simp [hc, hd]
    change (P⟦Z ⁻¹' (C ∩ D) ∩ (X ⁻¹' A ∩ Y ⁻¹' B) | mZ₀.comap Z⟧) ω =
      (P⟦Z ⁻¹' C ∩ X ⁻¹' A | mZ₀.comap Z⟧) ω * (P⟦Z ⁻¹' D ∩ Y ⁻¹' B | mZ₀.comap Z⟧) ω
    rw [h1, h2, h3, h4, hCD]
    ring
  have hXZ_YZ : CondIndepFun (mZ₀.comap Z) hm' (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P := by
    rw [condIndepFun_iff_condIndep]
    exact hsets.condIndep (hX.prodMk hZ).comap_le (hY.prodMk hZ).comap_le
      hp₁_pi hp₂_pi hgen₁ hgen₂
  have hcomp :
      CondIndepFun (mZ₀.comap Z) hm' (fun ω ↦ φX (X ω, Z ω)) (fun ω ↦ φY (Y ω, Z ω)) P :=
    hXZ_YZ.comp hφX hφY
  have hcomap_eZ : MeasurableSpace.comap (fun ω ↦ eZ (Z ω)) inferInstance = mZ₀.comap Z := by
    have heZ_eq : MeasurableSpace.comap (eZ : Z₀ → Z₁) inferInstance = mZ₀ := by
      apply le_antisymm eZ.measurable.comap_le
      intro s hs
      refine ⟨eZ.symm ⁻¹' s, eZ.symm.measurable hs, ?_⟩
      ext z; simp
    change MeasurableSpace.comap ((eZ : Z₀ → Z₁) ∘ Z) inferInstance = mZ₀.comap Z
    rw [← MeasurableSpace.comap_comp, heZ_eq]
  have hZ' : Measurable (fun ω ↦ eZ (Z ω)) := eZ.measurable.comp hZ
  have hcomp' : (fun ω ↦ φX (X ω, Z ω)) ⟂ᵢ[fun ω ↦ eZ (Z ω), hZ'; P]
      (fun ω ↦ φY (Y ω, Z ω)) := by
    convert hcomp using 1
  exact (condIndepRV_iff_condIndepFun (hφX.comp (hX.prodMk hZ))
    (hφY.comp (hY.prodMk hZ)) hZ').2 hcomp'

/-- Triangular pushforward preservation of `IsCondIndepLaw`: if $(X, Y, Z) \sim P$ satisfies
$X \perp\!\!\!\perp Y \mid Z$, then $(\varphi_X(X, Z), \varphi_Y(Y, Z), e_Z(Z))$ also satisfies
`IsCondIndepLaw`. -/
theorem isCondIndepLaw_map_triangular {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : Type*}
    [MeasurableSpace X₀] [StandardBorelSpace X₀]
    [MeasurableSpace Y₀] [StandardBorelSpace Y₀]
    [MeasurableSpace Z₀] [StandardBorelSpace Z₀]
    [MeasurableSpace X₁] [StandardBorelSpace X₁] [Nonempty X₁]
    [MeasurableSpace Y₁] [StandardBorelSpace Y₁] [Nonempty Y₁]
    [MeasurableSpace Z₁] [StandardBorelSpace Z₁]
    {P : Measure (X₀ × Y₀ × Z₀)} [IsProbabilityMeasure P]
    (hCI : IsCondIndepLaw P)
    {φX : X₀ × Z₀ → X₁} {φY : Y₀ × Z₀ → Y₁} (hφX : Measurable φX) (hφY : Measurable φY)
    (eZ : Z₀ ≃ᵐ Z₁) :
    IsCondIndepLaw (P.map fun p ↦ (φX (p.1, p.2.2), φY (p.2.1, p.2.2), eZ p.2.2)) := by
  have hX : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ p.1) := measurable_fst
  have hY : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hZ : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hX' : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ φX (p.1, p.2.2)) := hφX.comp (hX.prodMk hZ)
  have hY' : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ φY (p.2.1, p.2.2)) := hφY.comp (hY.prodMk hZ)
  have hZ' : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ eZ p.2.2) := eZ.measurable.comp hZ
  exact (isCondIndepLaw_map_iff hX' hY' hZ').2
    (condIndepRV_prod_self_comp hX hY hZ ((isCondIndepLaw_iff P).1 hCI) hφX hφY eZ)

/-- Any independent triple product measure $\mu_X \otimes (\mu_Y \otimes \mu_Z)$ satisfies
`IsCondIndepLaw`. -/
theorem isCondIndepLaw_of_indep_prod {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (μX : Measure X₀) (μY : Measure Y₀) (μZ : Measure Z₀)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ] :
    IsCondIndepLaw (μX.prod (μY.prod μZ)) := by
  let P := μX.prod (μY.prod μZ)
  let fXZ : X₀ × Y₀ × Z₀ → X₀ × Z₀ := fun p ↦ (p.1, p.2.2)
  let fY : X₀ × Y₀ × Z₀ → Y₀ := fun p ↦ p.2.1
  have hXZ : Measurable fXZ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hY : Measurable fY := measurable_fst.comp measurable_snd
  have hQ : IsRegularCondDistrib P fXZ fY (fun _ ↦ μY) := by
    rw [isRegularCondDistrib_iff, isMarkovKernelMap_iff]
    refine ⟨⟨fun _ ↦ inferInstance, fun _ _ ↦ measurable_const⟩, fun B G hB hG ↦ ?_⟩
    rw [integral_const, smul_eq_mul]
    suffices P (fXZ ⁻¹' B ∩ fY ⁻¹' G) = P (fXZ ⁻¹' B) * μY G by
      have hmapB : ((P.map fXZ).restrict B).real Set.univ = (P (fXZ ⁻¹' B)).toReal := by
        rw [Measure.real, Measure.restrict_apply_univ, Measure.map_apply hXZ hB]
      rw [hmapB, Measure.real, Measure.real, this, ENNReal.toReal_mul]
    let ν₁ : Measure (X₀ × Z₀) := P.restrict (Set.univ ×ˢ (G ×ˢ Set.univ)) |>.map fXZ
    let ν₂ : Measure (X₀ × Z₀) := (μY G) • (μX.prod μZ)
    have hν : ν₁ = ν₂ := by
      have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ν₂ := ⟨by simp [ν₂]⟩
      apply Measure.ext_prod
      intro A C hA hC
      simp only [ν₁, ν₂, Measure.map_apply hXZ (hA.prod hC),
        Measure.restrict_apply (hXZ (hA.prod hC)), smul_apply, smul_eq_mul, Measure.prod_prod]
      have hpre : fXZ ⁻¹' (A ×ˢ C) ∩ (Set.univ ×ˢ (G ×ˢ Set.univ)) = A ×ˢ (G ×ˢ C) := by
        ext ⟨x, y, z⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, fXZ, Set.mem_prod,
          Set.mem_univ, true_and, and_true]; tauto
      rw [hpre]
      dsimp only [P]
      rw [Measure.prod_prod, Measure.prod_prod]
      ring
    have h1 := congrArg (fun ν : Measure (X₀ × Z₀) ↦ ν B) hν
    simp only [ν₁, ν₂, Measure.map_apply hXZ hB, Measure.restrict_apply (hXZ hB),
      smul_apply, smul_eq_mul] at h1
    have hpre1 : fXZ ⁻¹' B ∩ (Set.univ ×ˢ (G ×ˢ Set.univ)) = fXZ ⁻¹' B ∩ fY ⁻¹' G := by
      ext ⟨x, y, z⟩; simp [fXZ, fY]
    have hXZ_law : P.map fXZ = μX.prod μZ := by
      apply Measure.ext_prod
      intro A C hA hC
      rw [Measure.map_apply hXZ (hA.prod hC), Measure.prod_prod]
      have hpre2 : fXZ ⁻¹' (A ×ˢ C) = A ×ˢ (Set.univ ×ˢ C) := by
        ext ⟨x, y, z⟩; simp [fXZ]
      dsimp only [P]
      rw [hpre2, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    rw [hpre1, ← hXZ_law, Measure.map_apply hXZ hB, mul_comm] at h1
    exact h1
  rw [isCondIndepLaw_iff]
  exact (prop4_condIndep_of_condDistrib_factor measurable_fst hY
    (measurable_snd.comp measurable_snd) hQ (fun _ ↦ inferInstance) (fun _ _ _ _ ↦ rfl)).2.2

/-! ## 2. Multivariate Gaussian Carriers and Canonical Simple Alternatives -/

/-- Joint index type `(Fin dX ⊕ Fin dY) ⊕ Fin dZ` grouping `(X, Y)` as the top-level first block
and `Z` as the second block. -/
abbrev MVJointIdx (dX dY dZ : ℕ) : Type := (Fin dX ⊕ Fin dY) ⊕ Fin dZ

/-- Single-sample multivariate observation space
$\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times \mathbb{R}^{d_Z}$. -/
abbrev MVObs (dX dY dZ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ)

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (MVJointIdx dX dY dZ)` and
`MVObs dX dY dZ`. -/
noncomputable def equivMVObs (dX dY dZ : ℕ) :
    EuclideanSpace ℝ (MVJointIdx dX dY dZ) ≃L[ℝ] MVObs dX dY dZ where
  toFun v :=
    (WithLp.toLp 2 fun i ↦ v (Sum.inl (Sum.inl i)),
      WithLp.toLp 2 fun j ↦ v (Sum.inl (Sum.inr j)),
      WithLp.toLp 2 fun k ↦ v (Sum.inr k))
  invFun p :=
    WithLp.toLp 2 (Sum.elim (Sum.elim (WithLp.ofLp p.1) (WithLp.ofLp p.2.1)) (WithLp.ofLp p.2.2))
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply WithLp.ofLp_injective; ext; rfl)
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply WithLp.ofLp_injective; ext; rfl)
  left_inv v := by
    apply WithLp.ofLp_injective; ext s
    rcases s with (i | j) | k <;> rfl
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply WithLp.ofLp_injective; ext; rfl)
  continuous_toFun := by
    refine Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _))
      (Continuous.prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ _))
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ _)))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    rcases s with (i | j) | k
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
    · exact (PiLp.continuous_apply 2 _ k).comp (continuous_snd.comp continuous_snd)

@[simp]
theorem equivMVObs_apply (dX dY dZ : ℕ) (v : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) :
    equivMVObs dX dY dZ v =
      (WithLp.toLp 2 fun i ↦ v (Sum.inl (Sum.inl i)),
        WithLp.toLp 2 fun j ↦ v (Sum.inl (Sum.inr j)),
        WithLp.toLp 2 fun k ↦ v (Sum.inr k)) := by
  rfl

@[simp]
theorem equivMVObs_symm_apply (dX dY dZ : ℕ) (p : MVObs dX dY dZ) :
    (equivMVObs dX dY dZ).symm p =
      WithLp.toLp 2 (Sum.elim (Sum.elim (WithLp.ofLp p.1) (WithLp.ofLp p.2.1))
        (WithLp.ofLp p.2.2)) := by
  rfl

/-- The class $\mathcal{P}$ of all jointly Gaussian distributions on
$\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times \mathbb{R}^{d_Z}$
(Theorem 7 & §2, `article.tex:1811`). -/
def mvGaussianClass (dX dY dZ : ℕ) : Set (Measure (MVObs dX dY dZ)) :=
  {P | ∃ (m : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
      (S : Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ),
      S.PosSemidef ∧ P = (multivariateGaussian m S).map (equivMVObs dX dY dZ)}

@[simp]
theorem mem_mvGaussianClass (dX dY dZ : ℕ) {P : Measure (MVObs dX dY dZ)} :
    P ∈ mvGaussianClass dX dY dZ ↔
      ∃ (m : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
        (S : Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ),
        S.PosSemidef ∧ P = (multivariateGaussian m S).map (equivMVObs dX dY dZ) := by
  rfl

/-- The class of jointly Gaussian distributions on
$\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times \mathbb{R}^{d_Z}$ with strictly positive-definite
(non-singular / injective) covariance matrix (Lemma 3 & §2, `article.tex:421, 1878`). -/
def mvNonsingularGaussianClass (dX dY dZ : ℕ) : Set (Measure (MVObs dX dY dZ)) :=
  {P | ∃ (m : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
      (S : Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ),
      S.PosDef ∧ P = (multivariateGaussian m S).map (equivMVObs dX dY dZ)}

@[simp]
theorem mem_mvNonsingularGaussianClass (dX dY dZ : ℕ) {P : Measure (MVObs dX dY dZ)} :
    P ∈ mvNonsingularGaussianClass dX dY dZ ↔
      ∃ (m : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
        (S : Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ),
        S.PosDef ∧ P = (multivariateGaussian m S).map (equivMVObs dX dY dZ) := by
  rfl

theorem mvNonsingularGaussianClass_subset_mvGaussianClass (dX dY dZ : ℕ) :
    mvNonsingularGaussianClass dX dY dZ ⊆ mvGaussianClass dX dY dZ := by
  rintro P ⟨m, S, hS, rfl⟩
  exact ⟨m, S, hS.posSemidef, rfl⟩

/-- The $d_X \times d_Y$ rectangular diagonal matrix $R$ with diagonal entries
$\rho_1, \dots, \rho_r$ where $r = \min(d_X, d_Y)$ (`article.tex:1811, 1878`). -/
def rectDiagMatrix (dX dY : ℕ) (ρ : Fin (min dX dY) → ℝ) :
    Matrix (Fin dX) (Fin dY) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then ρ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0

@[simp]
theorem rectDiagMatrix_apply (dX dY : ℕ) (ρ : Fin (min dX dY) → ℝ) (i : Fin dX) (j : Fin dY) :
    rectDiagMatrix dX dY ρ i j =
      if h : i.1 = j.1 then ρ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := by
  rfl

theorem fullSVD_sigmaMatrix_eq_rectDiagMatrix {dX dY : ℕ} (D : Matrix.FullSVD dX dY) :
    D.sigmaMatrix = rectDiagMatrix dX dY D.s := by
  ext i j; simp [Matrix.FullSVD.sigmaMatrix_apply]

/-- Single-observation covariance matrix of the canonical rectangular-diagonal Gaussian alternative
on $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times \mathbb{R}^{d_Z}$ (`article.tex:1811, 1878`). -/
def mvSimpleAltCovMatrix (dX dY dZ : ℕ) (ρ : Fin (min dX dY) → ℝ) :
    Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 1 (rectDiagMatrix dX dY ρ) (rectDiagMatrix dX dY ρ)ᵀ 1)
    0 0 (1 : Matrix (Fin dZ) (Fin dZ) ℝ)

theorem mvSimpleAltCovMatrix_eq (dX dY dZ : ℕ) (ρ : Fin (min dX dY) → ℝ) :
    mvSimpleAltCovMatrix dX dY dZ ρ =
      Matrix.fromBlocks
        (Matrix.fromBlocks 1 (rectDiagMatrix dX dY ρ) (rectDiagMatrix dX dY ρ)ᵀ 1)
        0 0 (1 : Matrix (Fin dZ) (Fin dZ) ℝ) := by
  rfl

/-- Single-observation law $\tilde{Q}_0 = \mathcal{N}(0, \Sigma_{\tilde{Q}})$ of Theorem 7 and
Lemma 3 (`article.tex:1811, 1878`). -/
noncomputable def mvSimpleAltLaw (dX dY dZ : ℕ) (ρ : Fin (min dX dY) → ℝ) :
    Measure (MVObs dX dY dZ) :=
  (multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY dZ ρ)).map (equivMVObs dX dY dZ)

theorem mvSimpleAltLaw_eq (dX dY dZ : ℕ) (ρ : Fin (min dX dY) → ℝ) :
    mvSimpleAltLaw dX dY dZ ρ =
      (multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY dZ ρ)).map (equivMVObs dX dY dZ) := by
  rfl

/-- Positive-definiteness of $L L^\top$ whenever $L^\top$ has trivial kernel. -/
theorem posDef_mul_transpose_of_ker_transpose {κ ι : Type*} [Fintype κ] [Fintype ι]
    (L : Matrix κ ι ℝ) (hinj : ∀ x : κ → ℝ, Lᵀ *ᵥ x = 0 → x = 0) :
    (L * Lᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · have hy : Lᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj x h0)
    simp only [star_trivial]
    have hdot : dotProduct x ((L * Lᵀ) *ᵥ x) = dotProduct (Lᵀ *ᵥ x) (Lᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hv : x ᵥ* L = Lᵀ *ᵥ x := by
        simpa using Matrix.vecMul_transpose Lᵀ x
      rw [hv]
    rw [hdot]
    obtain ⟨idx, hidx⟩ : ∃ idx : ι, (Lᵀ *ᵥ x) idx ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (funext h)
    have hsq : 0 < (Lᵀ *ᵥ x) idx * (Lᵀ *ᵥ x) idx := mul_self_pos.2 hidx
    exact lt_of_lt_of_le hsq (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ idx))

/-- When $|\rho_i| < 1$ for all $i$, `mvSimpleAltCovMatrix dX dY dZ ρ` is strictly positive
definite. -/
theorem posDef_mvSimpleAltCovMatrix (dX dY dZ : ℕ) {ρ : Fin (min dX dY) → ℝ}
    (hρ : ∀ i, |ρ i| < 1) :
    (mvSimpleAltCovMatrix dX dY dZ ρ).PosDef := by
  rw [mvSimpleAltCovMatrix_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.fromBlocks_transpose]
  · let x : Fin dX → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
    let y : Fin dY → ℝ := fun j ↦ w (Sum.inl (Sum.inr j))
    let z : Fin dZ → ℝ := fun k ↦ w (Sum.inr k)
    have hw_split : w = Sum.elim (Sum.elim x y) z := by
      ext s; rcases s with (i | j) | k <;> rfl
    simp only [star_trivial]
    have hform : dotProduct w
        (Matrix.fromBlocks
          (Matrix.fromBlocks 1 (rectDiagMatrix dX dY ρ) (rectDiagMatrix dX dY ρ)ᵀ 1)
          0 0 (1 : Matrix (Fin dZ) (Fin dZ) ℝ) *ᵥ w) =
        (∑ i : Fin dX, x i ^ 2) + (∑ j : Fin dY, y j ^ 2) +
          2 * (∑ idx : Fin (min dX dY),
            ρ idx * x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ * y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩) +
          (∑ k : Fin dZ, z k ^ 2) := by
      rw [hw_split]
      simp only [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hxy1 : dotProduct x (rectDiagMatrix dX dY ρ *ᵥ y) =
          ∑ idx : Fin (min dX dY),
            ρ idx * x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ * y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩ := by
        simp only [dotProduct, Matrix.mulVec, rectDiagMatrix_apply]
        have hrow : ∀ i : Fin dX,
            x i * (∑ j : Fin dY,
              (if h : i.1 = j.1 then ρ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0) * y j) =
            if hi : i.1 < dY then
              ρ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ * x i * y ⟨i.1, hi⟩
            else 0 := by
          intro i
          split_ifs with hi
          · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
            · simp; ring
            · intro j _ hj
              have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
            have hne : i.1 ≠ j.1 := fun h ↦ hi (h ▸ j.2)
            simp [hne]
        simp_rw [hrow]
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin dX ↦ i.1 < dY)
          (Finset.subset_univ _)]
        · refine Finset.sum_bij
            (fun i hi ↦ ⟨i.1, Nat.lt_min.2 ⟨i.2, (Finset.mem_filter.1 hi).2⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min dX dY) → ℕ) h))
            (fun idx _ ↦ ⟨⟨idx.1, (Nat.lt_min.1 idx.2).1⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Nat.lt_min.1 idx.2).2⟩, Fin.ext rfl⟩)
            (fun i hi ↦ ?_)
          have hiY : i.1 < dY := (Finset.mem_filter.1 hi).2
          simp [hiY]
        · intro i _ hi
          have hiY : ¬ i.1 < dY := by simpa using hi
          simp [hiY]
      have hxy2 : dotProduct y ((rectDiagMatrix dX dY ρ)ᵀ *ᵥ x) =
          dotProduct x (rectDiagMatrix dX dY ρ *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hsqX : dotProduct x x = ∑ i : Fin dX, x i ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      have hsqY : dotProduct y y = ∑ j : Fin dY, y j ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      have hsqZ : dotProduct z z = ∑ k : Fin dZ, z k ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      have hsum_split :
          Sum.elim (Sum.elim x y) z ⬝ᵥ
            Sum.elim (Sum.elim (x + rectDiagMatrix dX dY ρ *ᵥ y)
              ((rectDiagMatrix dX dY ρ)ᵀ *ᵥ x + y)) z =
            x ⬝ᵥ (x + rectDiagMatrix dX dY ρ *ᵥ y) +
              y ⬝ᵥ ((rectDiagMatrix dX dY ρ)ᵀ *ᵥ x + y) + z ⬝ᵥ z := by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [hsum_split]
      simp only [dotProduct_add, hxy1, hxy2, hsqX, hsqY, hsqZ]
      ring
    rw [hform]
    let embX : Fin (min dX dY) ↪ Fin dX :=
      ⟨fun idx ↦ ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩,
        fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin dX → ℕ) h)⟩
    let embY : Fin (min dX dY) ↪ Fin dY :=
      ⟨fun idx ↦ ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩,
        fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin dY → ℕ) h)⟩
    have hsplitX : (∑ i : Fin dX, x i ^ 2) =
        (∑ idx : Fin (min dX dY), x (embX idx) ^ 2) +
          ∑ i ∈ Finset.univ \ Finset.univ.map embX, x i ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map embX)),
        Finset.sum_map, add_comm]
    have hsplitY : (∑ j : Fin dY, y j ^ 2) =
        (∑ idx : Fin (min dX dY), y (embY idx) ^ 2) +
          ∑ j ∈ Finset.univ \ Finset.univ.map embY, y j ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map embY)),
        Finset.sum_map, add_comm]
    rw [hsplitX, hsplitY]
    have hpair_pos : ∀ idx : Fin (min dX dY),
        (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2) ≤
          x (embX idx) ^ 2 + y (embY idx) ^ 2 + 2 * (ρ idx * x (embX idx) * y (embY idx)) := by
      intro idx
      have habs : -(|ρ idx| * (x (embX idx) ^ 2 + y (embY idx) ^ 2)) ≤
          2 * (ρ idx * x (embX idx) * y (embY idx)) := by
        have h1 : |2 * (ρ idx * x (embX idx) * y (embY idx))| ≤
            |ρ idx| * (x (embX idx) ^ 2 + y (embY idx) ^ 2) := by
          have h2xy : 2 * (|x (embX idx)| * |y (embY idx)|) ≤
              x (embX idx) ^ 2 + y (embY idx) ^ 2 := by
            have := sq_nonneg (|x (embX idx)| - |y (embY idx)|)
            nlinarith [sq_abs (x (embX idx)), sq_abs (y (embY idx))]
          calc |2 * (ρ idx * x (embX idx) * y (embY idx))|
              = |ρ idx| * (2 * (|x (embX idx)| * |y (embY idx)|)) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                ring
            _ ≤ |ρ idx| * (x (embX idx) ^ 2 + y (embY idx) ^ 2) :=
                mul_le_mul_of_nonneg_left h2xy (abs_nonneg _)
        exact neg_le_of_abs_le h1
      linarith
    have hsum_pair :
        (∑ idx : Fin (min dX dY), (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2)) ≤
          (∑ idx : Fin (min dX dY), x (embX idx) ^ 2) +
            (∑ idx : Fin (min dX dY), y (embY idx) ^ 2) +
            2 * ∑ idx : Fin (min dX dY), ρ idx * x (embX idx) * y (embY idx) := by
      calc (∑ idx : Fin (min dX dY), (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2))
          ≤ ∑ idx : Fin (min dX dY),
              (x (embX idx) ^ 2 + y (embY idx) ^ 2 +
                2 * (ρ idx * x (embX idx) * y (embY idx))) :=
            Finset.sum_le_sum fun idx _ ↦ hpair_pos idx
        _ = (∑ idx : Fin (min dX dY), x (embX idx) ^ 2) +
              (∑ idx : Fin (min dX dY), y (embY idx) ^ 2) +
              2 * ∑ idx : Fin (min dX dY), ρ idx * x (embX idx) * y (embY idx) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hremX0 : 0 ≤ ∑ i ∈ Finset.univ \ Finset.univ.map embX, x i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hremY0 : 0 ≤ ∑ j ∈ Finset.univ \ Finset.univ.map embY, y j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hZ0 : 0 ≤ ∑ k : Fin dZ, z k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpair0 : 0 ≤ ∑ idx : Fin (min dX dY),
        (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2) :=
      Finset.sum_nonneg fun idx _ ↦
        mul_nonneg (by linarith [hρ idx]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    by_contra hle
    push Not at hle
    have hsum_pair' :
        (∑ idx : Fin (min dX dY), (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2)) ≤
          (∑ idx : Fin (min dX dY), x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ ^ 2) +
            (∑ idx : Fin (min dX dY), y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩ ^ 2) +
            2 * ∑ idx : Fin (min dX dY),
              ρ idx * x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ * y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩ :=
      hsum_pair
    have hle' :
        (∑ idx : Fin (min dX dY), x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ ^ 2) +
          (∑ i ∈ Finset.univ \ Finset.univ.map embX, x i ^ 2) +
          ((∑ idx : Fin (min dX dY), y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩ ^ 2) +
            (∑ j ∈ Finset.univ \ Finset.univ.map embY, y j ^ 2)) +
          2 * (∑ idx : Fin (min dX dY),
            ρ idx * x ⟨idx.1, (Nat.lt_min.1 idx.2).1⟩ * y ⟨idx.1, (Nat.lt_min.1 idx.2).2⟩) +
          (∑ k : Fin dZ, z k ^ 2) ≤ 0 := hle
    have htot0 :
        (∑ idx : Fin (min dX dY), (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2)) +
          (∑ i ∈ Finset.univ \ Finset.univ.map embX, x i ^ 2) +
          (∑ j ∈ Finset.univ \ Finset.univ.map embY, y j ^ 2) +
          (∑ k : Fin dZ, z k ^ 2) ≤ 0 := by linarith
    have hp_eq : ∑ idx : Fin (min dX dY),
        (1 - |ρ idx|) * (x (embX idx) ^ 2 + y (embY idx) ^ 2) = 0 := by linarith
    have hrX_eq : ∑ i ∈ Finset.univ \ Finset.univ.map embX, x i ^ 2 = 0 := by linarith
    have hrY_eq : ∑ j ∈ Finset.univ \ Finset.univ.map embY, y j ^ 2 = 0 := by linarith
    have hZ_eq : ∑ k : Fin dZ, z k ^ 2 = 0 := by linarith
    have hp_all := (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦
      mul_nonneg (by linarith [hρ idx]) (add_nonneg (sq_nonneg _) (sq_nonneg _))).1 hp_eq
    have hrX_all := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hrX_eq
    have hrY_all := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hrY_eq
    have hZ_all := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hZ_eq
    apply hw
    rw [hw_split]
    ext s
    rcases s with (i | j) | k
    · by_cases hi : i.1 < min dX dY
      · have h0 := hp_all ⟨i.1, hi⟩ (Finset.mem_univ _)
        have hpos : 0 < 1 - |ρ ⟨i.1, hi⟩| := by linarith [hρ ⟨i.1, hi⟩]
        have hxy0 : x (embX ⟨i.1, hi⟩) ^ 2 + y (embY ⟨i.1, hi⟩) ^ 2 = 0 :=
          (mul_eq_zero.1 h0).resolve_left (ne_of_gt hpos)
        have hx0 : x i ^ 2 = 0 := by
          have : embX ⟨i.1, hi⟩ = i := Fin.ext rfl
          rw [this] at hxy0
          nlinarith [sq_nonneg (x i), sq_nonneg (y (embY ⟨i.1, hi⟩))]
        exact sq_eq_zero_iff.1 hx0
      · have hmem : i ∈ Finset.univ \ Finset.univ.map embX := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and]
          rintro ⟨idx, _, rfl⟩
          exact hi idx.2
        exact sq_eq_zero_iff.1 (hrX_all i hmem)
    · by_cases hj : j.1 < min dX dY
      · have h0 := hp_all ⟨j.1, hj⟩ (Finset.mem_univ _)
        have hpos : 0 < 1 - |ρ ⟨j.1, hj⟩| := by linarith [hρ ⟨j.1, hj⟩]
        have hxy0 : x (embX ⟨j.1, hj⟩) ^ 2 + y (embY ⟨j.1, hj⟩) ^ 2 = 0 :=
          (mul_eq_zero.1 h0).resolve_left (ne_of_gt hpos)
        have hy0 : y j ^ 2 = 0 := by
          have : embY ⟨j.1, hj⟩ = j := Fin.ext rfl
          rw [this] at hxy0
          nlinarith [sq_nonneg (x (embX ⟨j.1, hj⟩)), sq_nonneg (y j)]
        exact sq_eq_zero_iff.1 hy0
      · have hmem : j ∈ Finset.univ \ Finset.univ.map embY := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and]
          rintro ⟨idx, _, rfl⟩
          exact hj idx.2
        exact sq_eq_zero_iff.1 (hrY_all j hmem)
    · exact sq_eq_zero_iff.1 (hZ_all k (Finset.mem_univ k))

/-- When $\rho = 0$, `mvSimpleAltLaw dX dY dZ 0` has mutually independent coordinates and therefore
satisfies `IsCondIndepLaw`. -/
theorem isCondIndepLaw_mvSimpleAltLaw_zero (dX dY dZ : ℕ) :
    IsCondIndepLaw (mvSimpleAltLaw dX dY dZ 0) := by
  have hcov : mvSimpleAltCovMatrix dX dY dZ 0 = 1 := by
    have hrect : rectDiagMatrix dX dY 0 = 0 := by ext i j; simp
    rw [mvSimpleAltCovMatrix_eq, hrect, Matrix.transpose_zero]
    ext a b
    rcases a with (i₁ | j₁) | k₁ <;> rcases b with (i₂ | j₂) | k₂ <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [mvSimpleAltLaw_eq, hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (equivMVObs dX dY dZ).continuous.measurable
      (PiLp.continuous_toLp 2 _).measurable]
  let μAll := Measure.pi fun _ : MVJointIdx dX dY dZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let μX : Measure (EuclideanSpace ℝ (Fin dX)) :=
    (Measure.pi fun _ : Fin dX ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (WithLp.toLp 2)
  let μY : Measure (EuclideanSpace ℝ (Fin dY)) :=
    (Measure.pi fun _ : Fin dY ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (WithLp.toLp 2)
  let μZ : Measure (EuclideanSpace ℝ (Fin dZ)) :=
    (Measure.pi fun _ : Fin dZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (WithLp.toLp 2)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable).2
      inferInstance
  have : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable).2
      inferInstance
  have : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable).2
      inferInstance
  suffices hprod :
      μAll.map ((equivMVObs dX dY dZ) ∘ WithLp.toLp 2) = μX.prod (μY.prod μZ) by
    change IsCondIndepLaw (μAll.map ((equivMVObs dX dY dZ) ∘ WithLp.toLp 2))
    rw [hprod]
    exact isCondIndepLaw_of_indep_prod μX μY μZ
  have hiid : iIndepFun (fun s (ξ : MVJointIdx dX dY dZ → ℝ) ↦ ξ s) μAll :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let fX : (MVJointIdx dX dY dZ → ℝ) → EuclideanSpace ℝ (Fin dX) :=
    fun ξ ↦ WithLp.toLp 2 fun i ↦ ξ (Sum.inl (Sum.inl i))
  let fY : (MVJointIdx dX dY dZ → ℝ) → EuclideanSpace ℝ (Fin dY) :=
    fun ξ ↦ WithLp.toLp 2 fun j ↦ ξ (Sum.inl (Sum.inr j))
  let fZ : (MVJointIdx dX dY dZ → ℝ) → EuclideanSpace ℝ (Fin dZ) :=
    fun ξ ↦ WithLp.toLp 2 fun k ↦ ξ (Sum.inr k)
  have hfX_meas : Measurable fX :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hfY_meas : Measurable fY :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hfZ_meas : Measurable fZ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hlawX : μAll.map fX = μX := by
    let pX : (MVJointIdx dX dY dZ → ℝ) → (Fin dX → ℝ) := fun ξ i ↦ ξ (Sum.inl (Sum.inl i))
    have hpX : Measurable pX := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have h1 : μAll.map pX = Measure.pi fun _ : Fin dX ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
      symm; apply Measure.pi_eq; intro s hs
      rw [Measure.map_apply hpX (MeasurableSet.univ_pi hs)]
      have hpre : pX ⁻¹' Set.univ.pi s =
          Set.univ.pi (Sum.elim (Sum.elim s (fun _ : Fin dY ↦ Set.univ))
            (fun _ : Fin dZ ↦ Set.univ)) := by
        ext ξ; simp [pX]
      rw [hpre, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]; simp
    dsimp only [μX, fX]
    rw [← h1, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hpX]
    rfl
  have hlawY : μAll.map fY = μY := by
    let pY : (MVJointIdx dX dY dZ → ℝ) → (Fin dY → ℝ) := fun ξ j ↦ ξ (Sum.inl (Sum.inr j))
    have hpY : Measurable pY := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have h1 : μAll.map pY = Measure.pi fun _ : Fin dY ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
      symm; apply Measure.pi_eq; intro s hs
      rw [Measure.map_apply hpY (MeasurableSet.univ_pi hs)]
      have hpre : pY ⁻¹' Set.univ.pi s =
          Set.univ.pi (Sum.elim (Sum.elim (fun _ : Fin dX ↦ Set.univ) s)
            (fun _ : Fin dZ ↦ Set.univ)) := by
        ext ξ; simp [pY]
      rw [hpre, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]; simp
    dsimp only [μY, fY]
    rw [← h1, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hpY]
    rfl
  have hlawZ : μAll.map fZ = μZ := by
    let pZ : (MVJointIdx dX dY dZ → ℝ) → (Fin dZ → ℝ) := fun ξ k ↦ ξ (Sum.inr k)
    have hpZ : Measurable pZ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have h1 : μAll.map pZ = Measure.pi fun _ : Fin dZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
      symm; apply Measure.pi_eq; intro s hs
      rw [Measure.map_apply hpZ (MeasurableSet.univ_pi hs)]
      have hpre : pZ ⁻¹' Set.univ.pi s =
          Set.univ.pi (Sum.elim (fun _ : Fin dX ⊕ Fin dY ↦ Set.univ) s) := by
        ext ξ; simp [pZ]
      rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]; simp
    dsimp only [μZ, fZ]
    rw [← h1, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hpZ]
    rfl
  let SX : Finset (MVJointIdx dX dY dZ) := Finset.univ.image (Sum.inl ∘ Sum.inl)
  let SY : Finset (MVJointIdx dX dY dZ) := Finset.univ.image (Sum.inl ∘ Sum.inr)
  let SZ : Finset (MVJointIdx dX dY dZ) := Finset.univ.image Sum.inr
  have hindYZ : IndepFun fY fZ μAll := by
    let φY : (SY → ℝ) → EuclideanSpace ℝ (Fin dY) :=
      fun g ↦ WithLp.toLp 2 fun j ↦ g ⟨Sum.inl (Sum.inr j), by simp [SY]⟩
    let φZ : (SZ → ℝ) → EuclideanSpace ℝ (Fin dZ) :=
      fun h ↦ WithLp.toLp 2 fun k ↦ h ⟨Sum.inr k, by simp [SZ]⟩
    have hdisj : Disjoint SY SZ := by
      rw [Finset.disjoint_left]; simp [SY, SZ]
    have hφY : Measurable φY :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    have hφZ : Measurable φZ :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact (hiid.indepFun_finset SY SZ hdisj fun s ↦ measurable_pi_apply s).comp hφY hφZ
  have hindX_YZ : IndepFun fX (fun ξ ↦ (fY ξ, fZ ξ)) μAll := by
    let φX : (SX → ℝ) → EuclideanSpace ℝ (Fin dX) :=
      fun f ↦ WithLp.toLp 2 fun i ↦ f ⟨Sum.inl (Sum.inl i), by simp [SX]⟩
    let φYZ : (↥(SY ∪ SZ) → ℝ) → EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ) :=
      fun g ↦ (WithLp.toLp 2 fun j ↦ g ⟨Sum.inl (Sum.inr j), by simp [SY]⟩,
        WithLp.toLp 2 fun k ↦ g ⟨Sum.inr k, by simp [SZ]⟩)
    have hdisj : Disjoint SX (SY ∪ SZ) := by
      rw [Finset.disjoint_left]; simp [SX, SY, SZ]
    have hφX : Measurable φX :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    have hφYZ : Measurable φYZ :=
      ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)).prodMk
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
    exact (hiid.indepFun_finset SX (SY ∪ SZ) hdisj fun s ↦ measurable_pi_apply s).comp hφX hφYZ
  have hmapYZ := (indepFun_iff_map_prod_eq_prod_map_map hfY_meas.aemeasurable
    hfZ_meas.aemeasurable).1 hindYZ
  rw [hlawY, hlawZ] at hmapYZ
  have hmapXYZ := (indepFun_iff_map_prod_eq_prod_map_map hfX_meas.aemeasurable
    (hfY_meas.aemeasurable.prodMk hfZ_meas.aemeasurable)).1 hindX_YZ
  rw [hlawX, hmapYZ] at hmapXYZ
  exact hmapXYZ



section SingleBlockHelpers

/-- Rotated single-block reference Gaussian law $\mathcal{N}(0, 1+\rho) \otimes
\mathcal{N}(0, 1-\rho) \otimes \mathcal{N}(0, I_d)$ for Theorem 7 (`article.tex:2174`). -/
noncomputable def blockRotLaw (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Measure (ℝ × ℝ × (Fin d → ℝ)) :=
  (gaussianReal 0 (NNReal.mk (1 + ρ) (by linarith))).prod
    ((gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)))

theorem blockRotLaw_eq (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    blockRotLaw d ρ hρ0 hρ1 =
      (gaussianReal 0 (NNReal.mk (1 + ρ) (by linarith))).prod
        ((gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
          (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
  rfl

instance instIsProbBlockRotLaw (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (blockRotLaw d ρ hρ0 hρ1) := by
  rw [blockRotLaw_eq]; infer_instance

/-- Uncoupled single-block generating Gaussian law $\mathcal{N}(0, 1-\rho) \otimes
\mathcal{N}(0, 1-\rho) \otimes \mathcal{N}(0, I_d)$ for Theorem 7 (`article.tex:2176`). -/
noncomputable def blockGenLaw (d : ℕ) (ρ : ℝ) (hρ1 : ρ < 1) :
    Measure (ℝ × ℝ × (Fin d → ℝ)) :=
  (gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
    ((gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)))

theorem blockGenLaw_eq (d : ℕ) (ρ : ℝ) (hρ1 : ρ < 1) :
    blockGenLaw d ρ hρ1 =
      (gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
        ((gaussianReal 0 (NNReal.mk (1 - ρ) (by linarith))).prod
          (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
  rfl

instance instIsProbBlockGenLaw (d : ℕ) (ρ : ℝ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (blockGenLaw d ρ hρ1) := by
  rw [blockGenLaw_eq]; infer_instance

/-- Hypercube-signed linear predictor $\sqrt{\rho / d} \sum_{j=1}^d \sigma_j z_j$ on a single block
in Theorem 7 (`article.tex:2169`). -/
noncomputable def blockMean (d : ℕ) (ρ : ℝ) (σ : Fin d → Bool) (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (ρ / (d : ℝ)) * ∑ j : Fin d, (if σ j then (1 : ℝ) else -1) * z j

/-- Single-block Gaussian density ratio between the $\sigma$-shifted component and `blockRotLaw`
(`article.tex:2182`). -/
noncomputable def blockRatio (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (σ : Fin d → Bool) (u : ℝ × ℝ × (Fin d → ℝ)) : ℝ :=
  gaussianPDFReal (Real.sqrt 2 * blockMean d ρ σ u.2.2) (NNReal.mk (1 - ρ) (by linarith)) u.1 /
    gaussianPDFReal 0 (NNReal.mk (1 + ρ) (by linarith)) u.1

/-- Affine map pushing `blockGenLaw` forward to the $\sigma$-component in rotated coordinates. -/
noncomputable def blockGenMap (d : ℕ) (ρ : ℝ) (σ : Fin d → Bool)
    (e : ℝ × ℝ × (Fin d → ℝ)) : ℝ × ℝ × (Fin d → ℝ) :=
  (Real.sqrt 2 * blockMean d ρ σ e.2.2 + e.1, e.2.1, e.2.2)

/-- Orthogonal $45^\circ$ rotation equivalence on $(X, Y)$ paired with `WithLp.toLp 2` on $Z$. -/
noncomputable def blockRotEquiv (d : ℕ) :
    (ℝ × ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun w :=
    ((w.1 + w.2.1) / Real.sqrt 2, (w.1 - w.2.1) / Real.sqrt 2, WithLp.toLp 2 w.2.2)
  invFun p :=
    ((p.1 + p.2.1) / Real.sqrt 2, (p.1 - p.2.1) / Real.sqrt 2, WithLp.ofLp p.2.2)
  left_inv := fun ⟨u₁, u₂, z⟩ ↦ by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      (dsimp only; field_simp [h2ne]; rw [hsq2]; ring)
  right_inv := fun ⟨x, y, z⟩ ↦ by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      (dsimp only; field_simp [h2ne]; rw [hsq2]; ring)
  measurable_toFun :=
    Measurable.prodMk ((measurable_fst.add (measurable_fst.comp measurable_snd)).div_const _)
      (Measurable.prodMk ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const _)
        ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_snd.comp measurable_snd)))
  measurable_invFun :=
    Measurable.prodMk ((measurable_fst.add (measurable_fst.comp measurable_snd)).div_const _)
      (Measurable.prodMk ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const _)
        ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_snd.comp measurable_snd)))

theorem blockRatio_nonneg (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (σ : Fin d → Bool) (u : ℝ × ℝ × (Fin d → ℝ)) :
    0 ≤ blockRatio d ρ hρ0 hρ1 σ u :=
  div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

theorem measurable_blockRatio (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (σ : Fin d → Bool) :
    Measurable (blockRatio d ρ hρ0 hρ1 σ) := by
  unfold blockRatio blockMean gaussianPDFReal; fun_prop

theorem measurable_blockGenMap (d : ℕ) (ρ : ℝ) (σ : Fin d → Bool) :
    Measurable (blockGenMap d ρ σ) := by
  unfold blockGenMap blockMean; fun_prop

theorem blockRotLaw_withDensity_eq_map_gen (d : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (σ : Fin d → Bool) :
    (blockRotLaw d ρ hρ0 hρ1).withDensity
        (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ u)) =
      (blockGenLaw d ρ hρ1).map (blockGenMap d ρ σ) := by
  let vPlus : ℝ≥0 := NNReal.mk (1 + ρ) (by linarith)
  let vMinus : ℝ≥0 := NNReal.mk (1 - ρ) (by linarith)
  have hvPlus_ne : vPlus ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; change 1 + ρ = 0 at this; linarith
  have hvMinus_ne : vMinus ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; change 1 - ρ = 0 at this; linarith
  let μZ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hProt_prob : IsProbabilityMeasure
      ((blockRotLaw d ρ hρ0 hρ1).withDensity
        (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ u))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, blockRotLaw_eq]
    rw [MeasureTheory.lintegral_prod_symm _
      (measurable_blockRatio d ρ hρ0 hρ1 σ).ennreal_ofReal.aemeasurable]
    have h1 : ∀ p : ℝ × (Fin d → ℝ),
        ∫⁻ u, ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ (u, p)) ∂gaussianReal 0 vPlus = 1 := by
      intro p
      have hpos : ∀ u, 0 < gaussianPDFReal 0 vPlus u := fun u ↦ by
        have hv_pos : (0 : ℝ) < (vPlus : ℝ) := by change 0 < 1 + ρ; linarith
        simp only [gaussianPDFReal]; positivity
      have hwd : gaussianReal 0 vPlus =
          volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) := by
        ext s hs; rw [gaussianReal_apply 0 hvPlus_ne s, withDensity_apply _ hs]; rfl
      rw [hwd, lintegral_withDensity_eq_lintegral_mul _
        (by dsimp [gaussianPDFReal]; fun_prop)
        (by dsimp [blockRatio, blockMean, gaussianPDFReal]; fun_prop)]
      have hcancel : ((fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) *
          (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ (u, p)))) =
          fun u ↦ ENNReal.ofReal
            (gaussianPDFReal (Real.sqrt 2 * blockMean d ρ σ p.2) vMinus u) := by
        ext u
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (le_of_lt (hpos u))]
        dsimp [blockRatio]
        rw [mul_div_cancel₀ _ (ne_of_gt (hpos u))]
      rw [hcancel]
      have hint_pdf :
          Integrable (gaussianPDFReal (Real.sqrt 2 * blockMean d ρ σ p.2) vMinus) volume :=
        integrable_gaussianPDFReal _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf
        (Eventually.of_forall fun u ↦ gaussianPDFReal_nonneg _ _ u),
        integral_gaussianPDFReal_eq_one _ hvMinus_ne, ENNReal.ofReal_one]
    rw [MeasureTheory.lintegral_congr h1, MeasureTheory.lintegral_const, measure_univ, mul_one]
  have : IsProbabilityMeasure ((blockGenLaw d ρ hρ1).map (blockGenMap d ρ σ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_blockGenMap d ρ σ).aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro A BC hA hBC
  revert A hA
  suffices h3 : ∀ (A : Set ℝ) (B : Set ℝ) (C : Set (Fin d → ℝ)),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      (blockRotLaw d ρ hρ0 hρ1).withDensity
        (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ u)) (A ×ˢ (B ×ˢ C)) =
      ((blockGenLaw d ρ hρ1).map (blockGenMap d ρ σ)) (A ×ˢ (B ×ˢ C)) by
    intro A hA
    let μ₁ : Measure (ℝ × (Fin d → ℝ)) :=
      ((blockRotLaw d ρ hρ0 hρ1).withDensity
        (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ u))).restrict
        (A ×ˢ Set.univ) |>.map Prod.snd
    let μ₂ : Measure (ℝ × (Fin d → ℝ)) :=
      ((blockGenLaw d ρ hρ1).map (blockGenMap d ρ σ)).restrict (A ×ˢ Set.univ) |>.map Prod.snd
    have hμ_eq : μ₁ = μ₂ := by
      have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
      apply Measure.ext_prod
      intro B C hB hC
      simp only [μ₁, μ₂, Measure.map_apply measurable_snd (hB.prod hC),
        Measure.restrict_apply (measurable_snd (hB.prod hC))]
      have hpre : Prod.snd ⁻¹' (B ×ˢ C) ∩ (A ×ˢ (Set.univ : Set (ℝ × (Fin d → ℝ)))) =
          A ×ˢ (B ×ˢ C) := by ext ⟨u, v, z⟩; simp [and_comm]
      rw [hpre, h3 A B C hA hB hC]
    have hval := congrArg (fun ν : Measure (ℝ × (Fin d → ℝ)) ↦ ν BC) hμ_eq
    simp only [μ₁, μ₂, Measure.map_apply measurable_snd hBC,
      Measure.restrict_apply (measurable_snd hBC)] at hval
    have hpre : Prod.snd ⁻¹' BC ∩ (A ×ˢ (Set.univ : Set (ℝ × (Fin d → ℝ)))) = A ×ˢ BC := by
      ext ⟨u, p⟩; simp [and_comm]
    rwa [hpre] at hval
  intro A B C hA hB hC
  rw [withDensity_apply _ (hA.prod (hB.prod hC)),
    Measure.map_apply (measurable_blockGenMap d ρ σ) (hA.prod (hB.prod hC))]
  have hkern_meas : Measurable fun q : ℝ × (Fin d → ℝ) ↦
      gaussianReal (Real.sqrt 2 * blockMean d ρ σ q.2) vMinus A := by
    have hm_meas : Measurable fun q : ℝ × (Fin d → ℝ) ↦ Real.sqrt 2 * blockMean d ρ σ q.2 := by
      dsimp [blockMean]; fun_prop
    have hkern : Measurable fun μ : ℝ ↦ gaussianReal μ vMinus A := by
      have heq : (fun μ : ℝ ↦ gaussianReal μ vMinus A) =
          fun μ ↦ ∫⁻ y, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + y) ∂gaussianReal 0 vMinus := by
        ext μ
        have hs : gaussianReal μ vMinus = (gaussianReal 0 vMinus).map (μ + ·) := by
          rw [gaussianReal_map_const_add, zero_add]
        rw [hs, Measure.map_apply (measurable_const_add μ) hA,
          ← lintegral_indicator_one (measurable_const_add μ hA)]
        rfl
      rw [heq]
      exact Measurable.lintegral_prod_right'
        ((measurable_const.indicator hA).comp (measurable_fst.add measurable_snd))
    exact hkern.comp hm_meas
  have hLHS : ∫⁻ w in A ×ˢ (B ×ˢ C),
      ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ w) ∂blockRotLaw d ρ hρ0 hρ1 =
      (gaussianReal 0 vMinus B) *
        ∫⁻ z in C, (gaussianReal (Real.sqrt 2 * blockMean d ρ σ z) vMinus A) ∂μZ := by
    rw [← lintegral_indicator (hA.prod (hB.prod hC)), blockRotLaw_eq]
    rw [MeasureTheory.lintegral_prod_symm _
      ((measurable_blockRatio d ρ hρ0 hρ1 σ).ennreal_ofReal.indicator
        (hA.prod (hB.prod hC))).aemeasurable]
    have h1 : ∀ p : ℝ × (Fin d → ℝ),
        ∫⁻ u, (A ×ˢ (B ×ˢ C)).indicator
            (fun w ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ w)) (u, p) ∂gaussianReal 0 vPlus =
          (B ×ˢ C).indicator
            (fun q : ℝ × (Fin d → ℝ) ↦
              gaussianReal (Real.sqrt 2 * blockMean d ρ σ q.2) vMinus A) p := by
      intro ⟨u₂, z⟩
      by_cases hp : (u₂, z) ∈ B ×ˢ C
      · simp only [hp, Set.indicator_of_mem]
        have hindA : (fun u ↦ (A ×ˢ (B ×ˢ C)).indicator
            (fun w ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ w)) (u, u₂, z)) =
            A.indicator (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ (u, u₂, z))) := by
          ext u; by_cases hu : u ∈ A <;> simp [hu, hp.1, hp.2]
        rw [hindA, lintegral_indicator hA]
        have hpos : ∀ u, 0 < gaussianPDFReal 0 vPlus u := fun u ↦ by
          have hv_pos : (0 : ℝ) < (vPlus : ℝ) := by change 0 < 1 + ρ; linarith
          simp only [gaussianPDFReal]; positivity
        have hwd : gaussianReal 0 vPlus =
            volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) := by
          ext s hs; rw [gaussianReal_apply 0 hvPlus_ne s, withDensity_apply _ hs]; rfl
        rw [hwd, MeasureTheory.restrict_withDensity hA,
          lintegral_withDensity_eq_lintegral_mul _
            (by dsimp [gaussianPDFReal]; fun_prop)
            (by dsimp [blockRatio, blockMean, gaussianPDFReal]; fun_prop)]
        have hcancel : ((fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) *
            (fun u ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ (u, u₂, z)))) =
            fun u ↦ ENNReal.ofReal
              (gaussianPDFReal (Real.sqrt 2 * blockMean d ρ σ z) vMinus u) := by
          ext u
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (le_of_lt (hpos u))]
          dsimp [blockRatio]
          rw [mul_div_cancel₀ _ (ne_of_gt (hpos u))]
        rw [hcancel, gaussianReal_apply _ hvMinus_ne A]; rfl
      · have h0 : (fun u ↦ (A ×ˢ (B ×ˢ C)).indicator
            (fun w ↦ ENNReal.ofReal (blockRatio d ρ hρ0 hρ1 σ w)) (u, u₂, z)) = 0 := by
          ext u; simp [Set.indicator_of_notMem (show (u, u₂, z) ∉ A ×ˢ (B ×ˢ C) by
            intro h; exact hp h.2)]
        rw [h0, lintegral_zero_fun, Set.indicator_of_notMem hp]
    rw [MeasureTheory.lintegral_congr h1]
    rw [MeasureTheory.lintegral_prod _ (hkern_meas.indicator (hB.prod hC)).aemeasurable]
    have hsplitBC : ∀ u₂ : ℝ,
        ∫⁻ z, (B ×ˢ C).indicator
          (fun q : ℝ × (Fin d → ℝ) ↦
            gaussianReal (Real.sqrt 2 * blockMean d ρ σ q.2) vMinus A) (u₂, z) ∂μZ =
          B.indicator
            (fun _ ↦ ∫⁻ z in C,
              gaussianReal (Real.sqrt 2 * blockMean d ρ σ z) vMinus A ∂μZ) u₂ := by
      intro u₂
      by_cases hu₂ : u₂ ∈ B
      · simp only [hu₂, Set.indicator_of_mem, ← lintegral_indicator hC]
        refine lintegral_congr fun z ↦ by by_cases hz : z ∈ C <;> simp [hu₂, hz]
      · simp [hu₂]
    rw [MeasureTheory.lintegral_congr hsplitBC, lintegral_indicator hB,
      MeasureTheory.lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [hLHS, ← lintegral_indicator_one ((measurable_blockGenMap d ρ σ) (hA.prod (hB.prod hC))),
    blockGenLaw_eq]
  rw [MeasureTheory.lintegral_prod_symm
    ((blockGenMap d ρ σ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator 1)
    (measurable_one.indicator
      ((measurable_blockGenMap d ρ σ) (hA.prod (hB.prod hC)))).aemeasurable]
  have hRHS1 : ∀ p : ℝ × (Fin d → ℝ),
      ∫⁻ e₁, (blockGenMap d ρ σ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator 1 (e₁, p)
        ∂gaussianReal 0 vMinus =
        (B ×ˢ C).indicator
          (fun q : ℝ × (Fin d → ℝ) ↦
            gaussianReal (Real.sqrt 2 * blockMean d ρ σ q.2) vMinus A) p := by
    intro ⟨u₂, z⟩
    by_cases hp : (u₂, z) ∈ B ×ˢ C
    · simp only [hp, Set.indicator_of_mem]
      have hshift_eq : gaussianReal (Real.sqrt 2 * blockMean d ρ σ z) vMinus A =
          (gaussianReal 0 vMinus).map (Real.sqrt 2 * blockMean d ρ σ z + ·) A := by
        rw [gaussianReal_map_const_add, zero_add]
      rw [hshift_eq, Measure.map_apply (measurable_const_add _) hA,
        ← lintegral_indicator_one (measurable_const_add _ hA)]
      refine lintegral_congr fun e₁ ↦ ?_
      by_cases h1 : Real.sqrt 2 * blockMean d ρ σ z + e₁ ∈ A <;>
        simp [blockGenMap, hp.1, hp.2, h1]
    · have h0 : (fun e₁ ↦ (blockGenMap d ρ σ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator
          (1 : ℝ × ℝ × (Fin d → ℝ) → ℝ≥0∞) (e₁, u₂, z)) = 0 := by
        ext e₁
        have hnot : (e₁, u₂, z) ∉ blockGenMap d ρ σ ⁻¹' (A ×ˢ (B ×ˢ C)) := by
          intro h; exact hp h.2
        simp [Set.indicator_of_notMem hnot]
      rw [h0, lintegral_zero_fun, Set.indicator_of_notMem hp]
  rw [MeasureTheory.lintegral_congr hRHS1]
  rw [MeasureTheory.lintegral_prod _ (hkern_meas.indicator (hB.prod hC)).aemeasurable]
  have hsplitBC : ∀ u₂ : ℝ,
      ∫⁻ z, (B ×ˢ C).indicator
        (fun q : ℝ × (Fin d → ℝ) ↦
          gaussianReal (Real.sqrt 2 * blockMean d ρ σ q.2) vMinus A) (u₂, z) ∂μZ =
        B.indicator
          (fun _ ↦ ∫⁻ z in C,
            gaussianReal (Real.sqrt 2 * blockMean d ρ σ z) vMinus A ∂μZ) u₂ := by
    intro u₂
    by_cases hu₂ : u₂ ∈ B
    · simp only [hu₂, Set.indicator_of_mem, ← lintegral_indicator hC]
      refine lintegral_congr fun z ↦ by by_cases hz : z ∈ C <;> simp [hu₂, hz]
    · simp [hu₂]
  rw [MeasureTheory.lintegral_congr hsplitBC, lintegral_indicator hB,
    MeasureTheory.lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Single-block 1D mixture second moment over `n` i.i.d. samples equals
`simpleGaussianChiSqPlusOne n d ρ` for all $0 \le \rho < 1$ and $d \ge 1$. -/
theorem block_mixture_sq_integral (n : ℕ) {d : ℕ} (hd : 0 < d)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let f1 : (Fin n → ℝ × ℝ × (Fin d → ℝ)) → ℝ :=
      fun u ↦ ((2 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool, ∏ t : Fin n, blockRatio d ρ hρ0 hρ1 σ (u t)
    Integrable (fun u ↦ f1 u ^ 2) (iidSampleLaw n (blockRotLaw d ρ hρ0 hρ1)) ∧
      ∫ u, f1 u ^ 2 ∂(iidSampleLaw n (blockRotLaw d ρ hρ0 hρ1)) =
        simpleGaussianChiSqPlusOne n d ρ := by
  intro f1
  let Q1_n := iidSampleLaw n (blockRotLaw d ρ hρ0 hρ1)
  have hf_sq_exp : ∀ u : Fin n → ℝ × ℝ × (Fin d → ℝ),
      f1 u ^ 2 = ((2 : ℝ) ^ d)⁻¹ ^ 2 *
        ∑ σ : Fin d → Bool, ∑ σ' : Fin d → Bool,
          ∏ t : Fin n, (blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t)) := by
    intro u
    dsimp only [f1]
    rw [mul_pow, sq (∑ σ : Fin d → Bool, _), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hpair_int : ∀ σ σ' : Fin d → Bool,
      Integrable (fun u : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦
        ∏ t : Fin n, (blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t))) Q1_n := by
    intro σ σ'
    have h1 := (single_block_rotated_ratio_integral hd hρ0 hρ1 σ σ').1
    have hm : Measurable fun u : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦
        ∏ t : Fin n, (blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t)) :=
      Finset.measurable_prod _ fun t _ ↦
        ((measurable_blockRatio d ρ hρ0 hρ1 σ).mul
          (measurable_blockRatio d ρ hρ0 hρ1 σ')).comp (measurable_pi_apply t)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : ∀ u : Fin n → ℝ × ℝ × (Fin d → ℝ),
        ‖∏ t : Fin n, (blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t))‖ₑ =
          ∏ t : Fin n, ‖blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t)‖ₑ :=
      fun u ↦ by
        have hnn : ∀ t : Fin n,
            0 ≤ blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t) := fun t ↦
          mul_nonneg (blockRatio_nonneg d ρ hρ0 hρ1 σ (u t))
            (blockRatio_nonneg d ρ hρ0 hρ1 σ' (u t))
        rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun t _ ↦ hnn t),
          ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hnn t]
        exact Finset.prod_congr rfl fun t _ ↦ (Real.eNorm_eq_ofReal (hnn t)).symm
    simp_rw [henorm]
    dsimp only [Q1_n]
    have hrprod_meas :
        Measurable fun w ↦ ‖blockRatio d ρ hρ0 hρ1 σ w * blockRatio d ρ hρ0 hρ1 σ' w‖ₑ :=
      ((measurable_blockRatio d ρ hρ0 hρ1 σ).mul (measurable_blockRatio d ρ hρ0 hρ1 σ')).eNorm
    rw [iidSampleLaw_eq_pi, TauCeti.lintegral_fintype_prod_eq_prod _
      (f := fun (_ : Fin n) w ↦ ‖blockRatio d ρ hρ0 hρ1 σ w * blockRatio d ρ hρ0 hρ1 σ' w‖ₑ)
      (fun _ ↦ hrprod_meas)]
    exact ENNReal.prod_lt_top fun _ _ ↦ h1.2
  have hf2_int : Integrable (fun u ↦ f1 u ^ 2) Q1_n := by
    simp_rw [hf_sq_exp]
    exact (integrable_finsetSum _ fun σ _ ↦
      integrable_finsetSum _ fun σ' _ ↦ hpair_int σ σ').const_mul _
  refine ⟨hf2_int, ?_⟩
  simp_rw [hf_sq_exp]
  rw [integral_const_mul,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun σ' _ ↦ hpair_int σ σ']
  have hsum_inner : ∀ σ : Fin d → Bool,
      ∫ u, (∑ σ' : Fin d → Bool,
          ∏ t : Fin n, (blockRatio d ρ hρ0 hρ1 σ (u t) * blockRatio d ρ hρ0 hρ1 σ' (u t))) ∂Q1_n =
        ∑ σ' : Fin d → Bool,
          ((1 + ρ) / (1 + (3 - 4 *
            ((Finset.univ.filter fun j : Fin d ↦ σ j = σ' j).card : ℝ) / (d : ℝ)) * ρ)) ^ n := by
    intro σ
    rw [integral_finsetSum _ fun σ' _ ↦ hpair_int σ σ']
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    dsimp only [Q1_n]
    rw [iidSampleLaw_eq_pi,
      MeasureTheory.integral_fintype_prod_eq_pow
        (fun w ↦ blockRatio d ρ hρ0 hρ1 σ w * blockRatio d ρ hρ0 hρ1 σ' w),
      Fintype.card_fin]
    exact congrArg (· ^ n) (single_block_rotated_ratio_integral hd hρ0 hρ1 σ σ').2
  simp_rw [hsum_inner]
  let F : ℕ → ℝ := fun k ↦ ((1 + ρ) / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ)) ^ n
  change ((2 : ℝ) ^ d)⁻¹ ^ 2 *
      (∑ σ : Fin d → Bool, ∑ σ' : Fin d → Bool,
        F (Finset.univ.filter fun j : Fin d ↦ σ j = σ' j).card) =
    simpleGaussianChiSqPlusOne n d ρ
  rw [sum_hypercube_pairs_hamming d F, simpleGaussianChiSqPlusOne_eq]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  simp only [F, div_pow]
  calc ((2 : ℝ) ^ d)⁻¹ ^ 2 * ((2 : ℝ) ^ d *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) * ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n))
      = ((2 : ℝ) ^ d)⁻¹ *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) * ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) := by
          generalize ∑ k ∈ Finset.range (d + 1),
            (Nat.choose d k : ℝ) *
              ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) = S
          field_simp [h2ne]
    _ = (1 + ρ) ^ n *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) /
            ((2 : ℝ) ^ d * (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          generalize (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n = Dk
          simp only [div_eq_mul_inv, mul_inv]
          ring

end SingleBlockHelpers

@[simp]
theorem blockMean_apply (d : ℕ) (ρ : ℝ) (σ : Fin d → Bool) (z : Fin d → ℝ) :
    blockMean d ρ σ z =
      Real.sqrt (ρ / (d : ℝ)) * ∑ j : Fin d, (if σ j then (1 : ℝ) else -1) * z j := by
  rfl

@[simp]
theorem blockGenMap_apply (d : ℕ) (ρ : ℝ) (σ : Fin d → Bool) (e : ℝ × ℝ × (Fin d → ℝ)) :
    blockGenMap d ρ σ e = (Real.sqrt 2 * blockMean d ρ σ e.2.2 + e.1, e.2.1, e.2.2) := by
  rfl

@[simp]
theorem blockRotEquiv_apply (d : ℕ) (w : ℝ × ℝ × (Fin d → ℝ)) :
    blockRotEquiv d w =
      ((w.1 + w.2.1) / Real.sqrt 2, (w.1 - w.2.1) / Real.sqrt 2, WithLp.toLp 2 w.2.2) := by
  rfl

/-- Single-block Cholesky-like factor of `simpleAltCovMatrix d ρ`. -/
noncomputable def blockAltFactor (d : ℕ) (ρ : ℝ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![Real.sqrt ((1 + ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
      ![Real.sqrt ((1 + ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
    0 0 (1 : Matrix (Fin d) (Fin d) ℝ)

theorem blockAltFactor_eq (d : ℕ) (ρ : ℝ) :
    blockAltFactor d ρ =
      Matrix.fromBlocks
        (Matrix.of ![![Real.sqrt ((1 + ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
          ![Real.sqrt ((1 + ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
        0 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

theorem blockAltFactor_mul_transpose (d : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    blockAltFactor d ρ * (blockAltFactor d ρ)ᵀ = simpleAltCovMatrix d ρ := by
  rw [blockAltFactor_eq, simpleAltCovMatrix_eq]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one]
  congr 1
  have hdiag : Real.sqrt (1 + ρ) / Real.sqrt 2 * (Real.sqrt (1 + ρ) / Real.sqrt 2) +
      Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) = 1 := by
    rw [div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 + ρ),
      Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hoff : Real.sqrt (1 + ρ) / Real.sqrt 2 * (Real.sqrt (1 + ρ) / Real.sqrt 2) +
      -(Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2)) = ρ := by
    rw [div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 + ρ),
      Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  ext a b; fin_cases a <;> fin_cases b
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag

/-- Single-block rotated-generative factor of the planted Rademacher null covariance. -/
noncomputable def blockNullRotFactor (d : ℕ) (ρ : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![Real.sqrt ((1 - ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
      ![Real.sqrt ((1 - ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
    (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ v j)
    0 (1 : Matrix (Fin d) (Fin d) ℝ)

theorem blockNullRotFactor_eq (d : ℕ) (ρ : ℝ) (v : Fin d → ℝ) :
    blockNullRotFactor d ρ v =
      Matrix.fromBlocks
        (Matrix.of ![![Real.sqrt ((1 - ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
          ![Real.sqrt ((1 - ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
        (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ v j)
        0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Single-block decoupled factor of the planted Rademacher null covariance. -/
noncomputable def blockNullDecoupledFactor (d : ℕ) (ρ : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![0, Real.sqrt (1 - ρ)], ![Real.sqrt (1 - ρ), 0]])
    (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ v j)
    0 (1 : Matrix (Fin d) (Fin d) ℝ)

theorem blockNullDecoupledFactor_eq (d : ℕ) (ρ : ℝ) (v : Fin d → ℝ) :
    blockNullDecoupledFactor d ρ v =
      Matrix.fromBlocks
        (Matrix.of ![![0, Real.sqrt (1 - ρ)], ![Real.sqrt (1 - ρ), 0]])
        (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ v j)
        0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

theorem blockNullDecoupledFactor_mul_transpose (d : ℕ) (ρ : ℝ) (v : Fin d → ℝ) :
    blockNullDecoupledFactor d ρ v * (blockNullDecoupledFactor d ρ v)ᵀ =
      blockNullRotFactor d ρ v * (blockNullRotFactor d ρ v)ᵀ := by
  dsimp only [blockNullDecoupledFactor, blockNullRotFactor]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, Matrix.mul_one, Matrix.one_mul]
  refine congrArg (fun M ↦
    Matrix.fromBlocks
      (M + (Matrix.of fun _ j ↦ v j) * (Matrix.of fun _ j ↦ v j)ᵀ)
      (Matrix.of fun _ j ↦ v j) (Matrix.of fun _ j ↦ v j)ᵀ 1) ?_
  have hdiag' : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) =
      Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) +
        Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  ext a b; fin_cases a <;> fin_cases b
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag'
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag'

end Papers.arxiv_2101_07108
