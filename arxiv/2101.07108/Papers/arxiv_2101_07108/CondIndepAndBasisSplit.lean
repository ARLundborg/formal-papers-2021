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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2101_07108.ConditionalAndHilbertGaussian

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Conditional Independence Calculus and Hilbert Basis Head/Tail Splits

Infrastructure supporting Appendix A.2 (`article.tex:1931–2055`) of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`):

* **Conditional independence calculus**: measurable composition (`CondIndepRV.comp_left`,
  `CondIndepRV.comp_right`), mutual-measurability invariance of conditioning variables
  (`CondIndepRV.of_mutual_cond`, `CondIndepRV.congr_equiv`), weak union (`CondIndepRV.weak_union`),
  contraction (`CondIndepRV.contraction`), and weak-union monotonicity along orthonormal sequences
  (`condIndepRV_basis_ge_of_le`, `condIndepRV_basis_ge_of_le_simple`).
* **Countable Hilbert basis extension & head/tail coordinate decomposition**:
  `exists_hilbertBasis_nat_extending_submodule`, `basisHeadProj`, `basisHeadIncl`,
  `basisTailShiftProj`, `basisTailShiftIncl`, `basisSplitCLE`,
  `apply_eq_comp_basisHeadProj_of_range_adjoint_le`, and `seqToHilbert`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## Conditional Independence Calculus: Composition, Weak Union, and Contraction -/

/-- Mapping the left variable through a measurable function preserves `CondIndepRV`. -/
theorem CondIndepRV.comp_left {Ω X₀ X₁ Y₀ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace X₁] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (h : CondIndepRV P X Y Z) {φ : X₀ → X₁} (hφ : Measurable φ) :
    CondIndepRV P (fun ω ↦ φ (X ω)) Y Z := by
  intro f g hf hg ⟨Cf, hCf⟩ hCg
  exact h (f ∘ φ) g (hf.comp hφ) hg ⟨Cf, fun x ↦ hCf (φ x)⟩ hCg

/-- Mapping the right variable through a measurable function preserves `CondIndepRV`. -/
theorem CondIndepRV.comp_right {Ω X₀ Y₀ Y₁ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Y₁] [MeasurableSpace Z₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (h : CondIndepRV P X Y Z) {ψ : Y₀ → Y₁} (hψ : Measurable ψ) :
    CondIndepRV P X (fun ω ↦ ψ (Y ω)) Z :=
  (h.symm.comp_left hψ).symm

/-- Two random variables that are pointwise measurable functions of each other generate the exact
same pullback $\sigma$-algebra. -/
theorem comap_eq_of_mutual_comp {Ω Z₁ Z₂ : Type*}
    [m₁ : MeasurableSpace Z₁] [m₂ : MeasurableSpace Z₂]
    {W₁ : Ω → Z₁} {W₂ : Ω → Z₂}
    {φ : Z₁ → Z₂} {ψ : Z₂ → Z₁} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h12 : ∀ ω, W₂ ω = φ (W₁ ω)) (h21 : ∀ ω, W₁ ω = ψ (W₂ ω)) :
    m₁.comap W₁ = m₂.comap W₂ := by
  apply le_antisymm
  · rw [show W₁ = ψ ∘ W₂ from funext h21, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hψ.comap_le
  · rw [show W₂ = φ ∘ W₁ from funext h12, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le

/-- `CondIndepRV` is preserved when replacing the conditioning variable $Z_1$ by $Z_2$ whenever
$Z_1$ and $Z_2$ are pointwise measurable functions of each other. -/
theorem CondIndepRV.of_mutual_cond {Ω X₀ Y₀ Z₁ Z₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {W₁ : Ω → Z₁} {W₂ : Ω → Z₂}
    (h : CondIndepRV P X Y W₁)
    {φ : Z₁ → Z₂} {ψ : Z₂ → Z₁} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h12 : ∀ ω, W₂ ω = φ (W₁ ω)) (h21 : ∀ ω, W₁ ω = ψ (W₂ ω)) :
    CondIndepRV P X Y W₂ := by
  intro f g hf hg hCf hCg
  rw [← comap_eq_of_mutual_comp hφ hψ h12 h21]
  exact h f g hf hg hCf hCg

/-- Equivalence of `CondIndepRV` under measurable equivalences on all three slots. -/
theorem CondIndepRV.congr_equiv {Ω X₀ X₁ Y₀ Y₁ Z₀ Z₁ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace X₁]
    [MeasurableSpace Y₀] [MeasurableSpace Y₁]
    [MeasurableSpace Z₀] [MeasurableSpace Z₁]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (eX : X₀ ≃ᵐ X₁) (eY : Y₀ ≃ᵐ Y₁) (eZ : Z₀ ≃ᵐ Z₁) :
    CondIndepRV P (fun ω ↦ eX (X ω)) (fun ω ↦ eY (Y ω)) (fun ω ↦ eZ (Z ω)) ↔
      CondIndepRV P X Y Z := by
  constructor
  · intro h
    have h1 := h.comp_left eX.symm.measurable
    have h2 := h1.comp_right eY.symm.measurable
    have h3 : CondIndepRV P X Y (fun ω ↦ eZ (Z ω)) := by
      simpa only [MeasurableEquiv.symm_apply_apply] using h2
    exact h3.of_mutual_cond eZ.symm.measurable eZ.measurable
      (fun ω ↦ (eZ.symm_apply_apply (Z ω)).symm) (fun _ ↦ rfl)
  · intro h
    have h1 := (h.comp_left eX.measurable).comp_right eY.measurable
    exact h1.of_mutual_cond eZ.measurable eZ.symm.measurable
      (fun _ ↦ rfl) (fun ω ↦ (eZ.symm_apply_apply (Z ω)).symm)

private lemma integrable_bdd_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ} (hg : Integrable g P) (hf : AEStronglyMeasurable f P)
    (hfb : ∀ᵐ ω ∂P, |f ω| ≤ c) : Integrable (fun ω ↦ f ω * g ω) P :=
  (hg.norm.const_mul (max c 0)).mono' (hf.mul hg.aestronglyMeasurable)
    (hfb.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul (hω.trans (le_max_left c 0)) le_rfl (abs_nonneg _) (le_max_right c 0))

private lemma weak_union_condExp_aux {Ω X₀ Y₁ Y₂ Z₀ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → X₀} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {Z : Ω → Z₀}
    (hX : Measurable X) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂) (hZ : Measurable Z)
    (h : CondIndepRV P X (fun ω ↦ (V₁ ω, V₂ ω)) Z)
    {f : X₀ → ℝ} {g : Y₂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hCf_ex : ∃ Cf : ℝ, ∀ x, |f x| ≤ Cf) (hCg_ex : ∃ Cg : ℝ, ∀ y, |g y| ≤ Cg) :
    P[(fun ω ↦ f (X ω) * g (V₂ ω)) |
        MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] =ᵐ[P]
      (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
        P[(fun ω' ↦ g (V₂ ω')) |
          MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω) := by
  rcases hCf_ex with ⟨Cf, hCf⟩
  rcases hCg_ex with ⟨Cg, hCg⟩
  have hmZ : mZ.comap Z ≤ mΩ := hZ.comap_le
  have hmZV : MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance ≤ mΩ :=
    (hZ.prodMk hV₁).comap_le
  have hmZ_le : mZ.comap Z ≤ MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance := by
    have hfst : Z = Prod.fst ∘ (fun ω ↦ (Z ω, V₁ ω)) := rfl
    conv_lhs => rw [hfst]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hfX_int : Integrable (fun ω ↦ f (X ω)) P :=
    Integrable.of_bound (hf.comp hX).aestronglyMeasurable (max Cf 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hCf (X ω)).trans (le_max_left _ _))
  have hgV_int : Integrable (fun ω ↦ g (V₂ ω)) P :=
    Integrable.of_bound (hg.comp hV₂).aestronglyMeasurable (max Cg 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hCg (V₂ ω)).trans (le_max_left _ _))
  have hfg_int : Integrable (fun ω ↦ f (X ω) * g (V₂ ω)) P :=
    Integrable.of_bound ((hf.comp hX).mul (hg.comp hV₂)).aestronglyMeasurable
      (max Cf 0 * max Cg 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCf (X ω)).trans (le_max_left _ _))
          ((hCg (V₂ ω)).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
  have hce_f_bdd : ∀ᵐ ω ∂P, |P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω| ≤ max Cf 0 := by
    have hle1 : P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ≤ᵐ[P]
        P[(fun _ ↦ max Cf 0) | mZ.comap Z] :=
      condExp_mono hfX_int (integrable_const _)
        (Eventually.of_forall fun ω ↦
          (le_abs_self _).trans ((hCf (X ω)).trans (le_max_left _ _)))
    have hle2 : P[(fun _ ↦ -max Cf 0) | mZ.comap Z] ≤ᵐ[P]
        P[(fun ω' ↦ f (X ω')) | mZ.comap Z] :=
      condExp_mono (integrable_const _) hfX_int
        (Eventually.of_forall fun ω ↦ by
          have := (hCf (X ω)).trans (le_max_left Cf 0)
          linarith [neg_abs_le (f (X ω))])
    filter_upwards [hle1, hle2] with ω h1 h2
    simp only [condExp_const hmZ] at h1 h2
    exact abs_le.2 ⟨h2, h1⟩
  have hsm_f : AEStronglyMeasurable (P[(fun ω' ↦ f (X ω')) | mZ.comap Z]) P :=
    (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
  have hprod_int : Integrable
      (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
        P[(fun ω' ↦ g (V₂ ω')) |
          MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω) P :=
    integrable_bdd_mul integrable_condExp hsm_f hce_f_bdd
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZV hfg_int
    (fun s _ _ ↦ hprod_int.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono hmZ_le).mul stronglyMeasurable_condExp).aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨E, hE, rfl⟩
  let Φ : Ω → Z₀ × Y₁ := fun ω ↦ (Z ω, V₁ ω)
  have hset_eq : ∀ T : Set (Z₀ × Y₁), MeasurableSet T →
      ∫ ω in Φ ⁻¹' T, P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
          P[(fun ω' ↦ g (V₂ ω')) |
            MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P =
        ∫ ω in Φ ⁻¹' T, f (X ω) * g (V₂ ω) ∂P := by
    intro T hT
    refine MeasurableSpace.induction_on_inter
      (C := fun U _ ↦ ∫ ω in Φ ⁻¹' U, P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
          P[(fun ω' ↦ g (V₂ ω')) |
            MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P =
        ∫ ω in Φ ⁻¹' U, f (X ω) * g (V₂ ω) ∂P)
      generateFrom_prod.symm isPiSystem_prod
      (by simp) ?_ ?_ ?_ T hT
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hpre : Φ ⁻¹' (A ×ˢ B) = Z ⁻¹' A ∩ V₁ ⁻¹' B := rfl
      have hAB_mZV :
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance]
            (Φ ⁻¹' (A ×ˢ B)) := ⟨A ×ˢ B, hA.prod hB, rfl⟩
      have hA_mZ : MeasurableSet[mZ.comap Z] (Z ⁻¹' A) := ⟨A, hA, rfl⟩
      have hint_fg2 : Integrable
          (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω)) P :=
        integrable_bdd_mul hgV_int hsm_f hce_f_bdd
      have hpull_mZV :
          P[(fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω)) |
              MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] =ᵐ[P]
            fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
              P[(fun ω' ↦ g (V₂ ω')) |
                MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω :=
        condExp_mul_of_stronglyMeasurable_left
          (stronglyMeasurable_condExp.mono hmZ_le) hint_fg2 hgV_int
      have hstep1 :
          ∫ ω in Φ ⁻¹' (A ×ˢ B), P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
              P[(fun ω' ↦ g (V₂ ω')) |
                MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P =
            ∫ ω in Φ ⁻¹' (A ×ˢ B), P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω) ∂P := by
        rw [setIntegral_congr_ae (hmZV _ hAB_mZV) (hpull_mZV.mono fun ω hω _ ↦ hω.symm)]
        exact setIntegral_condExp hmZV hint_fg2 hAB_mZV
      rw [hstep1, hpre, Set.inter_comm]
      have hB_meas : MeasurableSet (V₁ ⁻¹' B) := hV₁ hB
      let gB : Y₁ × Y₂ → ℝ := fun p ↦ (B.indicator fun _ ↦ (1 : ℝ)) p.1 * g p.2
      have hgB_meas : Measurable gB :=
        ((measurable_const.indicator hB).comp measurable_fst).mul (hg.comp measurable_snd)
      have hgB_bdd : ∃ C : ℝ, ∀ p, |gB p| ≤ C := ⟨max Cg 0, fun p ↦ by
        dsimp only [gB]
        by_cases hp : p.1 ∈ B
        · simp only [Set.indicator_of_mem hp, one_mul]
          exact (hCg p.2).trans (le_max_left _ _)
        · simp only [Set.indicator_of_notMem hp, zero_mul, abs_zero]
          exact le_max_right _ _⟩
      have hgBV_int : Integrable (fun ω ↦ gB (V₁ ω, V₂ ω)) P :=
        Integrable.of_bound (hgB_meas.comp (hV₁.prodMk hV₂)).aestronglyMeasurable (max Cg 0)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            dsimp only [gB]
            by_cases hw : V₁ ω ∈ B
            · simp only [Set.indicator_of_mem hw, one_mul]
              exact (hCg (V₂ ω)).trans (le_max_left _ _)
            · simp only [Set.indicator_of_notMem hw, zero_mul, abs_zero]
              exact le_max_right _ _)
      have hint_ce_gB : Integrable
          (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * gB (V₁ ω, V₂ ω)) P :=
        integrable_bdd_mul hgBV_int hsm_f hce_f_bdd
      have hlhs_ind :
          ∫ ω in V₁ ⁻¹' B ∩ Z ⁻¹' A,
              P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω) ∂P =
            ∫ ω in Z ⁻¹' A,
              P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * gB (V₁ ω, V₂ ω) ∂P := by
        rw [← Measure.restrict_restrict hB_meas, ← integral_indicator hB_meas]
        refine setIntegral_congr_fun (hmZ _ hA_mZ) fun ω _ ↦ ?_
        dsimp only [gB]
        by_cases hw : V₁ ω ∈ B
        · have hw' : ω ∈ V₁ ⁻¹' B := hw
          simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
        · have hw' : ω ∉ V₁ ⁻¹' B := hw
          simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      have hrhs_ind :
          ∫ ω in V₁ ⁻¹' B ∩ Z ⁻¹' A, f (X ω) * g (V₂ ω) ∂P =
            ∫ ω in Z ⁻¹' A, f (X ω) * gB (V₁ ω, V₂ ω) ∂P := by
        rw [← Measure.restrict_restrict hB_meas, ← integral_indicator hB_meas]
        refine setIntegral_congr_fun (hmZ _ hA_mZ) fun ω _ ↦ ?_
        dsimp only [gB]
        by_cases hw : V₁ ω ∈ B
        · have hw' : ω ∈ V₁ ⁻¹' B := hw
          simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
        · have hw' : ω ∉ V₁ ⁻¹' B := hw
          simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      rw [hlhs_ind, hrhs_ind]
      have hpull_mZ :
          P[(fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * gB (V₁ ω, V₂ ω)) | mZ.comap Z]
            =ᵐ[P]
          fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
            P[(fun ω' ↦ gB (V₁ ω', V₂ ω')) | mZ.comap Z] ω :=
        condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hint_ce_gB hgBV_int
      have hci_gB := h f gB hf hgB_meas ⟨Cf, hCf⟩ hgB_bdd
      have hint_f_gB : Integrable (fun ω ↦ f (X ω) * gB (V₁ ω, V₂ ω)) P :=
        Integrable.of_bound
          ((hf.comp hX).mul (hgB_meas.comp (hV₁.prodMk hV₂))).aestronglyMeasurable
          (max Cf 0 * max Cg 0)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul ((hCf (X ω)).trans (le_max_left _ _)) ?_
              (abs_nonneg _) (le_max_right _ _)
            dsimp only [gB]
            by_cases hw : V₁ ω ∈ B
            · simp only [Set.indicator_of_mem hw, one_mul]
              exact (hCg (V₂ ω)).trans (le_max_left _ _)
            · simp only [Set.indicator_of_notMem hw, zero_mul, abs_zero]
              exact le_max_right _ _)
      rw [← setIntegral_condExp hmZ hint_ce_gB hA_mZ,
        setIntegral_congr_ae (hmZ _ hA_mZ)
          ((hpull_mZ.trans hci_gB.symm).mono fun ω hω _ ↦ hω),
        setIntegral_condExp hmZ hint_f_gB hA_mZ]
    · intro U hU ih
      have hU_meas : MeasurableSet (Φ ⁻¹' U) := (hZ.prodMk hV₁) hU
      have hint_fg2 : Integrable
          (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω)) P :=
        integrable_bdd_mul hgV_int hsm_f hce_f_bdd
      have h1 := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp.mono hmZ_le) hint_fg2 hgV_int
      have h2 := condExp_mul_of_stronglyMeasurable_left
        stronglyMeasurable_condExp hint_fg2 hgV_int
      have h3 := h f (fun p ↦ g p.2) hf (hg.comp measurable_snd)
        ⟨Cf, hCf⟩ ⟨Cg, fun p ↦ hCg p.2⟩
      have hall : ∫ ω, P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
            P[(fun ω' ↦ g (V₂ ω')) |
              MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P =
          ∫ ω, f (X ω) * g (V₂ ω) ∂P := by
        calc ∫ ω, P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
              P[(fun ω' ↦ g (V₂ ω')) |
                MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P
            = ∫ ω, P[(fun ω' ↦ P[(fun ω'' ↦ f (X ω'')) | mZ.comap Z] ω' * g (V₂ ω')) |
                MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] ω ∂P :=
              integral_congr_ae (h1.mono fun ω hω ↦ hω.symm)
          _ = ∫ ω, P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * g (V₂ ω) ∂P :=
              integral_condExp hmZV
          _ = ∫ ω, P[(fun ω' ↦ P[(fun ω'' ↦ f (X ω'')) | mZ.comap Z] ω' * g (V₂ ω')) |
                mZ.comap Z] ω ∂P :=
              (integral_condExp hmZ).symm
          _ = ∫ ω, P[(fun ω' ↦ f (X ω') * g (V₂ ω')) | mZ.comap Z] ω ∂P :=
              integral_congr_ae ((h2.trans h3.symm).mono fun ω hω ↦ hω)
          _ = ∫ ω, f (X ω) * g (V₂ ω) ∂P :=
              integral_condExp hmZ
      have hcompl1 := integral_add_compl hU_meas hprod_int
      have hcompl2 := integral_add_compl hU_meas hfg_int
      change ∫ ω in (Φ ⁻¹' U)ᶜ, _ ∂P = ∫ ω in (Φ ⁻¹' U)ᶜ, _ ∂P
      linarith
    · intro U hdisj hU ih
      rw [Set.preimage_iUnion,
        integral_iUnion (fun i ↦ (hZ.prodMk hV₁) (hU i))
          (hdisj.mono fun i j hij ↦ hij.preimage Φ) hprod_int.integrableOn,
        integral_iUnion (fun i ↦ (hZ.prodMk hV₁) (hU i))
          (hdisj.mono fun i j hij ↦ hij.preimage Φ) hfg_int.integrableOn]
      exact tsum_congr ih
  exact hset_eq E hE

/-- **Weak union property of conditional independence (`article.tex:1956, 1985, 2018, 2025`)**:
if $X \perp\!\!\!\perp (V_1, V_2) \mid Z$, then $X \perp\!\!\!\perp V_2 \mid (Z, V_1)$. -/
theorem CondIndepRV.weak_union {Ω X₀ Y₁ Y₂ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Z₀]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → X₀} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {Z : Ω → Z₀}
    (hX : Measurable X) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂) (hZ : Measurable Z)
    (h : CondIndepRV P X (fun ω ↦ (V₁ ω, V₂ ω)) Z) :
    CondIndepRV P X V₂ (fun ω ↦ (Z ω, V₁ ω)) := by
  intro f g hf hg hCf hCg
  have hfg := weak_union_condExp_aux hX hV₁ hV₂ hZ h hf hg hCf hCg
  have hf1 := weak_union_condExp_aux (g := fun _ : Y₂ ↦ (1 : ℝ)) hX hV₁ hV₂ hZ h hf
    measurable_const hCf ⟨1, fun _ ↦ by norm_num⟩
  have hconst :
      P[(fun _ : Ω ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] =
        fun _ ↦ (1 : ℝ) :=
    condExp_const (hZ.prodMk hV₁).comap_le (1 : ℝ)
  filter_upwards [hfg, hf1] with ω h1 h2
  simp only [mul_one] at h2
  rw [hconst] at h2
  simp only [mul_one] at h2
  rw [h1, h2]

/-- **Contraction property of conditional independence**: on a standard Borel probability space,
if $X \perp\!\!\!\perp V_1 \mid Z$ and $X \perp\!\!\!\perp V_2 \mid (Z, V_1)$, then
$X \perp\!\!\!\perp (V_1, V_2) \mid Z$. -/
theorem CondIndepRV.contraction {Ω X₀ Y₁ Y₂ Z₀ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {Z : Ω → Z₀}
    (hX : Measurable X) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂) (hZ : Measurable Z)
    (h1 : CondIndepRV P X V₁ Z)
    (h2 : CondIndepRV P X V₂ (fun ω ↦ (Z ω, V₁ ω))) :
    CondIndepRV P X (fun ω ↦ (V₁ ω, V₂ ω)) Z := by
  rw [condIndepRV_iff_condIndepFun hX (hV₁.prodMk hV₂) hZ,
    condIndepFun_iff_condExp_inter_preimage_eq_mul hX (hV₁.prodMk hV₂)]
  intro s t hs ht
  have hmZ : mZ.comap Z ≤ mΩ := hZ.comap_le
  have hmZV : MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance ≤ mΩ :=
    (hZ.prodMk hV₁).comap_le
  have hmZ_le : mZ.comap Z ≤ MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance := by
    have hfst : Z = Prod.fst ∘ (fun ω ↦ (Z ω, V₁ ω)) := rfl
    conv_lhs => rw [hfst]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hf_int : Integrable ((X ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hX hs)
  have hf_bdd : ∀ᵐ ω ∂P, |P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω| ≤ 1 := by
    have hle1 : P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ≤ᵐ[P]
        P[(fun _ ↦ (1 : ℝ)) | mZ.comap Z] :=
      condExp_mono hf_int (integrable_const _)
        (Eventually.of_forall fun ω ↦ by by_cases hx : X ω ∈ s <;> simp [hx])
    have hle2 : P[(fun _ ↦ (-1 : ℝ)) | mZ.comap Z] ≤ᵐ[P]
        P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] :=
      condExp_mono (integrable_const _) hf_int
        (Eventually.of_forall fun ω ↦ by by_cases hx : X ω ∈ s <;> simp [hx])
    filter_upwards [hle1, hle2] with ω h1w h2w
    simp only [condExp_const hmZ] at h1w h2w
    exact abs_le.2 ⟨h2w, h1w⟩
  have hsm_s : AEStronglyMeasurable
      (P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z]) P :=
    (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
  have hf_pull :
      P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] =ᵐ[P]
        P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] := by
    have h1_pair : CondIndepRV P X (fun ω ↦ (V₁ ω, ())) Z :=
      h1.comp_right (measurable_id.prodMk measurable_const)
    have haux := weak_union_condExp_aux
      (f := s.indicator fun _ ↦ (1 : ℝ)) (g := fun _ : Unit ↦ (1 : ℝ)) hX hV₁ measurable_const
      hZ h1_pair (measurable_const.indicator hs) measurable_const
      ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩ ⟨1, fun _ ↦ by norm_num⟩
    have hconst :
        P[(fun _ : Ω ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] = fun _ ↦ (1 : ℝ) :=
      condExp_const hmZV (1 : ℝ)
    filter_upwards [haux] with ω hω
    have hEq1 : (fun ω' ↦ (s.indicator (fun _ ↦ (1 : ℝ))) (X ω') * (1 : ℝ)) =
        (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases hx : X ω' ∈ s <;> simp [hx]
    have hEq2 : (fun ω' ↦ (s.indicator (fun _ ↦ (1 : ℝ))) (X ω')) =
        (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases hx : X ω' ∈ s <;> simp [hx]
    rw [hEq1, hEq2, hconst] at hω
    simpa only [mul_one] using hω
  let Φ : Ω → Y₁ × Y₂ := fun ω ↦ (V₁ ω, V₂ ω)
  have hst_int : Integrable ((X ⁻¹' s ∩ Φ ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator ((hX hs).inter ((hV₁.prodMk hV₂) ht))
  have ht_int : Integrable ((Φ ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator ((hV₁.prodMk hV₂) ht)
  have hprod_int : Integrable
      (fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        P[(Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω) P :=
    integrable_bdd_mul integrable_condExp hsm_s hf_bdd
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZ hst_int
    (fun _ _ _ ↦ hprod_int.integrableOn) ?_
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable
  intro u hu _
  rcases hu with ⟨A, hA, rfl⟩
  have hA_mZ : MeasurableSet[mZ.comap Z] (Z ⁻¹' A) := ⟨A, hA, rfl⟩
  have hA_meas : MeasurableSet (Z ⁻¹' A) := hZ hA
  have hint_ce_t : Integrable
      (fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_bdd_mul ht_int hsm_s hf_bdd
  have hpull_A := condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
    hint_ce_t ht_int
  have hstep_A :
      ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          P[(Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P =
        ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [setIntegral_congr_ae hA_meas
      (hpull_A.mono fun ω hω _ ↦ by dsimp only [Pi.mul_apply] at hω; exact hω.symm)]
    exact setIntegral_condExp hmZ hint_ce_t hA_mZ
  change ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
      P[(Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P =
    ∫ ω in Z ⁻¹' A, (X ⁻¹' s ∩ Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
  rw [hstep_A]
  have hrect : ∀ E : Set (Y₁ × Y₂), MeasurableSet E →
      ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' A, (X ⁻¹' s ∩ Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro E hE
    refine MeasurableSpace.induction_on_inter
      (C := fun U _ ↦ ∫ ω in Z ⁻¹' A,
          P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' A, (X ⁻¹' s ∩ Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
      generateFrom_prod.symm isPiSystem_prod
      (by simp) ?_ ?_ ?_ E hE
    · rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
      let S₁ : Set Ω := Z ⁻¹' A ∩ V₁ ⁻¹' B₁
      have hS₁_mZV :
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] S₁ :=
        ⟨A ×ˢ B₁, hA.prod hB₁, rfl⟩
      have hS₁_meas : MeasurableSet S₁ := (hZ hA).inter (hV₁ hB₁)
      have hB₁_meas : MeasurableSet (V₁ ⁻¹' B₁) := hV₁ hB₁
      have hlhs :
          ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' (B₁ ×ˢ B₂)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in S₁, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (V₂ ⁻¹' B₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [show S₁ = V₁ ⁻¹' B₁ ∩ Z ⁻¹' A from Set.inter_comm _ _,
          ← Measure.restrict_restrict hB₁_meas, ← integral_indicator hB₁_meas]
        refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
        dsimp only [Φ]
        by_cases h1w : V₁ ω ∈ B₁ <;> by_cases h2w : V₂ ω ∈ B₂ <;>
          simp [Set.mem_preimage, h1w, h2w]
      have hrhs :
          ∫ ω in Z ⁻¹' A,
              (X ⁻¹' s ∩ Φ ⁻¹' (B₁ ×ˢ B₂)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in S₁,
              (X ⁻¹' s ∩ V₂ ⁻¹' B₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [show S₁ = V₁ ⁻¹' B₁ ∩ Z ⁻¹' A from Set.inter_comm _ _,
          ← Measure.restrict_restrict hB₁_meas, ← integral_indicator hB₁_meas]
        refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
        dsimp only [Φ]
        by_cases hx : X ω ∈ s <;> by_cases h1w : V₁ ω ∈ B₁ <;> by_cases h2w : V₂ ω ∈ B₂ <;>
          simp [Set.mem_preimage, hx, h1w, h2w]
      rw [hlhs, hrhs]
      have hB₂_int : Integrable ((V₂ ⁻¹' B₂).indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator (hV₂ hB₂)
      have hint_ce_B₂ : Integrable
          (fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (V₂ ⁻¹' B₂).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
        integrable_bdd_mul hB₂_int hsm_s hf_bdd
      have hpull_B₂ := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp.mono hmZ_le) hint_ce_B₂ hB₂_int
      have h2_ind := h2.condExp_indicator_inter hs hB₂
      have hae_eq :
          P[(fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (V₂ ⁻¹' B₂).indicator (fun _ ↦ (1 : ℝ)) ω) |
            MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] =ᵐ[P]
            P[(X ⁻¹' s ∩ V₂ ⁻¹' B₂).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (fun ω ↦ (Z ω, V₁ ω)) inferInstance] := by
        filter_upwards [hpull_B₂, hf_pull, h2_ind] with ω hp1 hp2 hp3
        dsimp only [Pi.mul_apply] at hp1 hp3
        exact hp1.trans (by rw [← hp2]; exact hp3.symm)
      have hsB₂_int : Integrable ((X ⁻¹' s ∩ V₂ ⁻¹' B₂).indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator ((hX hs).inter (hV₂ hB₂))
      rw [← setIntegral_condExp hmZV hint_ce_B₂ hS₁_mZV,
        setIntegral_congr_ae hS₁_meas (hae_eq.mono fun ω hω _ ↦ hω),
        setIntegral_condExp hmZV hsB₂_int hS₁_mZV]
    · intro U hU ih
      have hU_meas : MeasurableSet (Φ ⁻¹' U) := (hV₁.prodMk hV₂) hU
      have huniv :
          ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P =
            ∫ ω in Z ⁻¹' A, (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        setIntegral_condExp hmZ hf_int hA_mZ
      have hlhs_add :
          ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P +
            ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' Uᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in Z ⁻¹' A,
              P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P := by
        have hint1 : Integrable
            (fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω) (P.restrict (Z ⁻¹' A)) :=
          (integrable_bdd_mul ((integrable_const (1 : ℝ)).indicator hU_meas) hsm_s
            hf_bdd).integrableOn
        have hint2 : Integrable
            (fun ω ↦ P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' Uᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) (P.restrict (Z ⁻¹' A)) :=
          (integrable_bdd_mul ((integrable_const (1 : ℝ)).indicator hU_meas.compl) hsm_s
            hf_bdd).integrableOn
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
        by_cases hw : Φ ω ∈ U <;> simp [Set.mem_preimage, hw]
      have hrhs_add :
          ∫ ω in Z ⁻¹' A, (X ⁻¹' s ∩ Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P +
            ∫ ω in Z ⁻¹' A, (X ⁻¹' s ∩ Φ ⁻¹' Uᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in Z ⁻¹' A, (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        have hint1 : Integrable
            ((X ⁻¹' s ∩ Φ ⁻¹' U).indicator fun _ ↦ (1 : ℝ)) (P.restrict (Z ⁻¹' A)) :=
          ((integrable_const (1 : ℝ)).indicator ((hX hs).inter hU_meas)).integrableOn
        have hint2 : Integrable
            ((X ⁻¹' s ∩ Φ ⁻¹' Uᶜ).indicator fun _ ↦ (1 : ℝ)) (P.restrict (Z ⁻¹' A)) :=
          ((integrable_const (1 : ℝ)).indicator ((hX hs).inter hU_meas.compl)).integrableOn
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
        by_cases hx : X ω ∈ s <;> by_cases hw : Φ ω ∈ U <;> simp [Set.mem_preimage, hx, hw]
      linarith
    · intro U hdisj hU ih
      have hlhs_u :
          ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∑' i, ∫ ω in Z ⁻¹' A,
              P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
                (Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        have hrw : ∀ i,
            ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
                (Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
              ∫ ω in Φ ⁻¹' U i,
                P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω
                ∂(P.restrict (Z ⁻¹' A)) := fun i ↦ by
          rw [← integral_indicator ((hV₁.prodMk hV₂) (hU i))]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Φ]
          by_cases hw : (V₁ ω, V₂ ω) ∈ U i <;> simp [Set.mem_preimage, hw]
        have hrw_all :
            ∫ ω in Z ⁻¹' A, P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
                (Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
              ∫ ω in ⋃ i, Φ ⁻¹' U i,
                P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω
                ∂(P.restrict (Z ⁻¹' A)) := by
          rw [← Set.preimage_iUnion,
            ← integral_indicator ((hV₁.prodMk hV₂) (.iUnion hU))]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Φ]
          by_cases hw : ∃ i, (V₁ ω, V₂ ω) ∈ U i <;>
            simp [Set.mem_iUnion, Set.mem_preimage, hw]
        simp_rw [hrw, hrw_all]
        exact integral_iUnion (fun i ↦ (hV₁.prodMk hV₂) (hU i))
          (hdisj.mono fun i j hij ↦ hij.preimage Φ) integrable_condExp.integrableOn.integrableOn
      have hrhs_u :
          ∫ ω in Z ⁻¹' A,
              (X ⁻¹' s ∩ Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∑' i, ∫ ω in Z ⁻¹' A,
              (X ⁻¹' s ∩ Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        have hrw : ∀ i,
            ∫ ω in Z ⁻¹' A,
                (X ⁻¹' s ∩ Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
              ∫ ω in Φ ⁻¹' U i,
                (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω
                ∂(P.restrict (Z ⁻¹' A)) := fun i ↦ by
          rw [← integral_indicator ((hV₁.prodMk hV₂) (hU i))]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Φ]
          by_cases hx : X ω ∈ s <;> by_cases hw : (V₁ ω, V₂ ω) ∈ U i <;>
            simp [Set.mem_preimage, hx, hw]
        have hrw_all :
            ∫ ω in Z ⁻¹' A,
                (X ⁻¹' s ∩ Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
              ∫ ω in ⋃ i, Φ ⁻¹' U i,
                (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω
                ∂(P.restrict (Z ⁻¹' A)) := by
          rw [← Set.preimage_iUnion,
            ← integral_indicator ((hV₁.prodMk hV₂) (.iUnion hU))]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Φ]
          by_cases hx : X ω ∈ s <;> by_cases hw : ∃ i, (V₁ ω, V₂ ω) ∈ U i <;>
            simp [Set.mem_iUnion, Set.mem_preimage, hx, hw]
        simp_rw [hrw, hrw_all]
        exact integral_iUnion (fun i ↦ (hV₁.prodMk hV₂) (hU i))
          (hdisj.mono fun i j hij ↦ hij.preimage Φ) hf_int.integrableOn.integrableOn
      rw [hlhs_u, hrhs_u]
      exact tsum_congr ih
  exact hrect t ht

/-- **Weak-union monotonicity along an orthonormal basis (`article.tex:1985–1989, 2041–2045`)**:
if $U \perp\!\!\!\perp (V_{r + k})_{k \in \mathbb{N}} \mid ((V_i)_{i < r}, W)$, then for every
$d \ge r$, $U \perp\!\!\!\perp (V_{d + k})_{k \in \mathbb{N}} \mid ((V_i)_{i < d}, W)$. -/
theorem condIndepRV_basis_ge_of_le {Ω X₀ Z₀ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Z₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X₀} {V : Ω → H} {W : Ω → Z₀}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (e : ℕ → H) {r d : ℕ} (hrd : r ≤ d)
    (h : CondIndepRV P U (fun ω (k : ℕ) ↦ ⟪V ω, e (r + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin r ↦ ⟪V ω, e i⟫_ℝ, W ω))) :
    CondIndepRV P U (fun ω (k : ℕ) ↦ ⟪V ω, e (d + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin d ↦ ⟪V ω, e i⟫_ℝ, W ω)) := by
  let V_mid : Ω → (Fin (d - r) → ℝ) := fun ω j ↦ ⟪V ω, e (r + j)⟫_ℝ
  let V_tail : Ω → (ℕ → ℝ) := fun ω k ↦ ⟪V ω, e (d + k)⟫_ℝ
  have hinner_m : ∀ n : ℕ, Measurable (fun ω ↦ ⟪V ω, e n⟫_ℝ) := fun n ↦
    ((continuous_id.inner continuous_const).measurable).comp hV
  have hV_mid_m : Measurable V_mid := Measurable.of_eval fun j ↦ hinner_m (r + j)
  have hV_tail_m : Measurable V_tail := Measurable.of_eval fun k ↦ hinner_m (d + k)
  have hV_head_m : Measurable (fun ω (i : Fin r) ↦ ⟪V ω, e i⟫_ℝ) :=
    Measurable.of_eval fun i ↦ hinner_m i
  let splitMap : (ℕ → ℝ) → (Fin (d - r) → ℝ) × (ℕ → ℝ) :=
    fun s ↦ (fun j ↦ s j, fun k ↦ s (d - r + k))
  have hsplit_m : Measurable splitMap :=
    (Measurable.of_eval fun j : Fin (d - r) ↦ measurable_pi_apply (j : ℕ)).prodMk
      (Measurable.of_eval fun k : ℕ ↦ measurable_pi_apply (d - r + k))
  have hsplit_eq : (fun ω ↦ splitMap (fun k : ℕ ↦ ⟪V ω, e (r + k)⟫_ℝ)) =
      fun ω ↦ (V_mid ω, V_tail ω) := by
    ext ω : 1
    refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
    dsimp [splitMap, V_tail]
    have hidx : r + (d - r + k) = d + k := by omega
    rw [hidx]
  have hsplit : CondIndepRV P U (fun ω ↦ (V_mid ω, V_tail ω))
      (fun ω ↦ (fun i : Fin r ↦ ⟪V ω, e i⟫_ℝ, W ω)) := by
    rw [← hsplit_eq]
    exact h.comp_right hsplit_m
  have hwu := hsplit.weak_union hU hV_mid_m hV_tail_m (hV_head_m.prodMk hW)
  let φ : ((Fin r → ℝ) × Z₀) × (Fin (d - r) → ℝ) → (Fin d → ℝ) × Z₀ :=
    fun p ↦ (fun i ↦ if hi : (i : ℕ) < r then p.1.1 ⟨i, hi⟩
      else p.2 ⟨(i : ℕ) - r, by have := i.isLt; omega⟩, p.1.2)
  let ψ : (Fin d → ℝ) × Z₀ → ((Fin r → ℝ) × Z₀) × (Fin (d - r) → ℝ) :=
    fun q ↦ ((fun i ↦ q.1 ⟨i, lt_of_lt_of_le i.isLt hrd⟩, q.2),
      fun j ↦ q.1 ⟨r + j, by have := j.isLt; omega⟩)
  have hφ_m : Measurable φ := by
    refine (Measurable.of_eval fun i : Fin d ↦ ?_).prodMk (measurable_snd.comp measurable_fst)
    by_cases hi : (i : ℕ) < r
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨(i : ℕ), hi⟩ : Fin r)).comp (measurable_fst.comp measurable_fst)
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply
        (⟨(i : ℕ) - r, by have := i.isLt; omega⟩ : Fin (d - r))).comp measurable_snd
  have hψ_m : Measurable ψ := by
    refine ((Measurable.of_eval fun i : Fin r ↦
      (measurable_pi_apply (⟨(i : ℕ), lt_of_lt_of_le i.isLt hrd⟩ : Fin d)).comp
        measurable_fst).prodMk measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin (d - r) ↦
        (measurable_pi_apply (⟨r + j, by have := j.isLt; omega⟩ : Fin d)).comp measurable_fst)
  exact hwu.of_mutual_cond hφ_m hψ_m
    (fun ω ↦ by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      by_cases hi : (i : ℕ) < r
      · simp [φ, hi]
      · simp only [φ, V_mid, hi, ↓reduceDIte]
        have hidx : r + ((i : ℕ) - r) = (i : ℕ) := by omega
        rw [hidx])
    (fun _ ↦ Prod.ext (Prod.ext (funext fun _ ↦ rfl) rfl) (funext fun _ ↦ rfl))

/-- Weak-union specialization of `condIndepRV_basis_ge_of_le` without an extra conditioning
variable $W$ (`article.tex:1985–1989`). -/
theorem condIndepRV_basis_ge_of_le_simple {Ω X₀ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X₀} {V : Ω → H}
    (hU : Measurable U) (hV : Measurable V)
    (e : ℕ → H) {r d : ℕ} (hrd : r ≤ d)
    (h : CondIndepRV P U (fun ω (k : ℕ) ↦ ⟪V ω, e (r + k)⟫_ℝ)
      (fun ω (i : Fin r) ↦ ⟪V ω, e i⟫_ℝ)) :
    CondIndepRV P U (fun ω (k : ℕ) ↦ ⟪V ω, e (d + k)⟫_ℝ)
      (fun ω (i : Fin d) ↦ ⟪V ω, e i⟫_ℝ) := by
  have h_unit : CondIndepRV P U (fun ω (k : ℕ) ↦ ⟪V ω, e (r + k)⟫_ℝ)
      (fun ω ↦ (fun i : Fin r ↦ ⟪V ω, e i⟫_ℝ, ())) :=
    h.of_mutual_cond (measurable_id.prodMk measurable_const) measurable_fst
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hge := condIndepRV_basis_ge_of_le hU hV measurable_const e hrd h_unit
  exact hge.of_mutual_cond measurable_fst (measurable_id.prodMk measurable_const)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ## Hilbert Basis Extension and Head/Tail Coordinate Decomposition -/

section HilbertBasisExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem eq_of_forall_inner_basis (e : HilbertBasis ℕ ℝ H) {x y : H}
    (h : ∀ n : ℕ, ⟪x, e n⟫_ℝ = ⟪y, e n⟫_ℝ) : x = y := by
  apply e.repr.injective
  ext n
  have hx := e.repr_apply_apply x n
  have hy := e.repr_apply_apply y n
  rw [hx, hy, real_inner_comm x (e n), real_inner_comm y (e n), h n]

omit [CompleteSpace H] in
private theorem inner_repr_symm (e : HilbertBasis ℕ ℝ H) (v : ℓ^2(ℕ, ℝ)) (n : ℕ) :
    ⟪e.repr.symm v, e n⟫_ℝ = v n := by
  rw [real_inner_comm, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Extending a finite-dimensional subspace to a `ℕ`-indexed `HilbertBasis`
(`article.tex:1952–1955, 2021`)**: on any infinite-dimensional second-countable complete real
Hilbert space $H$, every finite-dimensional subspace $S \le H$ with $\mathrm{finrank}\;\mathbb{R}\;S
\le m$ is contained in $\mathrm{span}\;\mathbb{R}\;\{e_0, \dots, e_{m-1}\}$ for some orthonormal
basis `e : HilbertBasis ℕ ℝ H`. -/
theorem exists_hilbertBasis_nat_extending_submodule [SecondCountableTopology H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    {m : ℕ} (hm : Module.finrank ℝ S ≤ m) (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ e : HilbertBasis ℕ ℝ H, S ≤ Submodule.span ℝ (e '' {k : ℕ | k < m}) := by
  classical
  let r : ℕ := Module.finrank ℝ S
  let bS : OrthonormalBasis (Fin r) ℝ S := stdOrthonormalBasis ℝ S
  obtain ⟨w, bw, _⟩ := exists_hilbertBasis ℝ ↥Sᗮ
  have : Countable w := bw.separableSpace_iff_countable.1 inferInstance
  have : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional ℝ ↥Sᗮ := bw.finiteDimensional_iff_finite.2 hfin
    have : Submodule.HasOrthogonalProjection S :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace S
    let eSum : (S × ↥Sᗮ) ≃ₗ[ℝ] H :=
      LinearEquiv.ofBijective
        (S.subtype.coprod Sᗮ.subtype)
        ⟨fun p q hpq ↦ by
          have hsub : ((p.1 - q.1 : S) : H) = ((q.2 - p.2 : ↥Sᗮ) : H) := by
            calc ((p.1 - q.1 : S) : H) = (p.1 : H) - (q.1 : H) := rfl
              _ = (q.2 : H) - (p.2 : H) := by
                  rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
                  simpa [LinearMap.coprod, add_comm, add_left_comm, add_assoc] using hpq
              _ = ((q.2 - p.2 : ↥Sᗮ) : H) := rfl
          have hmemS : ((p.1 - q.1 : S) : H) ∈ S := (p.1 - q.1).2
          have hmemP : ((p.1 - q.1 : S) : H) ∈ Sᗮ := hsub ▸ (q.2 - p.2).2
          have hzero : ((p.1 - q.1 : S) : H) = 0 := by
            have hself : ⟪((p.1 - q.1 : S) : H), ((p.1 - q.1 : S) : H)⟫_ℝ = 0 :=
              Submodule.inner_right_of_mem_orthogonal hmemS hmemP
            exact inner_self_eq_zero.1 hself
          have hp1 : p.1 = q.1 := sub_eq_zero.1 (Subtype.ext hzero)
          have hp2 : p.2 = q.2 := by
            have hzero2 : ((q.2 - p.2 : ↥Sᗮ) : H) = 0 := hsub.symm.trans hzero
            exact (sub_eq_zero.1 (Subtype.ext hzero2)).symm
          exact Prod.ext hp1 hp2,
         fun x ↦ ⟨(S.orthogonalProjectionOnto x, Sᗮ.orthogonalProjectionOnto x), by
          simp [LinearMap.coprod]⟩⟩
    exact hinf (Module.Finite.equiv eSum)
  let ew : w ≃ ℕ := (Classical.choice (nonempty_denumerable w)).eqv
  let v : ℕ → H := fun k ↦
    if hk : k < r then (bS ⟨k, hk⟩ : H) else (bw (ew.symm (k - r)) : H)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    by_cases hi : i < r <;> by_cases hj : j < r
    · simp only [hi, hj, ↓reduceDIte]
      have hin : ⟪(bS ⟨i, hi⟩ : H), (bS ⟨j, hj⟩ : H)⟫_ℝ = ⟪bS ⟨i, hi⟩, bS ⟨j, hj⟩⟫_ℝ := rfl
      rw [hin, orthonormal_iff_ite.1 bS.orthonormal]
      by_cases hij : i = j
      · subst hij; simp
      · have hfin_ne : (⟨i, hi⟩ : Fin r) ≠ ⟨j, hj⟩ := fun h ↦ hij (Fin.ext_iff.1 h)
        simp [hij, hfin_ne]
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (bS ⟨i, hi⟩).2 (bw (ew.symm (j - r))).2
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (bS ⟨j, hj⟩).2 (bw (ew.symm (i - r))).2
    · simp only [hi, hj, ↓reduceDIte]
      have hin : ⟪(bw (ew.symm (i - r)) : H), (bw (ew.symm (j - r)) : H)⟫_ℝ =
          ⟪bw (ew.symm (i - r)), bw (ew.symm (j - r))⟫_ℝ := rfl
      rw [hin, orthonormal_iff_ite.1 bw.orthonormal]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub_ne : i - r ≠ j - r := by omega
        have hew_ne : ew.symm (i - r) ≠ ew.symm (j - r) :=
          fun h ↦ hsub_ne (ew.symm.injective h)
        simp [hij, hew_ne]
  have hv_perp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hforall : ∀ k : ℕ, ⟪v k, x⟫_ℝ = 0 := fun k ↦
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hx
    have hx_perp : x ∈ Sᗮ := by
      rw [S.mem_orthogonal']
      intro u hu
      let uS : S := ⟨u, hu⟩
      have hrepr : uS = ∑ i : Fin r, ⟪bS i, uS⟫_ℝ • bS i := (bS.sum_repr' uS).symm
      have hu_eq : u = ∑ i : Fin r, ⟪bS i, uS⟫_ℝ • (bS i : H) := by
        simpa using congrArg (Subtype.val : S → H) hrepr
      rw [hu_eq, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (bS i : H) x]
      have hvi : v (i : ℕ) = (bS i : H) := by simp [v, i.isLt]
      rw [← hvi, hforall (i : ℕ), mul_zero]
    let y : ↥Sᗮ := ⟨x, hx_perp⟩
    have hy_zero : y = 0 := by
      apply bw.repr.injective
      ext j
      rw [bw.repr_apply_apply]
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
      let k : ℕ := r + ew j
      have hvk : v k = (bw j : H) := by
        have hnot : ¬ k < r := by omega
        have hsub : k - r = ew j := by omega
        simp [v, hnot, hsub]
      have hin : ⟪bw j, y⟫_ℝ = ⟪(bw j : H), x⟫_ℝ := rfl
      rw [hin, ← hvk, hforall k]
    exact congrArg (Subtype.val : ↥Sᗮ → H) hy_zero
  let e : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_perp
  have he_coe : (e : ℕ → H) = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_perp
  refine ⟨e, fun u hu ↦ ?_⟩
  let uS : S := ⟨u, hu⟩
  have hrepr : uS = ∑ i : Fin r, ⟪bS i, uS⟫_ℝ • bS i := (bS.sum_repr' uS).symm
  have hu_eq : u = ∑ i : Fin r, ⟪bS i, uS⟫_ℝ • (bS i : H) := by
    simpa using congrArg (Subtype.val : S → H) hrepr
  rw [hu_eq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨(i : ℕ), by change (i : ℕ) < m; exact lt_of_lt_of_le i.isLt hm, ?_⟩
  rw [he_coe]
  simp [v, i.isLt]

/-- Bounded orthogonal head projection $H \toL[\mathbb{R}] \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`) sending
$z \mapsto (\langle z, e_0 \rangle, \dots, \langle z, e_{d-1} \rangle)$ along a
`HilbertBasis ℕ ℝ H`. -/
noncomputable def basisHeadProj (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    H →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, (innerSL ℝ (e i)).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- Isometric linear inclusion $\mathbb{R}^d \toL[\mathbb{R}] H$ sending
$u \mapsto \sum_{i < d} u_i e_i$. -/
noncomputable def basisHeadIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] H :=
  ∑ i : Fin d, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (e i)

omit [CompleteSpace H] in
@[simp]
theorem basisHeadProj_apply_ofLp (e : HilbertBasis ℕ ℝ H) (d : ℕ) (z : H) (i : Fin d) :
    (basisHeadProj e d z).ofLp i = ⟪z, e i⟫_ℝ := by
  simp only [basisHeadProj, sum_apply, smulRight_apply, innerSL_apply_apply]
  change (∑ j : Fin d, ⟪e j, z⟫_ℝ • EuclideanSpace.single j (1 : ℝ)).ofLp i = ⟪z, e i⟫_ℝ
  simp [EuclideanSpace.single, Pi.single_apply, real_inner_comm]

omit [CompleteSpace H] in
theorem basisHeadIncl_apply (e : HilbertBasis ℕ ℝ H) (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    basisHeadIncl e d u = ∑ i : Fin d, u.ofLp i • e i := by
  simp [basisHeadIncl, sum_apply, EuclideanSpace.proj]

omit [CompleteSpace H] in
@[simp]
theorem basisHeadProj_comp_basisHeadIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    basisHeadProj e d ∘L basisHeadIncl e d =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext u i
  change (basisHeadProj e d (basisHeadIncl e d u)).ofLp i = u.ofLp i
  rw [basisHeadProj_apply_ofLp, basisHeadIncl_apply, sum_inner]
  have horth := orthonormal_iff_ite.1 e.orthonormal
  have hterm : ∀ j : Fin d, ⟪u.ofLp j • e j, e i⟫_ℝ = if j = i then u.ofLp i else 0 := fun j ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, horth]
    by_cases hji : (j : ℕ) = (i : ℕ)
    · have hfin : j = i := Fin.ext hji
      subst hfin; simp
    · have hfin : j ≠ i := fun h ↦ hji (congrArg Fin.val h)
      simp [hji, hfin]
  simp_rw [hterm]
  simp

theorem adjoint_basisHeadProj (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    adjoint (basisHeadProj e d) = basisHeadIncl e d := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro z
  rw [adjoint_inner_right, basisHeadIncl_apply, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisHeadProj_apply_ofLp, inner_smul_right, RCLike.inner_apply, RCLike.conj_to_real]

/-- Left-shifted tail projection $H \toL[\mathbb{R}] H$ along `e : HilbertBasis ℕ ℝ H`, mapping
$e_{d + k} \mapsto e_k$ and $e_i \mapsto 0$ ($i < d$), so that
$\langle \mathrm{basisTailShiftProj}\;e\;d\;z, e_k \rangle = \langle z, e_{d + k} \rangle$ for all
$k \in \mathbb{N}$. -/
noncomputable def basisTailShiftProj (e : HilbertBasis ℕ ℝ H) (d : ℕ) : H →L[ℝ] H :=
  e.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun k ↦ x (d + k),
          (lp.memℓp x).comp_injective (g := fun k ↦ d + k)
            (fun a b h ↦ Nat.add_left_cancel h)⟩
        map_add' := fun _ _ ↦ by ext k; rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
      1
      (fun x ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_eq_comp (e := fun k ↦ d + k)
          (fun a b h ↦ Nat.add_left_cancel h) (fun _ ↦ rfl))) ∘L
    e.repr.toLinearIsometry.toContinuousLinearMap

/-- Right-shifted tail inclusion $H \toL[\mathbb{R}] H$ along `e : HilbertBasis ℕ ℝ H`, mapping
$e_k \mapsto e_{d + k}$. -/
noncomputable def basisTailShiftIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) : H →L[ℝ] H :=
  e.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨{n : ℕ | d ≤ n}.indicator (fun n ↦ x (n - d)),
          (lp.memℓp x).indicator_comp (s := {n : ℕ | d ≤ n}) (g := fun n ↦ n - d)
            (fun a ha b hb h ↦ by
              change d ≤ a at ha; change d ≤ b at hb; dsimp at h; omega)⟩
        map_add' := fun x y ↦ by
          ext n
          change ({n : ℕ | d ≤ n}.indicator (fun n ↦ (x + y) (n - d)) n) =
            {n : ℕ | d ≤ n}.indicator (fun n ↦ x (n - d)) n +
              {n : ℕ | d ≤ n}.indicator (fun n ↦ y (n - d)) n
          by_cases hn : d ≤ n
          · have hn' : n ∈ {m : ℕ | d ≤ m} := hn
            simp [Set.indicator_of_mem hn']
          · have hn' : n ∉ {m : ℕ | d ≤ m} := hn
            simp [Set.indicator_of_notMem hn']
        map_smul' := fun c x ↦ by
          ext n
          change ({n : ℕ | d ≤ n}.indicator (fun n ↦ (c • x) (n - d)) n) =
            c * ({n : ℕ | d ≤ n}.indicator (fun n ↦ x (n - d)) n)
          by_cases hn : d ≤ n
          · have hn' : n ∈ {m : ℕ | d ≤ m} := hn
            simp [Set.indicator_of_mem hn']
          · have hn' : n ∉ {m : ℕ | d ≤ m} := hn
            simp [Set.indicator_of_notMem hn'] }
      1
      (fun x ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_eq_indicator_comp (s := {n : ℕ | d ≤ n}) (g := fun n ↦ n - d)
          (fun a ha b hb h ↦ by
            change d ≤ a at ha; change d ≤ b at hb; dsimp at h; omega)
          (fun _ ↦ rfl))) ∘L
    e.repr.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace H] in
@[simp]
theorem inner_basisTailShiftProj (e : HilbertBasis ℕ ℝ H) (d : ℕ) (z : H) (k : ℕ) :
    ⟪basisTailShiftProj e d z, e k⟫_ℝ = ⟪z, e (d + k)⟫_ℝ := by
  dsimp only [basisTailShiftProj, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [inner_repr_symm]
  change e.repr z (d + k) = ⟪z, e (d + k)⟫_ℝ
  rw [e.repr_apply_apply, real_inner_comm]

omit [CompleteSpace H] in
theorem inner_basisTailShiftIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) (w : H) (n : ℕ) :
    ⟪basisTailShiftIncl e d w, e n⟫_ℝ = if d ≤ n then ⟪w, e (n - d)⟫_ℝ else 0 := by
  dsimp only [basisTailShiftIncl, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [inner_repr_symm]
  change ({m : ℕ | d ≤ m}.indicator (fun m ↦ e.repr w (m - d)) n) = _
  by_cases hn : d ≤ n
  · have hn' : n ∈ {m : ℕ | d ≤ m} := hn
    simp only [Set.indicator_of_mem hn', hn, ↓reduceIte, e.repr_apply_apply, real_inner_comm]
  · have hn' : n ∉ {m : ℕ | d ≤ m} := hn
    simp only [Set.indicator_of_notMem hn', hn, ↓reduceIte]

omit [CompleteSpace H] in
@[simp]
theorem basisTailShiftIncl_apply_basis (e : HilbertBasis ℕ ℝ H) (d : ℕ) (k : ℕ) :
    basisTailShiftIncl e d (e k) = e (d + k) := by
  apply eq_of_forall_inner_basis e
  intro n
  rw [inner_basisTailShiftIncl, orthonormal_iff_ite.1 e.orthonormal,
    orthonormal_iff_ite.1 e.orthonormal]
  by_cases hn : d ≤ n
  · simp only [hn, ↓reduceIte]
    by_cases hkn : k = n - d
    · have hdn : d + k = n := by omega
      simp [hkn, Nat.add_sub_of_le hn]
    · have hdn : d + k ≠ n := by omega
      simp [hkn, hdn]
  · have hdn : d + k ≠ n := by omega
    simp [hn, hdn]

omit [CompleteSpace H] in
@[simp]
theorem basisHeadProj_comp_basisTailShiftIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    basisHeadProj e d ∘L basisTailShiftIncl e d = 0 := by
  ext w i
  change (basisHeadProj e d (basisTailShiftIncl e d w)).ofLp i = 0
  rw [basisHeadProj_apply_ofLp, inner_basisTailShiftIncl]
  have hnot : ¬ d ≤ (i : ℕ) := not_le.2 i.isLt
  simp [hnot]

omit [CompleteSpace H] in
@[simp]
theorem basisTailShiftProj_comp_basisHeadIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    basisTailShiftProj e d ∘L basisHeadIncl e d = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply eq_of_forall_inner_basis e
  intro k
  rw [comp_apply, inner_basisTailShiftProj, zero_apply, inner_zero_left,
    basisHeadIncl_apply, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.1 e.orthonormal]
  have hne : (i : ℕ) ≠ d + k := by have := i.isLt; omega
  simp [hne]

omit [CompleteSpace H] in
@[simp]
theorem basisTailShiftProj_comp_basisTailShiftIncl (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    basisTailShiftProj e d ∘L basisTailShiftIncl e d = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro w
  apply eq_of_forall_inner_basis e
  intro k
  rw [comp_apply, id_apply, inner_basisTailShiftProj, inner_basisTailShiftIncl]
  have hle : d ≤ d + k := Nat.le_add_right d k
  have hsub : d + k - d = k := Nat.add_sub_cancel_left d k
  simp [hle, hsub]

omit [CompleteSpace H] in
theorem basisHeadIncl_add_basisTailShiftIncl_eq (e : HilbertBasis ℕ ℝ H) (d : ℕ) (z : H) :
    basisHeadIncl e d (basisHeadProj e d z) +
      basisTailShiftIncl e d (basisTailShiftProj e d z) = z := by
  apply eq_of_forall_inner_basis e
  intro n
  rw [inner_add_left, basisHeadIncl_apply, sum_inner, inner_basisTailShiftIncl]
  by_cases hn : n < d
  · have hnot : ¬ d ≤ n := not_le.2 hn
    simp only [hnot, ↓reduceIte, add_zero]
    let i₀ : Fin d := ⟨n, hn⟩
    have hterm : ∀ i : Fin d,
        ⟪(basisHeadProj e d z).ofLp i • e i, e n⟫_ℝ =
          if i = i₀ then ⟪z, e n⟫_ℝ else 0 := fun i ↦ by
      rw [basisHeadProj_apply_ofLp, inner_smul_left, RCLike.conj_to_real,
        orthonormal_iff_ite.1 e.orthonormal]
      by_cases hi : (i : ℕ) = n
      · have hfin : i = i₀ := Fin.ext hi
        subst hfin; simp [i₀]
      · have hfin : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
        simp [hi, hfin]
    simp_rw [hterm]
    simp
  · have hle : d ≤ n := le_of_not_gt hn
    simp only [hle, ↓reduceIte, inner_basisTailShiftProj, Nat.add_sub_of_le hle]
    have hsum0 : ∑ i : Fin d, ⟪(basisHeadProj e d z).ofLp i • e i, e n⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.1 e.orthonormal]
      have hne : (i : ℕ) ≠ n := by have := i.isLt; omega
      simp [hne]
    rw [hsum0, zero_add]

theorem adjoint_basisTailShiftProj (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    adjoint (basisTailShiftProj e d) = basisTailShiftIncl e d := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro z
  rw [adjoint_inner_right]
  have hrepr : HasSum (fun k : ℕ ↦ (e.repr w k) • e k) w := e.hasSum_repr w
  have hlhs :
      HasSum (fun k : ℕ ↦ (e.repr w k) * ⟪basisTailShiftProj e d z, e k⟫_ℝ)
        ⟪basisTailShiftProj e d z, w⟫_ℝ := by
    have h := (innerSL ℝ (basisTailShiftProj e d z)).hasSum hrepr
    refine h.congr_fun fun k ↦ ?_
    simp
  have hrhs :
      HasSum (fun k : ℕ ↦ (e.repr w k) * ⟪z, e (d + k)⟫_ℝ)
        ⟪z, basisTailShiftIncl e d w⟫_ℝ := by
    have h := ((innerSL ℝ z).comp (basisTailShiftIncl e d)).hasSum hrepr
    refine h.congr_fun fun k ↦ ?_
    simp [map_smul, basisTailShiftIncl_apply_basis]
  have heq : (fun k : ℕ ↦ (e.repr w k) * ⟪basisTailShiftProj e d z, e k⟫_ℝ) =
      fun k : ℕ ↦ (e.repr w k) * ⟪z, e (d + k)⟫_ℝ := by
    ext k; rw [inner_basisTailShiftProj]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-- Continuous linear equivalence splitting $H$ orthogonally into its first $d$ coordinates in
$\mathbb{R}^d$ and its shifted tail in $H$ along `e : HilbertBasis ℕ ℝ H`. -/
@[expose]
noncomputable def basisSplitCLE (e : HilbertBasis ℕ ℝ H) (d : ℕ) :
    H ≃L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × H) :=
  ContinuousLinearEquiv.equivOfInverse
    (inlL2 ∘L basisHeadProj e d + inrL2 ∘L basisTailShiftProj e d)
    (basisHeadIncl e d ∘L WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) H +
      basisTailShiftIncl e d ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) H)
    (fun z ↦ by
      simp [inlL2, inrL2, basisHeadIncl_add_basisTailShiftIncl_eq])
    (fun p ↦ by
      let u := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) H p
      let w := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) H p
      let z : H := basisHeadIncl e d u + basisTailShiftIncl e d w
      have h1 := congrArg (fun T ↦ T u) (basisHeadProj_comp_basisHeadIncl e d)
      have h2 := congrArg (fun T ↦ T w) (basisHeadProj_comp_basisTailShiftIncl e d)
      have h3 := congrArg (fun T ↦ T u) (basisTailShiftProj_comp_basisHeadIncl e d)
      have h4 := congrArg (fun T ↦ T w) (basisTailShiftProj_comp_basisTailShiftIncl e d)
      dsimp at h1 h2 h3 h4
      have hhead : basisHeadProj e d z = u := by
        dsimp [z]; rw [map_add, h1, h2, zero_apply, add_zero]
      have htail : basisTailShiftProj e d z = w := by
        dsimp [z]; rw [map_add, h3, h4, zero_apply, zero_add]
      change inlL2 (basisHeadProj e d z) + inrL2 (basisTailShiftProj e d z) = p
      rw [hhead, htail]
      apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × H)).injective
      ext <;> simp [u, w, inlL2, inrL2])

omit [CompleteSpace H] in
@[simp]
theorem basisSplitCLE_apply (e : HilbertBasis ℕ ℝ H) (d : ℕ) (z : H) :
    basisSplitCLE e d z = inlL2 (basisHeadProj e d z) + inrL2 (basisTailShiftProj e d z) := rfl

/-- If a bounded operator $A : H \toL[\mathbb{R}] F$ has
$\mathrm{range}(\mathrm{adjoint}\;A) \le \mathrm{span}\;\mathbb{R}\;\{e_k \mid k < d\}$, then $A$
vanishes on `basisTailShiftIncl e d` and factors through `basisHeadProj e d`. -/
theorem apply_eq_comp_basisHeadProj_of_range_adjoint_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : HilbertBasis ℕ ℝ H) (d : ℕ) (A : H →L[ℝ] F)
    (hrange : LinearMap.range (adjoint A : F →ₗ[ℝ] H) ≤
      Submodule.span ℝ (e '' {k : ℕ | k < d})) :
    ∀ z : H, A z = A (basisHeadIncl e d (basisHeadProj e d z)) := by
  intro z
  conv_lhs => rw [← basisHeadIncl_add_basisTailShiftIncl_eq e d z]
  rw [map_add]
  suffices htail : A (basisTailShiftIncl e d (basisTailShiftProj e d z)) = 0 by
    rw [htail, add_zero]
  apply ext_inner_right ℝ
  intro y
  rw [inner_zero_left, ← adjoint_inner_right]
  have hy_mem : adjoint A y ∈ Submodule.span ℝ (e '' {k : ℕ | k < d}) :=
    hrange ⟨y, rfl⟩
  have hw_perp : basisTailShiftIncl e d (basisTailShiftProj e d z) ∈
      (Submodule.span ℝ (e '' {k : ℕ | k < d}))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨k, hk, rfl⟩
    change k < d at hk
    rw [real_inner_comm, inner_basisTailShiftIncl]
    have hnot : ¬ d ≤ k := not_le.2 hk
    simp [hnot]
  exact Submodule.inner_left_of_mem_orthogonal hy_mem hw_perp

/-- Borel-measurable reconstruction `(ℕ → ℝ) → H` sending an $\ell^2$ coordinate sequence $s$ to
$\sum_{k=0}^\infty s_k e_k$ (and $0$ outside $\ell^2$). -/
noncomputable def seqToHilbert (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) : H :=
  @dite _ (Memℓp s 2) (Classical.propDecidable _)
    (fun hs ↦ e.repr.symm ⟨s, hs⟩)
    (fun _ ↦ 0)

omit [CompleteSpace H] in
theorem measurable_seqToHilbert [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H) :
    Measurable (seqToHilbert e) := by
  have hset : MeasurableSet {s : ℕ → ℝ | Memℓp s 2} := by
    have heq : {s : ℕ → ℝ | Memℓp s 2} =
        ⋃ M : ℕ, ⋂ N : ℕ, {s : ℕ → ℝ | ∑ k ∈ Finset.range N, (s k) ^ 2 ≤ (M : ℝ)} := by
      ext s
      have hmem : (s ∈ {s' : ℕ → ℝ | Memℓp s' 2}) ↔ Summable (fun k : ℕ ↦ (s k) ^ 2) := by
        change Memℓp s 2 ↔ _
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
        refine summable_congr fun k ↦ ?_
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [hmem]
      simp only [Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hsum
        obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, (s k) ^ 2)
        exact ⟨M, fun N ↦ (hsum.sum_le_tsum (Finset.range N)
          (fun k _ ↦ sq_nonneg (s k))).trans hM⟩
      · rintro ⟨M, hM⟩
        exact summable_of_sum_range_le (fun k ↦ sq_nonneg (s k)) hM
    rw [heq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
    have hcont : Continuous (fun s : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, (s k) ^ 2) := by fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  let fn : ℕ → (ℕ → ℝ) → H := fun N s ↦
    {s' : ℕ → ℝ | Memℓp s' 2}.indicator (fun s' ↦ ∑ k ∈ Finset.range N, s' k • e k) s
  have hfn_meas : ∀ N, Measurable (fn N) := fun N ↦ by
    refine Measurable.indicator ?_ hset
    have hcont : Continuous (fun s' : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, s' k • e k) := by fun_prop
    exact hcont.measurable
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.2 fun s ↦ ?_)
  by_cases hs : Memℓp s 2
  · have hs' : s ∈ {s' : ℕ → ℝ | Memℓp s' 2} := hs
    have hfn_eq : (fun N ↦ fn N s) = fun N ↦ ∑ k ∈ Finset.range N, s k • e k := by
      ext N; simp [fn, Set.indicator_of_mem hs']
    have htarget : seqToHilbert e s = e.repr.symm ⟨s, hs⟩ := by
      unfold seqToHilbert; exact dite_eq_left hs
    rw [hfn_eq, htarget]
    have hhas : HasSum (fun k : ℕ ↦ s k • e k) (e.repr.symm ⟨s, hs⟩) := by
      have := e.hasSum_repr (e.repr.symm ⟨s, hs⟩)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      exact this
    exact hhas.tendsto_sum_nat
  · have hs' : s ∉ {s' : ℕ → ℝ | Memℓp s' 2} := hs
    have hfn_eq : (fun N ↦ fn N s) = fun _ ↦ (0 : H) := by
      ext N; simp [fn, Set.indicator_of_notMem hs']
    have htarget : seqToHilbert e s = 0 := by
      unfold seqToHilbert; exact dite_eq_right hs
    rw [hfn_eq, htarget]
    exact tendsto_const_nhds

omit [CompleteSpace H] in
theorem seqToHilbert_inner_tail (e : HilbertBasis ℕ ℝ H) (d : ℕ) (z : H) :
    seqToHilbert e (fun k : ℕ ↦ ⟪z, e (d + k)⟫_ℝ) = basisTailShiftProj e d z := by
  have hseq : (fun k : ℕ ↦ ⟪z, e (d + k)⟫_ℝ) =
      fun k : ℕ ↦ e.repr (basisTailShiftProj e d z) k := by
    ext k
    rw [e.repr_apply_apply, real_inner_comm _ (e k), inner_basisTailShiftProj]
  rw [hseq]
  have hs : Memℓp (fun k : ℕ ↦ e.repr (basisTailShiftProj e d z) k) 2 :=
    lp.memℓp (e.repr (basisTailShiftProj e d z))
  unfold seqToHilbert
  rw [dite_eq_left hs]
  have hlp : (⟨fun k ↦ e.repr (basisTailShiftProj e d z) k, hs⟩ : ℓ^2(ℕ, ℝ)) =
      e.repr (basisTailShiftProj e d z) := by
    ext k; rfl
  rw [hlp, LinearIsometryEquiv.symm_apply_apply]

end HilbertBasisExtension

end Papers.arxiv_2101_07108
