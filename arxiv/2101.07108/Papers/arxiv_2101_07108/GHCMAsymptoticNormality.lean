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

public import Papers.arxiv_2101_07108.GHCMEmpCovConsistency

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# GHCM Asymptotic Normality and Covariance Estimation (Theorem 2, §4.1 & §C.2.2)

Formalization of **Theorem 2 (`thm:asymptotic normality and covariance estimation`,
`article.tex:719–739, 3056–3171`)** of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108
/-! ## 2. Arbitrary-Measurable-Space Conditional-Independence Verification (`article.tex:3058`) -/

section NullCondIndepVerification

private lemma integrable_bdd_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ} (hg : Integrable g P) (hf : AEStronglyMeasurable f P)
    (hfb : ∀ᵐ ω ∂P, |f ω| ≤ c) : Integrable (fun ω ↦ f ω * g ω) P :=
  (hg.norm.const_mul (max c 0)).mono' (hf.mul hg.aestronglyMeasurable)
    (hfb.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul (hω.trans (le_max_left c 0)) le_rfl (abs_nonneg _) (le_max_right c 0))

private lemma condExp_indicator_abs_le_one {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {S : Set Ω} (hS : MeasurableSet[m₀] S) :
    ∀ᵐ ω ∂P, |P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ω| ≤ 1 := by
  have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const (1 : ℝ)).indicator hS
  have h1 : P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P] P[(fun _ ↦ (1 : ℝ)) | m] :=
    condExp_mono hint (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ S <;> simp [h])
  have h2 : P[(fun _ ↦ (-1 : ℝ)) | m] ≤ᵐ[P] P[S.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_mono (integrable_const (-1 : ℝ)) hint
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ S <;> simp [h])
  have hc1 : P[(fun _ ↦ (1 : ℝ)) | m] = fun _ ↦ (1 : ℝ) := condExp_const (μ := P) hm (1 : ℝ)
  have hc2 : P[(fun _ ↦ (-1 : ℝ)) | m] = fun _ ↦ (-1 : ℝ) := condExp_const (μ := P) hm (-1 : ℝ)
  filter_upwards [h1, h2] with ω hle1 hle2
  rw [hc1] at hle1
  rw [hc2] at hle2
  exact abs_le.2 ⟨hle2, hle1⟩

private lemma setIntegral_ce_indicator_prod_YZ {Ω X₀ Y₀ Z₀ : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : CondIndepRV P X Y Z)
    {A : Set X₀} (hA : MeasurableSet A) {B : Set Z₀} (hB : MeasurableSet B)
    {E : Set (Y₀ × Z₀)} (hE : MeasurableSet E) :
    ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        ((fun ω' ↦ (Y ω', Z ω')) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
        ((fun ω' ↦ (Y ω', Z ω')) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
  have hmZ : mZ.comap Z ≤ m₀ := hZ.comap_le
  have hB_meas : MeasurableSet (Z ⁻¹' B) := hZ hB
  have hce_sm : AEStronglyMeasurable
      (P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z]) P :=
    (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
  have hce_bdd : ∀ᵐ ω ∂P, |P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω| ≤ 1 :=
    condExp_indicator_abs_le_one P hmZ (hX hA)
  let Φ : Ω → Y₀ × Z₀ := fun ω ↦ (Y ω, Z ω)
  have hΦ : Measurable Φ := hY.prodMk hZ
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ ↦ ∫ ω in Z ⁻¹' B,
        P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
        (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨G, hG, B', hB', rfl⟩
    have hBB'_mZ : MeasurableSet[mZ.comap Z] (Z ⁻¹' (B ∩ B')) := ⟨B ∩ B', hB.inter hB', rfl⟩
    have hBB'_meas : MeasurableSet (Z ⁻¹' (B ∩ B')) := hZ (hB.inter hB')
    have hB'_meas : MeasurableSet (Z ⁻¹' B') := hZ hB'
    have hlhs : ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' (G ×ˢ B')).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' (B ∩ B'),
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [Set.preimage_inter, Set.inter_comm (Z ⁻¹' B), ← Measure.restrict_restrict hB'_meas,
        ← integral_indicator hB'_meas]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      dsimp only [Φ]
      by_cases hy : Y ω ∈ G <;> by_cases hz : Z ω ∈ B' <;> simp [Set.mem_preimage, hy, hz]
    have hrhs : ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Φ ⁻¹' (G ×ˢ B')).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' (B ∩ B'), (X ⁻¹' A ∩ Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [Set.preimage_inter, Set.inter_comm (Z ⁻¹' B), ← Measure.restrict_restrict hB'_meas,
        ← integral_indicator hB'_meas]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      dsimp only [Φ]
      by_cases hx : X ω ∈ A <;> by_cases hy : Y ω ∈ G <;> by_cases hz : Z ω ∈ B' <;>
        simp [Set.mem_preimage, hx, hy, hz]
    rw [hlhs, hrhs]
    have hG_int : Integrable ((Y ⁻¹' G).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hY hG)
    have hceG_int : Integrable
        (fun ω ↦ P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      integrable_bdd_mul_real hG_int hce_sm hce_bdd
    have hpull := condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      hceG_int hG_int
    have hci := hCI.condExp_indicator_inter hA hG
    have hae : P[(fun ω ↦ P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) ω) | mZ.comap Z] =ᵐ[P]
        P[(X ⁻¹' A ∩ Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] := by
      filter_upwards [hpull, hci] with ω h1 h2
      dsimp only [Pi.mul_apply] at h1
      exact h1.trans h2.symm
    have hAG_int : Integrable ((X ⁻¹' A ∩ Y ⁻¹' G).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator ((hX hA).inter (hY hG))
    rw [← setIntegral_condExp hmZ hceG_int hBB'_mZ,
      setIntegral_congr_ae hBB'_meas (hae.mono fun ω hω _ ↦ hω),
      setIntegral_condExp hmZ hAG_int hBB'_mZ]
  · intro U hU ih
    have hU_m : MeasurableSet (Φ ⁻¹' U) := hΦ hU
    have hA_int : Integrable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hX hA)
    have huniv : ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      setIntegral_condExp hmZ hA_int ⟨B, hB, rfl⟩
    have hlhs_add : ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P +
        ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' Uᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω ∂P := by
      have hi1 := (integrable_bdd_mul_real ((integrable_const (1 : ℝ)).indicator hU_m)
        hce_sm hce_bdd).integrableOn (s := Z ⁻¹' B)
      have hi2 := (integrable_bdd_mul_real ((integrable_const (1 : ℝ)).indicator (hΦ hU.compl))
        hce_sm hce_bdd).integrableOn (s := Z ⁻¹' B)
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      by_cases hw : Φ ω ∈ U <;> simp [Set.mem_preimage, hw]
    have hrhs_add : ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Φ ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂P +
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Φ ⁻¹' Uᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      have hi1 := (integrable_bdd_mul_real (c := 1) ((integrable_const (1 : ℝ)).indicator hU_m)
        hA_int.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by by_cases h : X ω ∈ A <;> simp [Set.mem_preimage, h]))
        |>.integrableOn (s := Z ⁻¹' B)
      have hi2 := (integrable_bdd_mul_real (c := 1)
        ((integrable_const (1 : ℝ)).indicator (hΦ hU.compl))
        hA_int.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by by_cases h : X ω ∈ A <;> simp [Set.mem_preimage, h]))
        |>.integrableOn (s := Z ⁻¹' B)
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      by_cases hx : X ω ∈ A <;> by_cases hw : Φ ω ∈ U <;> simp [Set.mem_preimage, hx, hw]
    linarith
  · intro U hdisj hU ih
    have hlhs_u : ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∑' i, ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            (Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      have hrw : ∀ V : Set (Y₀ × Z₀), MeasurableSet V →
          ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              (Φ ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in Φ ⁻¹' V, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω
              ∂(P.restrict (Z ⁻¹' B)) := fun V hV ↦ by
        rw [← integral_indicator (hΦ hV)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hw : Φ ω ∈ V <;> simp [Set.mem_preimage, hw]
      rw [hrw _ (MeasurableSet.iUnion hU), Set.preimage_iUnion,
        integral_iUnion (fun i ↦ hΦ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Φ)
          integrable_condExp.integrableOn.integrableOn]
      exact tsum_congr fun i ↦ (hrw (U i) (hU i)).symm
    have hrhs_u : ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Φ ⁻¹' (⋃ i, U i)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∑' i, ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
            (Φ ⁻¹' U i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      have hAi : Integrable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator (hX hA)
      have hrw : ∀ V : Set (Y₀ × Z₀), MeasurableSet V →
          ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
              (Φ ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in Φ ⁻¹' V, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω
              ∂(P.restrict (Z ⁻¹' B)) := fun V hV ↦ by
        rw [← integral_indicator (hΦ hV)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hw : Φ ω ∈ V <;> simp [Set.mem_preimage, hw]
      rw [hrw _ (MeasurableSet.iUnion hU), Set.preimage_iUnion,
        integral_iUnion (fun i ↦ hΦ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Φ)
          hAi.integrableOn.integrableOn]
      exact tsum_congr fun i ↦ (hrw (U i) (hU i)).symm
    rw [hlhs_u, hrhs_u]; exact tsum_congr ih

private lemma setIntegral_ce_indicator_comp_YZ {Ω X₀ Y₀ Z₀ : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : CondIndepRV P X Y Z)
    {A : Set X₀} (hA : MeasurableSet A) {B : Set Z₀} (hB : MeasurableSet B)
    {ψ : Y₀ × Z₀ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun ω ↦ ψ (Y ω, Z ω)) P) :
    ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        ψ (Y ω, Z ω) ∂P =
      ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * ψ (Y ω, Z ω) ∂P := by
  have hmZ : mZ.comap Z ≤ m₀ := hZ.comap_le
  have hB_meas : MeasurableSet (Z ⁻¹' B) := hZ hB
  have hce_sm : AEStronglyMeasurable
      (P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z]) P :=
    (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
  have hce_bdd : ∀ᵐ ω ∂P, |P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω| ≤ 1 :=
    condExp_indicator_abs_le_one P hmZ (hX hA)
  let Φ : Ω → Y₀ × Z₀ := fun ω ↦ (Y ω, Z ω)
  have hΦ : Measurable Φ := hY.prodMk hZ
  have hind_E : ∀ E : Set (Y₀ × Z₀), MeasurableSet E →
      ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
          (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    fun _ hE ↦ setIntegral_ce_indicator_prod_YZ hX hY hZ hCI hA hB hE
  -- Step 2: Bounded nonnegative measurable `φ : Y₀ × Z₀ → ℝ` via dyadic Riemann sums
  have hbdd_nn : ∀ (φ : Y₀ × Z₀ → ℝ) (N : ℕ), Measurable φ →
      (∀ p, 0 ≤ φ p ∧ φ p ≤ (N : ℝ)) →
      ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          φ (Y ω, Z ω) ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * φ (Y ω, Z ω) ∂P := by
    intro φ N hφ_m hφ_bd
    let E_mk : ℕ → ℕ → Set (Y₀ × Z₀) := fun m k ↦
      {p | ((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) ≤ φ p}
    let s_seq : ℕ → Y₀ × Z₀ → ℝ := fun m p ↦
      ∑ k ∈ Finset.range ((N + 1) * 2 ^ m),
        ((2 ^ m : ℝ)⁻¹) * (E_mk m k).indicator (fun _ ↦ (1 : ℝ)) p
    have hEmk : ∀ m k, MeasurableSet (E_mk m k) := fun m k ↦
      measurableSet_le measurable_const hφ_m
    have hs_eq : ∀ m,
        ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
            s_seq m (Y ω, Z ω) ∂P =
          ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * s_seq m (Y ω, Z ω) ∂P :=
      fun m ↦ by
        have hl : (fun ω ↦ P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
              s_seq m (Y ω, Z ω)) =
            fun ω ↦ ∑ k ∈ Finset.range ((N + 1) * 2 ^ m), ((2 ^ m : ℝ)⁻¹) *
              (P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
                (Φ ⁻¹' E_mk m k).indicator (fun _ ↦ (1 : ℝ)) ω) := by
          ext ω; dsimp only [s_seq, Φ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h : (Y ω, Z ω) ∈ E_mk m k <;> simp [Set.mem_preimage, h]; ring
        have hr : (fun ω ↦ (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * s_seq m (Y ω, Z ω)) =
            fun ω ↦ ∑ k ∈ Finset.range ((N + 1) * 2 ^ m), ((2 ^ m : ℝ)⁻¹) *
              ((X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
                (Φ ⁻¹' E_mk m k).indicator (fun _ ↦ (1 : ℝ)) ω) := by
          ext ω; dsimp only [s_seq, Φ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h : (Y ω, Z ω) ∈ E_mk m k <;> simp [Set.mem_preimage, h]; ring
        rw [hl, hr,
          integral_finsetSum _ (fun k _ ↦ ((integrable_bdd_mul_real
            ((integrable_const (1 : ℝ)).indicator (hΦ (hEmk m k))) hce_sm hce_bdd).const_mul _)
            |>.integrableOn),
          integral_finsetSum _ (fun k _ ↦ ((integrable_bdd_mul_real (c := 1)
            ((integrable_const (1 : ℝ)).indicator (hΦ (hEmk m k)))
            ((integrable_const (1 : ℝ)).indicator (hX hA)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by by_cases h : X ω ∈ A <;> simp [Set.mem_preimage, h]))
            |>.const_mul _).integrableOn)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_const_mul, hind_E (E_mk m k) (hEmk m k)]
    have hs_val : ∀ m p, s_seq m p = (Nat.floor (φ p * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) :=
      fun m p ↦ by
        have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
        let q := Nat.floor (φ p * (2 ^ m : ℝ))
        have hq_le : q ≤ (N + 1) * 2 ^ m :=
          Nat.floor_le_of_le (by push_cast; nlinarith [(hφ_bd p).2])
        have hfilt : (Finset.range ((N + 1) * 2 ^ m)).filter (fun k ↦ p ∈ E_mk m k) =
            Finset.range q := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, E_mk, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hle⟩
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ φ p * (2 ^ m : ℝ) := (div_le_iff₀ h2m_pos).1 hle
            have h2 : k + 1 ≤ q :=
              (Nat.le_floor_iff (mul_nonneg (hφ_bd p).1 h2m_pos.le)).2 h1
            omega
          · intro hkq
            refine ⟨by omega, (div_le_iff₀ h2m_pos).2 ?_⟩
            have h1 : (q : ℝ) ≤ φ p * (2 ^ m : ℝ) :=
              Nat.floor_le (mul_nonneg (hφ_bd p).1 h2m_pos.le)
            have h2 : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show k + 1 ≤ q by omega)
            exact h2.trans h1
        have hsum_eq : (∑ _x ∈ (Finset.range ((N + 1) * 2 ^ m)).filter (fun k ↦ p ∈ E_mk m k),
            (1 : ℝ)) = (q : ℝ) := by
          rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hind_sum : (∑ k ∈ Finset.range ((N + 1) * 2 ^ m),
            (E_mk m k).indicator (fun _ ↦ (1 : ℝ)) p) =
            ∑ _k ∈ (Finset.range ((N + 1) * 2 ^ m)).filter (fun k ↦ p ∈ E_mk m k), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : p ∈ E_mk m k <;> simp [hk]
        dsimp only [s_seq]
        rw [← Finset.mul_sum, hind_sum, hsum_eq, div_eq_inv_mul]
    have hs_bd : ∀ m p, 0 ≤ s_seq m p ∧ s_seq m p ≤ φ p := fun m p ↦ by
      rw [hs_val m p]
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      refine ⟨by positivity, (div_le_iff₀ h2m_pos).2 ?_⟩
      exact Nat.floor_le (mul_nonneg (hφ_bd p).1 h2m_pos.le)
    have hs_tendsto : ∀ p, Tendsto (fun m ↦ s_seq m p) atTop (𝓝 (φ p)) := fun p ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpow_lim : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      filter_upwards [(Metric.tendsto_nhds.1 hpow_lim) ε hε] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hs_bd m p).2), hs_val m p]
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hlt1 : φ p * (2 ^ m : ℝ) < (Nat.floor (φ p * (2 ^ m : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiff : φ p - (Nat.floor (φ p * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) < ((2 : ℝ)⁻¹) ^ m := by
        rw [inv_pow, ← one_div, lt_div_iff₀ h2m_pos, sub_mul, div_mul_cancel₀ _ h2m_pos.ne']
        linarith
      exact hdiff.trans hm
    have hs_meas : ∀ m, Measurable (fun ω ↦ s_seq m (Y ω, Z ω)) := fun m ↦
      Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((measurable_const.indicator (hEmk m k)).comp hΦ)
    have hl_lim : Tendsto
        (fun m ↦ ∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω * s_seq m (Y ω, Z ω) ∂P)
        atTop (𝓝 (∫ ω in Z ⁻¹' B,
          P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω * φ (Y ω, Z ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ))
        (fun m ↦ (hce_sm.mul (hs_meas m).aestronglyMeasurable).restrict)
        integrableOn_const
        (fun m ↦ (ae_restrict_of_ae hce_bdd).mono fun ω hω ↦ ?_)
        (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul (hs_tendsto (Y ω, Z ω)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_bd m _).1]
      calc |P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω| * s_seq m (Y ω, Z ω)
          ≤ 1 * (N : ℝ) :=
            mul_le_mul hω ((hs_bd m _).2.trans (hφ_bd _).2) (hs_bd m _).1 zero_le_one
        _ = (N : ℝ) := one_mul _
    have hr_lim : Tendsto
        (fun m ↦ ∫ ω in Z ⁻¹' B,
          (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * s_seq m (Y ω, Z ω) ∂P)
        atTop (𝓝 (∫ ω in Z ⁻¹' B,
          (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * φ (Y ω, Z ω) ∂P)) := by
      have hA_asm : AEStronglyMeasurable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
        (measurable_const.indicator (hX hA)).aestronglyMeasurable
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ))
        (fun m ↦ (hA_asm.mul (hs_meas m).aestronglyMeasurable).restrict)
        integrableOn_const
        (fun m ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul (hs_tendsto (Y ω, Z ω)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_bd m _).1]
      have hA1 : |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
      calc |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| * s_seq m (Y ω, Z ω)
          ≤ 1 * (N : ℝ) :=
            mul_le_mul hA1 ((hs_bd m _).2.trans (hφ_bd _).2) (hs_bd m _).1 zero_le_one
        _ = (N : ℝ) := one_mul _
    exact tendsto_nhds_unique hl_lim (hr_lim.congr fun m ↦ (hs_eq m).symm)
  -- Step 3: General integrable `ψ(Y, Z)` via truncation `ψ_N⁺ - ψ_N⁻` and DCT
  let ψ_pos : ℕ → Y₀ × Z₀ → ℝ := fun N p ↦ min (N : ℝ) (max 0 (ψ p))
  let ψ_neg : ℕ → Y₀ × Z₀ → ℝ := fun N p ↦ min (N : ℝ) (max 0 (-ψ p))
  have htrunc_eq : ∀ N,
      ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          (ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)) ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
          (ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)) ∂P := fun N ↦ by
    have hpm : Measurable (ψ_pos N) := measurable_const.min (measurable_const.max hψ_meas)
    have hnm : Measurable (ψ_neg N) := measurable_const.min (measurable_const.max hψ_meas.neg)
    have hp_bd : ∀ p, 0 ≤ ψ_pos N p ∧ ψ_pos N p ≤ (N : ℝ) := fun p ↦
      ⟨le_min (Nat.cast_nonneg N) (le_max_left 0 _), min_le_left _ _⟩
    have hn_bd : ∀ p, 0 ≤ ψ_neg N p ∧ ψ_neg N p ≤ (N : ℝ) := fun p ↦
      ⟨le_min (Nat.cast_nonneg N) (le_max_left 0 _), min_le_left _ _⟩
    have hp_i : Integrable (fun ω ↦ ψ_pos N (Y ω, Z ω)) P :=
      Integrable.of_bound (hpm.comp hΦ).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_bd _).1]; exact (hp_bd _).2)
    have hn_i : Integrable (fun ω ↦ ψ_neg N (Y ω, Z ω)) P :=
      Integrable.of_bound (hnm.comp hΦ).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hn_bd _).1]; exact (hn_bd _).2)
    have hA_i : Integrable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hX hA)
    have hA_bd : ∀ᵐ ω ∂P, |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 :=
      Eventually.of_forall fun ω ↦ by by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
    simp_rw [mul_sub]
    rw [integral_sub (integrable_bdd_mul_real hp_i hce_sm hce_bdd).integrableOn
        (integrable_bdd_mul_real hn_i hce_sm hce_bdd).integrableOn,
      integral_sub (integrable_bdd_mul_real hp_i hA_i.aestronglyMeasurable hA_bd).integrableOn
        (integrable_bdd_mul_real hn_i hA_i.aestronglyMeasurable hA_bd).integrableOn,
      hbdd_nn (ψ_pos N) N hpm hp_bd, hbdd_nn (ψ_neg N) N hnm hn_bd]
  have hpt_abs : ∀ N p, |ψ_pos N p - ψ_neg N p| ≤ |ψ p| := fun N p ↦ by
    dsimp only [ψ_pos, ψ_neg]
    rcases le_or_gt 0 (ψ p) with h0 | h0
    · have h1 : max 0 (ψ p) = ψ p := max_eq_right h0
      have h2 : max 0 (-ψ p) = 0 := max_eq_left (by linarith)
      rw [h1, h2, min_eq_right (Nat.cast_nonneg N), sub_zero, abs_of_nonneg h0,
        abs_of_nonneg (le_min (Nat.cast_nonneg N) h0)]
      exact min_le_right _ _
    · have h1 : max 0 (ψ p) = 0 := max_eq_left h0.le
      have h2 : max 0 (-ψ p) = -ψ p := max_eq_right (by linarith)
      rw [h1, h2, min_eq_right (Nat.cast_nonneg N), zero_sub, abs_neg, abs_of_neg h0,
        abs_of_nonneg (le_min (Nat.cast_nonneg N) (by linarith))]
      exact min_le_right _ _
  have hpt_lim : ∀ p, Tendsto (fun N ↦ ψ_pos N p - ψ_neg N p) atTop (𝓝 (ψ p)) := fun p ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil |ψ p|)] with N hN
    have hle : |ψ p| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    dsimp only [ψ_pos, ψ_neg]
    rcases le_or_gt 0 (ψ p) with h0 | h0
    · rw [abs_of_nonneg h0] at hle
      rw [max_eq_right h0, max_eq_left (by linarith), min_eq_right hle,
        min_eq_right (Nat.cast_nonneg N), sub_zero]
    · rw [abs_of_neg h0] at hle
      rw [max_eq_left h0.le, max_eq_right (by linarith), min_eq_right (Nat.cast_nonneg N),
        min_eq_right hle, zero_sub, neg_neg]
  have htr_meas : ∀ N, Measurable (fun ω ↦ ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)) := fun N ↦
    ((measurable_const.min (measurable_const.max hψ_meas)).sub
      (measurable_const.min (measurable_const.max hψ_meas.neg))).comp hΦ
  have hl_lim : Tendsto
      (fun N ↦ ∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        (ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)) ∂P)
      atTop (𝓝 (∫ ω in Z ⁻¹' B, P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        ψ (Y ω, Z ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |ψ (Y ω, Z ω)|)
      (fun N ↦ (hce_sm.mul (htr_meas N).aestronglyMeasurable).restrict)
      hψ_int.norm.integrableOn
      (fun N ↦ (ae_restrict_of_ae hce_bdd).mono fun ω hω ↦ ?_)
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul (hpt_lim (Y ω, Z ω)))
    rw [Real.norm_eq_abs, abs_mul]
    calc |P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω| *
            |ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)|
        ≤ 1 * |ψ (Y ω, Z ω)| := mul_le_mul hω (hpt_abs N _) (abs_nonneg _) zero_le_one
      _ = |ψ (Y ω, Z ω)| := one_mul _
  have hr_lim : Tendsto
      (fun N ↦ ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
        (ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)) ∂P)
      atTop (𝓝 (∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
        ψ (Y ω, Z ω) ∂P)) := by
    have hA_asm : AEStronglyMeasurable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
      (measurable_const.indicator (hX hA)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |ψ (Y ω, Z ω)|)
      (fun N ↦ (hA_asm.mul (htr_meas N).aestronglyMeasurable).restrict)
      hψ_int.norm.integrableOn
      (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul (hpt_lim (Y ω, Z ω)))
    rw [Real.norm_eq_abs, abs_mul]
    have hA1 : |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
    calc |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| *
            |ψ_pos N (Y ω, Z ω) - ψ_neg N (Y ω, Z ω)|
        ≤ 1 * |ψ (Y ω, Z ω)| := mul_le_mul hA1 (hpt_abs N _) (abs_nonneg _) zero_le_one
      _ = |ψ (Y ω, Z ω)| := one_mul _
  exact tendsto_nhds_unique hl_lim (hr_lim.congr fun N ↦ (htrunc_eq N).symm)

/-- Under `CondIndepRV P X Y Z`, for any integrable measurable function $\psi(Y, Z)$, conditioning
on $(X, Z)$ reduces almost surely to conditioning on $Z$ alone. -/
theorem condExp_comp_YZ_given_ZX {Ω X₀ Y₀ Z₀ : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : CondIndepRV P X Y Z)
    {ψ : Y₀ × Z₀ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun ω ↦ ψ (Y ω, Z ω)) P) :
    P[(fun ω ↦ ψ (Y ω, Z ω)) |
        MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[P]
      P[(fun ω ↦ ψ (Y ω, Z ω)) | mZ.comap Z] := by
  have hmZ : mZ.comap Z ≤ m₀ := hZ.comap_le
  have hmXZ : MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance ≤ m₀ :=
    (hX.prodMk hZ).comap_le
  have hmZ_le : mZ.comap Z ≤ MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance := by
    have hsnd : Z = Prod.snd ∘ (fun ω ↦ (X ω, Z ω)) := rfl
    conv_lhs => rw [hsnd]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmXZ hψ_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hmZ_le).aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨T, hT, rfl⟩
  let Ψ : Ω → X₀ × Z₀ := fun ω ↦ (X ω, Z ω)
  have hΨ : Measurable Ψ := hX.prodMk hZ
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ ↦ ∫ ω in Ψ ⁻¹' U, P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω ∂P =
      ∫ ω in Ψ ⁻¹' U, ψ (Y ω, Z ω) ∂P)
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ T hT
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA_meas : MeasurableSet (X ⁻¹' A) := hX hA
    have hB_meas : MeasurableSet (Z ⁻¹' B) := hZ hB
    have hB_mZ : MeasurableSet[mZ.comap Z] (Z ⁻¹' B) := ⟨B, hB, rfl⟩
    have hlhs : ∫ ω in Ψ ⁻¹' (A ×ˢ B), P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
          P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω ∂P := by
      have hpre : Ψ ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ Z ⁻¹' B := rfl
      rw [hpre, ← Measure.restrict_restrict hA_meas, ← integral_indicator hA_meas]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
    have hrhs : ∫ ω in Ψ ⁻¹' (A ×ˢ B), ψ (Y ω, Z ω) ∂P =
        ∫ ω in Z ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * ψ (Y ω, Z ω) ∂P := by
      have hpre : Ψ ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ Z ⁻¹' B := rfl
      rw [hpre, ← Measure.restrict_restrict hA_meas, ← integral_indicator hA_meas]
      refine setIntegral_congr_fun hB_meas fun ω _ ↦ ?_
      by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
    rw [hlhs, hrhs]
    have hA_int : Integrable ((X ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hA_bd : ∀ᵐ ω ∂P, |(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 :=
      Eventually.of_forall fun ω ↦ by by_cases hx : X ω ∈ A <;> simp [Set.mem_preimage, hx]
    have hprod1 : Integrable (fun ω ↦ (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
        P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω) P :=
      integrable_bdd_mul_real integrable_condExp hA_int.aestronglyMeasurable hA_bd
    have hpull1 := condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
      hprod1 hA_int
    have hce_sm : AEStronglyMeasurable
        (P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z]) P :=
      (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
    have hce_bdd := condExp_indicator_abs_le_one P hmZ hA_meas
    have hprod2 : Integrable (fun ω ↦
        P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω * ψ (Y ω, Z ω)) P :=
      integrable_bdd_mul_real hψ_int hce_sm hce_bdd
    have hpull2 := condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      hprod2 hψ_int
    have hae : P[(fun ω ↦ (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
          P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω) | mZ.comap Z] =ᵐ[P]
        P[(fun ω ↦ P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
          ψ (Y ω, Z ω)) | mZ.comap Z] := by
      filter_upwards [hpull1, hpull2] with ω h1 h2
      dsimp only [Pi.mul_apply] at h1 h2
      exact h1.trans h2.symm
    rw [← setIntegral_condExp hmZ hprod1 hB_mZ,
      setIntegral_congr_ae hB_meas (hae.mono fun ω hω _ ↦ hω),
      setIntegral_condExp hmZ hprod2 hB_mZ]
    exact setIntegral_ce_indicator_comp_YZ hX hY hZ hCI hA hB hψ_meas hψ_int
  · intro U hU ih
    have hU_m : MeasurableSet (Ψ ⁻¹' U) := hΨ hU
    have huniv : ∫ ω, P[(fun ω' ↦ ψ (Y ω', Z ω')) | mZ.comap Z] ω ∂P =
        ∫ ω, ψ (Y ω, Z ω) ∂P := integral_condExp hmZ
    have hc1 := integral_add_compl hU_m
      (integrable_condExp (μ := P) (m := mZ.comap Z) (f := fun ω ↦ ψ (Y ω, Z ω)))
    have hc2 := integral_add_compl hU_m hψ_int
    change ∫ ω in (Ψ ⁻¹' U)ᶜ, _ ∂P = ∫ ω in (Ψ ⁻¹' U)ᶜ, _ ∂P
    linarith
  · intro U hdisj hU ih
    rw [Set.preimage_iUnion,
      integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
        integrable_condExp.integrableOn,
      integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
        hψ_int.integrableOn]
    exact tsum_congr ih

/-- Under conditional independence $X \perp\!\!\!\perp Y \mid Z$ ($P \in \mathcal{P}_0$), the
expected outer-product residual operator vanishes:
$\mathscr{K}_P = \mathbb{E}_P[\varepsilon_P \otimes \xi_P] = 0$. -/
theorem ghcmExpCondCov_eq_zero_of_condIndep {Ω Z₀ H_X H_Y : Type*}
    [MeasurableSpace Ω] [mZ : MeasurableSpace Z₀]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H_X} {Y : Ω → H_Y} {Z : Ω → Z₀}
    {f_P : Z₀ → H_X} {g_P : Z₀ → H_Y}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hfP : Measurable f_P) (hgP : Measurable g_P)
    (hCI : CondIndepRV P X Y Z)
    (hξ_lp1 : Integrable (fun ω ↦ Y ω - g_P (Z ω)) P)
    (hξ_ce : P[(fun ω ↦ Y ω - g_P (Z ω)) | mZ.comap Z] =ᵐ[P] 0)
    (hW_int : Integrable (fun ω ↦ hsOuter (X ω - f_P (Z ω)) (Y ω - g_P (Z ω))) P) :
    ghcmExpCondCov P (fun ω ↦ X ω - f_P (Z ω)) (fun ω ↦ Y ω - g_P (Z ω)) = 0 := by
  let ε : Ω → H_X := fun ω ↦ X ω - f_P (Z ω)
  let ξ : Ω → H_Y := fun ω ↦ Y ω - g_P (Z ω)
  apply HSOp.ext_op
  refine ContinuousLinearMap.ext fun u ↦ _root_.ext_inner_right ℝ fun v ↦ ?_
  rw [HSOp.op_zero, zero_apply, inner_zero_left, ← inner_hsOuter_right]
  let φ_uv : HSOp H_X H_Y →L[ℝ] ℝ := innerSL ℝ (hsOuter u v)
  rw [real_inner_comm (hsOuter u v)]
  change φ_uv (∫ ω, hsOuter (ε ω) (ξ ω) ∂P) = 0
  rw [← φ_uv.integral_comp_comm hW_int]
  have hfn : (fun ω ↦ φ_uv (hsOuter (ε ω) (ξ ω))) = fun ω ↦ ⟪u, ε ω⟫_ℝ * ⟪v, ξ ω⟫_ℝ := by
    ext ω; dsimp only [φ_uv]; rw [innerSL_apply_apply, inner_hsOuter]
  rw [hfn]
  have hmZ : mZ.comap Z ≤ ‹MeasurableSpace Ω› := hZ.comap_le
  have hmXZ : MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hX.prodMk hZ).comap_le
  let ψ_v : H_Y × Z₀ → ℝ := fun p ↦ ⟪v, p.1 - g_P p.2⟫_ℝ
  have hψ_m : Measurable ψ_v :=
    (innerSL ℝ v).continuous.measurable.comp (measurable_fst.sub (hgP.comp measurable_snd))
  have hψ_i : Integrable (fun ω ↦ ψ_v (Y ω, Z ω)) P := (innerSL ℝ v).integrable_comp hξ_lp1
  have hce_v_zero : P[(fun ω ↦ ψ_v (Y ω, Z ω)) | mZ.comap Z] =ᵐ[P] 0 := by
    have h1 := ((innerSL ℝ v).comp_condExp_comm (m := mZ.comap Z) hξ_lp1).symm
    filter_upwards [h1, hξ_ce] with ω hω1 hω2
    dsimp only [Function.comp_apply, Pi.zero_apply] at hω1 hω2 ⊢
    exact hω1.trans (by rw [hω2, map_zero])
  have hce_XZ_zero : P[(fun ω ↦ ψ_v (Y ω, Z ω)) |
      MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[P] 0 :=
    (condExp_comp_YZ_given_ZX hX hY hZ hCI hψ_m hψ_i).trans hce_v_zero
  let α : Ω → ℝ := fun ω ↦ ⟪u, ε ω⟫_ℝ
  let α_M : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (α ω))
  have hα_meas_XZ :
      Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] α := by
    let γ : H_X × Z₀ → ℝ := fun p ↦ ⟪u, p.1 - f_P p.2⟫_ℝ
    have hγ : Measurable γ :=
      (innerSL ℝ u).continuous.measurable.comp (measurable_fst.sub (hfP.comp measurable_snd))
    exact hγ.comp (comap_measurable (fun ω ↦ (X ω, Z ω)))
  have hα_mXZ : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] α :=
    hα_meas_XZ.stronglyMeasurable
  have hαM_sm_fn : ∀ M : ℕ,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] (α_M M) :=
    fun M ↦ ((@measurable_const ℝ Ω _ _ (-(M : ℝ))).max
      ((@measurable_const ℝ Ω _ _ (M : ℝ)).min hα_meas_XZ)).stronglyMeasurable
  have hαM_zero : ∀ M : ℕ, ∫ ω, α_M M ω * ⟪v, ξ ω⟫_ℝ ∂P = 0 := fun M ↦ by
    have hαM_sm := hαM_sm_fn M
    have hαM_bd : ∀ᵐ ω ∂P, |α_M M ω| ≤ (M : ℝ) := Eventually.of_forall fun ω ↦ by
      dsimp only [α_M]
      rw [abs_le]
      exact ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have hprod_i : Integrable (fun ω ↦ α_M M ω * ψ_v (Y ω, Z ω)) P :=
      integrable_bdd_mul_real hψ_i (hαM_sm.mono hmXZ).aestronglyMeasurable hαM_bd
    have hpull := condExp_mul_of_stronglyMeasurable_left hαM_sm hprod_i hψ_i
    change ∫ ω, α_M M ω * ψ_v (Y ω, Z ω) ∂P = 0
    rw [← integral_condExp hmXZ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hce_XZ_zero] with ω h1 h2
    dsimp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    exact h1.trans (by rw [h2, mul_zero])
  have hprod_abs_int : Integrable (fun ω ↦ |α ω * ⟪v, ξ ω⟫_ℝ|) P := by
    refine (hW_int.norm.const_mul (‖u‖ * ‖v‖)).mono'
      ((((hα_mXZ.mono hmXZ).aestronglyMeasurable).mul hψ_i.aestronglyMeasurable).norm)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, norm_hsOuter]
    calc |⟪u, ε ω⟫_ℝ| * |⟪v, ξ ω⟫_ℝ|
        ≤ (‖u‖ * ‖ε ω‖) * (‖v‖ * ‖ξ ω‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ = ‖u‖ * ‖v‖ * (‖ε ω‖ * ‖ξ ω‖) := by ring
  have hlim : Tendsto (fun M : ℕ ↦ ∫ ω, α_M M ω * ⟪v, ξ ω⟫_ℝ ∂P) atTop
      (𝓝 (∫ ω, α ω * ⟪v, ξ ω⟫_ℝ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |α ω * ⟪v, ξ ω⟫_ℝ|)
      (fun M ↦ (((hαM_sm_fn M).mono hmXZ).aestronglyMeasurable).mul
        hψ_i.aestronglyMeasurable)
      hprod_abs_int
      (fun M ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [α_M]
      have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rcases le_or_gt 0 (α ω) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_right (le_trans (by linarith) (le_min hM_nn h0)),
          abs_of_nonneg (le_min hM_nn h0)]
        exact min_le_right _ _
      · rw [abs_of_neg h0, min_eq_right (h0.le.trans hM_nn)]
        rcases le_or_gt (-(M : ℝ)) (α ω) with hM | hM
        · rw [max_eq_right hM, abs_of_neg h0]
        · rw [max_eq_left hM.le, abs_neg, abs_of_nonneg hM_nn]; linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |α ω|)] with M hM
      have hle : |α ω| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      rw [abs_le] at hle
      dsimp only [α_M]
      rw [min_eq_right hle.2, max_eq_right hle.1]
  have hzero_lim : Tendsto (fun M : ℕ ↦ ∫ ω, α_M M ω * ⟪v, ξ ω⟫_ℝ ∂P) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)).congr
      fun M ↦ (hαM_zero M).symm
  exact tendsto_nhds_unique hlim hzero_lim

private lemma setIntegral_eq_of_forall_fin_cylinder {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} :
    ∀ {n : ℕ} {f g : Ω → ℝ} (_hf : Integrable f P) (_hg : Integrable g P)
      (Φ : Fin n → Ω → α) (_hΦ : ∀ k, Measurable (Φ k)),
      (∀ E : Fin n → Set α, (∀ k, MeasurableSet (E k)) →
        ∫ ω in (⋂ k : Fin n, Φ k ⁻¹' E k), f ω ∂P =
          ∫ ω in (⋂ k : Fin n, Φ k ⁻¹' E k), g ω ∂P) →
      ∀ S : Set (Fin n → α), MeasurableSet S →
        ∫ ω in (fun ω k ↦ Φ k ω) ⁻¹' S, f ω ∂P =
          ∫ ω in (fun ω k ↦ Φ k ω) ⁻¹' S, g ω ∂P
  | 0, f, g, _, _, Φ, _, hrect, S, _ => by
      let x₀ : Fin 0 → α := Fin.elim0
      by_cases hx₀ : x₀ ∈ S
      · have hpre : (fun ω (k : Fin 0) ↦ Φ k ω) ⁻¹' S = Set.univ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          convert hx₀
        have hi : (⋂ k : Fin 0, Φ k ⁻¹' Set.univ) = Set.univ := by simp
        rw [hpre, ← hi]
        exact hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      · have hpre : (fun ω (k : Fin 0) ↦ Φ k ω) ⁻¹' S = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hmem; apply hx₀; convert hmem
        simp [hpre]
  | n + 1, f, g, hf, hg, Φ, hΦ, hrect, S, hS => by
      let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      let Ψ : Ω → α × (Fin n → α) := fun ω ↦ (Φ 0 ω, fun j : Fin n ↦ Φ j.succ ω)
      have hΨ : Measurable Ψ := (hΦ 0).prodMk (Measurable.of_eval fun j : Fin n ↦ hΦ j.succ)
      have hpre_e : (fun ω k ↦ Φ k ω) ⁻¹' S = Ψ ⁻¹' (e.symm ⁻¹' S) := by
        ext ω; simp only [Set.mem_preimage]
        have he : e.symm (Ψ ω) = fun k ↦ Φ k ω := by
          apply e.injective
          rw [e.apply_symm_apply]
          rfl
        rw [he]
      rw [hpre_e]
      refine MeasurableSpace.induction_on_inter
        (C := fun U _ ↦ ∫ ω in Ψ ⁻¹' U, f ω ∂P = ∫ ω in Ψ ⁻¹' U, g ω ∂P)
        generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ (e.symm ⁻¹' S)
        (e.symm.measurable hS)
      · rintro _ ⟨E₀, hE₀, T, hT, rfl⟩
        have hA₀ : MeasurableSet (Φ 0 ⁻¹' E₀) := hΦ 0 hE₀
        let f' : Ω → ℝ := (Φ 0 ⁻¹' E₀).indicator f
        let g' : Ω → ℝ := (Φ 0 ⁻¹' E₀).indicator g
        have hrw_ind : ∀ (B : Set Ω) (hB : MeasurableSet B) (h : Ω → ℝ),
            ∫ ω in (Φ 0 ⁻¹' E₀) ∩ B, h ω ∂P = ∫ ω in B, (Φ 0 ⁻¹' E₀).indicator h ω ∂P :=
          fun B _ h ↦ by
            rw [← Measure.restrict_restrict hA₀, integral_indicator hA₀]
        have hT_m : MeasurableSet ((fun ω (j : Fin n) ↦ Φ j.succ ω) ⁻¹' T) :=
          (Measurable.of_eval fun j : Fin n ↦ hΦ j.succ) hT
        have hpre_rect : Ψ ⁻¹' (E₀ ×ˢ T) =
            (Φ 0 ⁻¹' E₀) ∩ ((fun ω (j : Fin n) ↦ Φ j.succ ω) ⁻¹' T) := rfl
        rw [hpre_rect, hrw_ind _ hT_m f, hrw_ind _ hT_m g]
        refine setIntegral_eq_of_forall_fin_cylinder (hf.indicator hA₀) (hg.indicator hA₀)
          (fun j : Fin n ↦ Φ j.succ) (fun j ↦ hΦ j.succ) (fun E' hE' ↦ ?_) T hT
        have hi_m : MeasurableSet (⋂ j : Fin n, Φ j.succ ⁻¹' E' j) :=
          MeasurableSet.iInter fun j ↦ hΦ j.succ (hE' j)
        rw [← hrw_ind _ hi_m f, ← hrw_ind _ hi_m g]
        have hinter_eq : (Φ 0 ⁻¹' E₀) ∩ (⋂ j : Fin n, Φ j.succ ⁻¹' E' j) =
            ⋂ k : Fin (n + 1), Φ k ⁻¹' Fin.cases E₀ E' k := by
          ext ω; simp [Fin.forall_fin_succ]
        rw [hinter_eq]
        exact hrect (Fin.cases E₀ E') (fun k ↦ Fin.cases hE₀ hE' k)
      · intro U hU ih
        have hU_m : MeasurableSet (Ψ ⁻¹' U) := hΨ hU
        have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
          have hi : (⋂ k : Fin (n + 1), Φ k ⁻¹' Set.univ) = Set.univ := by simp
          simpa only [hi, Measure.restrict_univ] using
            hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
        have hc1 := integral_add_compl hU_m hf
        have hc2 := integral_add_compl hU_m hg
        change ∫ ω in (Ψ ⁻¹' U)ᶜ, f ω ∂P = ∫ ω in (Ψ ⁻¹' U)ᶜ, g ω ∂P
        linarith
      · intro U hdisj hU ih
        rw [Set.preimage_iUnion,
          integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
            hf.integrableOn,
          integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
            hg.integrableOn]
        exact tsum_congr ih

/-- Under an i.i.d. sample $((X_k, Y_k, Z_k))_{k \in \mathbb{N}}$ from $P \in \mathcal{P}_0$,
$\mathbb{E}_P[\lVert \xi_i \rVert^2 \mid (X_k, Z_k)_{k < n}] =^{\mathrm{a.s.}} v_P(Z_i)$. -/
theorem condExp_norm_sq_given_sample_XZ {Ω Z₀ H_X H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Y_seq : ℕ → Ω → H_Y} {Z_seq : ℕ → Ω → Z₀}
    {g_P : Z₀ → H_Y} {v_P : Z₀ → ℝ}
    (hX : ∀ k, Measurable (X_seq k)) (hY : ∀ k, Measurable (Y_seq k))
    (hZ : ∀ k, Measurable (Z_seq k))
    (hgP : Measurable g_P) (hvP : Measurable v_P)
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Y_seq k ω, Z_seq k ω)) P)
    (hCI : ∀ k, CondIndepRV P (X_seq k) (Y_seq k) (Z_seq k))
    (hξ_lp2 : ∀ k, MemLp (fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) 2 P)
    (hv_ce : ∀ k, P[(fun ω ↦ ‖Y_seq k ω - g_P (Z_seq k ω)‖ ^ 2) | mZ.comap (Z_seq k)] =ᵐ[P]
      fun ω ↦ v_P (Z_seq k ω))
    (n : ℕ) (i : Fin n) :
    P[(fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2) |
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k ω, Z_seq k ω)) inferInstance] =ᵐ[P]
      fun ω ↦ v_P (Z_seq i ω) := by
  let Φ : Fin n → Ω → H_X × Z₀ := fun k ω ↦ (X_seq k ω, Z_seq k ω)
  have hΦ : ∀ k, Measurable (Φ k) := fun k ↦ (hX k).prodMk (hZ k)
  have hmF : MeasurableSpace.comap (fun ω (k : Fin n) ↦ Φ k ω) inferInstance ≤ m₀ :=
    (Measurable.of_eval hΦ).comap_le
  have hξ2_int : Integrable (fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2) P :=
    (hξ_lp2 i).integrable_norm_pow (by norm_num)
  have hv_int : Integrable (fun ω ↦ v_P (Z_seq i ω)) P :=
    (integrable_condExp (μ := P) (m := mZ.comap (Z_seq i))
      (f := fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2)).congr (hv_ce i)
  have hv_sm_mF : StronglyMeasurable[
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ Φ k ω) inferInstance]
      (fun ω ↦ v_P (Z_seq i ω)) := by
    have hpi : Measurable (fun f : Fin n → H_X × Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun f : Fin n → H_X × Z₀ ↦ v_P (f i).2) :=
      hvP.comp (measurable_snd.comp hpi)
    have hm : Measurable[MeasurableSpace.comap (fun ω (k : Fin n) ↦ Φ k ω) inferInstance]
        (fun ω ↦ v_P (Z_seq i ω)) :=
      h1.comp (comap_measurable (fun ω (k : Fin n) ↦ Φ k ω))
    exact hm.stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmF hξ2_int (fun _ _ _ ↦ hv_int.integrableOn)
    ?_ hv_sm_mF.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨S, hS, rfl⟩
  refine setIntegral_eq_of_forall_fin_cylinder hv_int hξ2_int Φ hΦ (fun E hE ↦ ?_) S hS
  let S₁ : Finset ℕ := {i.1}
  let S₂ : Finset ℕ := (Finset.range n).erase i.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
  have hind_split := hindep.indepFun_finset S₁ S₂ hdisj
    (fun k ↦ (hX k).prodMk ((hY k).prodMk (hZ k)))
  let χ_rest : Ω → ℝ := fun ω ↦
    ∏ k ∈ Finset.univ.erase i, (Φ k ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hχ_eq : χ_rest = (fun w : (b : S₂) → H_X × H_Y × Z₀ ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) ((w ⟨k.1, hk⟩).1, (w ⟨k.1, hk⟩).2.2)
        else 1) ∘ (fun ω (b : S₂) ↦ (X_seq b.1 ω, Y_seq b.1 ω, Z_seq b.1 ω)) := by
    ext ω; dsimp only [χ_rest, Function.comp_apply, Φ]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_S₂ : k.1 ∈ S₂ := Finset.mem_erase.2
      ⟨fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h), Finset.mem_range.2 k.2⟩
    simp only [hk_S₂, ↓reduceDIte]
    by_cases hm : (X_seq k ω, Z_seq k ω) ∈ E k <;> simp [Set.mem_preimage, hm]
  have hχ_map_m : Measurable (fun w : (b : S₂) → H_X × H_Y × Z₀ ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) ((w ⟨k.1, hk⟩).1, (w ⟨k.1, hk⟩).2.2)
        else (1 : ℝ)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    by_cases hk : k.1 ∈ S₂
    · simp only [hk, ↓reduceDIte]
      have hp : Measurable (fun w : (b : S₂) → H_X × H_Y × Z₀ ↦ w ⟨k.1, hk⟩) :=
        measurable_pi_apply (⟨k.1, hk⟩ : S₂)
      exact (measurable_const.indicator (hE k)).comp
        ((measurable_fst.comp hp).prodMk (measurable_snd.comp (measurable_snd.comp hp)))
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hχ_bd : ∀ ω, |χ_rest ω| ≤ 1 := fun ω ↦ by
    dsimp only [χ_rest]
    by_cases hall : ∀ k ∈ Finset.univ.erase i, Φ k ω ∈ E k
    · rw [Finset.prod_eq_one fun k hk ↦ Set.indicator_of_mem (s := Φ k ⁻¹' E k) (hall k hk) _,
        abs_one]
    · push Not at hall
      obtain ⟨k, hk, hnk⟩ := hall
      rw [Finset.prod_eq_zero hk (Set.indicator_of_notMem (s := Φ k ⁻¹' E k) hnk _), abs_zero]
      exact zero_le_one
  have hχ_int : Integrable χ_rest P :=
    Integrable.of_bound
      (hχ_eq ▸ (hχ_map_m.comp (Measurable.of_eval fun b : S₂ ↦
        (hX b.1).prodMk ((hY b.1).prodMk (hZ b.1)))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hχ_bd ω)
  have hfactor : ∀ (γ : H_X × H_Y × Z₀ → ℝ), Measurable γ →
      Integrable (fun ω ↦ γ (X_seq i ω, Y_seq i ω, Z_seq i ω)) P →
      ∫ ω in (⋂ k : Fin n, Φ k ⁻¹' E k), γ (X_seq i ω, Y_seq i ω, Z_seq i ω) ∂P =
        (∫ ω in Φ i ⁻¹' E i, γ (X_seq i ω, Y_seq i ω, Z_seq i ω) ∂P) * ∫ ω, χ_rest ω ∂P := by
    intro γ hγ hγ_i
    have hi_m : MeasurableSet (⋂ k : Fin n, Φ k ⁻¹' E k) :=
      MeasurableSet.iInter fun k ↦ hΦ k (hE k)
    rw [← integral_indicator hi_m]
    have hind_prod : ((⋂ k : Fin n, Φ k ⁻¹' E k).indicator
          fun ω ↦ γ (X_seq i ω, Y_seq i ω, Z_seq i ω)) =
        fun ω ↦ ((Φ i ⁻¹' E i).indicator (fun ω' ↦ γ (X_seq i ω', Y_seq i ω', Z_seq i ω')) ω) *
          χ_rest ω := by
      ext ω
      by_cases hall : ∀ k : Fin n, Φ k ω ∈ E k
      · have hmem : ω ∈ ⋂ k : Fin n, Φ k ⁻¹' E k := Set.mem_iInter.2 hall
        have hi_mem : ω ∈ Φ i ⁻¹' E i := hall i
        have hχ1 : χ_rest ω = 1 := Finset.prod_eq_one fun k _ ↦ by
          have hk := hall k; simp [Set.mem_preimage, hk]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hi_mem, hχ1, mul_one]
      · push Not at hall
        obtain ⟨k₀, hk₀⟩ := hall
        have hnot : ω ∉ ⋂ k : Fin n, Φ k ⁻¹' E k := fun h ↦ hk₀ (Set.mem_iInter.1 h k₀)
        rw [Set.indicator_of_notMem hnot]
        by_cases hki : k₀ = i
        · subst hki; rw [Set.indicator_of_notMem (s := Φ k₀ ⁻¹' E k₀) hk₀, zero_mul]
        · have hχ0 : χ_rest ω = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩)
            (by simp [Set.mem_preimage, hk₀])
          rw [hχ0, mul_zero]
    rw [hind_prod]
    let γ_E : (a : S₁) → H_X × H_Y × Z₀ → ℝ := fun _ ↦ fun p ↦
      (E i).indicator (fun _ ↦ γ p) (p.1, p.2.2)
    have hind_γχ : IndepFun
        (fun ω ↦ (Φ i ⁻¹' E i).indicator (fun ω' ↦ γ (X_seq i ω', Y_seq i ω', Z_seq i ω')) ω)
        χ_rest P := by
      have hl_eq : (fun ω ↦ (Φ i ⁻¹' E i).indicator
            (fun ω' ↦ γ (X_seq i ω', Y_seq i ω', Z_seq i ω')) ω) =
          (fun u : (a : S₁) → H_X × H_Y × Z₀ ↦
            let p := u ⟨i.1, Finset.mem_singleton_self i.1⟩
            (E i).indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2.2) * γ p) ∘
          (fun ω (a : S₁) ↦ (X_seq a.1 ω, Y_seq a.1 ω, Z_seq a.1 ω)) := by
        ext ω; dsimp only [Function.comp_apply, Φ]
        by_cases hm : (X_seq i ω, Z_seq i ω) ∈ E i <;> simp [Set.mem_preimage, hm]
      rw [hl_eq, hχ_eq]
      refine hind_split.comp ?_ hχ_map_m
      have hp : Measurable (fun u : (a : S₁) → H_X × H_Y × Z₀ ↦
          u ⟨i.1, Finset.mem_singleton_self i.1⟩) :=
        measurable_pi_apply (⟨i.1, Finset.mem_singleton_self i.1⟩ : S₁)
      exact ((measurable_const.indicator (hE i)).comp
        ((measurable_fst.comp hp).prodMk (measurable_snd.comp (measurable_snd.comp hp)))).mul
        (hγ.comp hp)
    have hmul_bilin := hind_γχ.integral_bilin (hγ_i.indicator (hΦ i (hE i))) hχ_int
      (ContinuousLinearMap.mul ℝ ℝ)
    simpa only [ContinuousLinearMap.mul_apply', integral_indicator (hΦ i (hE i))] using hmul_bilin
  rw [hfactor (fun p ↦ v_P p.2.2) (hvP.comp (measurable_snd.comp measurable_snd)) hv_int,
    hfactor (fun p ↦ ‖p.2.1 - g_P p.2.2‖ ^ 2)
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        ((measurable_fst.comp measurable_snd).sub (hgP.comp (measurable_snd.comp measurable_snd))))
      hξ2_int]
  congr 1
  let ψ_sq : H_Y × Z₀ → ℝ := fun p ↦ ‖p.1 - g_P p.2‖ ^ 2
  have hψ_m : Measurable ψ_sq :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp
      (measurable_fst.sub (hgP.comp measurable_snd))
  have hce_XZ := (condExp_comp_YZ_given_ZX (hX i) (hY i) (hZ i) (hCI i) hψ_m hξ2_int).trans
    (hv_ce i)
  have hEi_mXZ : MeasurableSet[MeasurableSpace.comap (Φ i) inferInstance] (Φ i ⁻¹' E i) :=
    ⟨E i, hE i, rfl⟩
  rw [← setIntegral_condExp (hΦ i).comap_le hξ2_int hEi_mXZ]
  exact setIntegral_congr_ae (hΦ i (hE i)) (hce_XZ.symm.mono fun ω hω _ ↦ hω)

/-- Under an i.i.d. sample $((X_k, Y_k, Z_k))_{k \in \mathbb{N}}$ from $P \in \mathcal{P}_0$,
$\mathbb{E}_P[\langle \xi_i, \xi_j \rangle \mid (X_k, Z_k)_{k < n}] =^{\mathrm{a.s.}} 0$ whenever
$i \neq j$. -/
theorem condExp_inner_ne_given_sample_XZ {Ω Z₀ H_X H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Y_seq : ℕ → Ω → H_Y} {Z_seq : ℕ → Ω → Z₀}
    {g_P : Z₀ → H_Y}
    (hX : ∀ k, Measurable (X_seq k)) (hY : ∀ k, Measurable (Y_seq k))
    (hZ : ∀ k, Measurable (Z_seq k)) (hgP : Measurable g_P)
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Y_seq k ω, Z_seq k ω)) P)
    (hCI : ∀ k, CondIndepRV P (X_seq k) (Y_seq k) (Z_seq k))
    (hξ_lp2 : ∀ k, MemLp (fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) 2 P)
    (hξ_ce : ∀ k, P[(fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P[(fun ω ↦ ⟪Y_seq i ω - g_P (Z_seq i ω), Y_seq j ω - g_P (Z_seq j ω)⟫_ℝ) |
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k ω, Z_seq k ω)) inferInstance] =ᵐ[P]
      0 := by
  let Φ : Fin n → Ω → H_X × Z₀ := fun k ω ↦ (X_seq k ω, Z_seq k ω)
  have hΦ : ∀ k, Measurable (Φ k) := fun k ↦ (hX k).prodMk (hZ k)
  have hmF : MeasurableSpace.comap (fun ω (k : Fin n) ↦ Φ k ω) inferInstance ≤ m₀ :=
    (Measurable.of_eval hΦ).comap_le
  let ξ_k : ℕ → Ω → H_Y := fun k ω ↦ Y_seq k ω - g_P (Z_seq k ω)
  have hξij_int : Integrable (fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ) P := by
    have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      ((hξ_lp2 i).aestronglyMeasurable.prodMk (hξ_lp2 j).aestronglyMeasurable)
    exact ((hξ_lp2 i).norm.integrable_mul (hξ_lp2 j).norm).mono' hasm
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmF hξij_int
    (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨S, hS, rfl⟩
  refine setIntegral_eq_of_forall_fin_cylinder (integrable_zero _ _ _) hξij_int Φ hΦ
    (fun E hE ↦ ?_) S hS
  simp only [Pi.zero_apply, integral_zero]
  symm
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  let S₁₂ : Finset ℕ := {i.1, j.1}
  let S_rest : Finset ℕ := ((Finset.range n).erase i.1).erase j.1
  have hdisj_rest : Disjoint S₁₂ S_rest := by
    rw [Finset.disjoint_left]
    intro k hk hkr
    rcases Finset.mem_insert.1 hk with rfl | hkj
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hkr).2).1 rfl
    · rw [Finset.mem_singleton.1 hkj] at hkr
      exact (Finset.mem_erase.1 hkr).1 rfl
  have hind_rest := hindep.indepFun_finset S₁₂ S_rest hdisj_rest
    (fun k ↦ (hX k).prodMk ((hY k).prodMk (hZ k)))
  let U_i : Ω → H_Y := (Φ i ⁻¹' E i).indicator (ξ_k i)
  let U_j : Ω → H_Y := (Φ j ⁻¹' E j).indicator (ξ_k j)
  let χ_rest : Ω → ℝ := fun ω ↦
    ∏ k ∈ (Finset.univ.erase i).erase j, (Φ k ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hi_m : MeasurableSet (⋂ k : Fin n, Φ k ⁻¹' E k) :=
    MeasurableSet.iInter fun k ↦ hΦ k (hE k)
  rw [← integral_indicator hi_m]
  have hind_prod : ((⋂ k : Fin n, Φ k ⁻¹' E k).indicator fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ) =
      fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ * χ_rest ω := by
    ext ω
    by_cases hall : ∀ k : Fin n, Φ k ω ∈ E k
    · have hmem : ω ∈ ⋂ k : Fin n, Φ k ⁻¹' E k := Set.mem_iInter.2 hall
      have hχ1 : χ_rest ω = 1 := Finset.prod_eq_one fun k _ ↦ by
        have hk := hall k; simp [Set.mem_preimage, hk]
      have hUi : U_i ω = ξ_k i ω := Set.indicator_of_mem (s := Φ i ⁻¹' E i) (hall i) _
      have hUj : U_j ω = ξ_k j ω := Set.indicator_of_mem (s := Φ j ⁻¹' E j) (hall j) _
      rw [Set.indicator_of_mem hmem, hUi, hUj, hχ1, mul_one]
    · push Not at hall
      obtain ⟨k₀, hk₀⟩ := hall
      have hnot : ω ∉ ⋂ k : Fin n, Φ k ⁻¹' E k := fun h ↦ hk₀ (Set.mem_iInter.1 h k₀)
      rw [Set.indicator_of_notMem hnot]
      by_cases hki : k₀ = i
      · subst hki
        have hUi : U_i ω = 0 := Set.indicator_of_notMem (s := Φ k₀ ⁻¹' E k₀) hk₀ _
        rw [hUi, inner_zero_left, zero_mul]
      · by_cases hkj : k₀ = j
        · subst hkj
          have hUj : U_j ω = 0 := Set.indicator_of_notMem (s := Φ k₀ ⁻¹' E k₀) hk₀ _
          rw [hUj, inner_zero_right, zero_mul]
        · have hk_mem : k₀ ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩⟩
          have hχ0 : χ_rest ω = 0 :=
            Finset.prod_eq_zero hk_mem (by simp [Set.mem_preimage, hk₀])
          rw [hχ0, mul_zero]
  rw [hind_prod]
  have hχ_eq : χ_rest = (fun w : (b : S_rest) → H_X × H_Y × Z₀ ↦
      ∏ k ∈ (Finset.univ.erase i).erase j,
        if hk : k.1 ∈ S_rest then
          (E k).indicator (fun _ ↦ (1 : ℝ)) ((w ⟨k.1, hk⟩).1, (w ⟨k.1, hk⟩).2.2)
        else 1) ∘ (fun ω (b : S_rest) ↦ (X_seq b.1 ω, Y_seq b.1 ω, Z_seq b.1 ω)) := by
    ext ω; dsimp only [χ_rest, Function.comp_apply, Φ]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_j : k.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    have hk_i : k.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Fin.ext h)
    have hk_S : k.1 ∈ S_rest :=
      Finset.mem_erase.2 ⟨hk_j, Finset.mem_erase.2 ⟨hk_i, Finset.mem_range.2 k.2⟩⟩
    simp only [hk_S, ↓reduceDIte]
    by_cases hm : (X_seq k ω, Z_seq k ω) ∈ E k <;> simp [Set.mem_preimage, hm]
  have hχ_map_m : Measurable (fun w : (b : S_rest) → H_X × H_Y × Z₀ ↦
      ∏ k ∈ (Finset.univ.erase i).erase j,
        if hk : k.1 ∈ S_rest then
          (E k).indicator (fun _ ↦ (1 : ℝ)) ((w ⟨k.1, hk⟩).1, (w ⟨k.1, hk⟩).2.2)
        else (1 : ℝ)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    by_cases hk : k.1 ∈ S_rest
    · simp only [hk, ↓reduceDIte]
      have hp : Measurable (fun w : (b : S_rest) → H_X × H_Y × Z₀ ↦ w ⟨k.1, hk⟩) :=
        measurable_pi_apply (⟨k.1, hk⟩ : S_rest)
      exact (measurable_const.indicator (hE k)).comp
        ((measurable_fst.comp hp).prodMk (measurable_snd.comp (measurable_snd.comp hp)))
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hχ_int : Integrable χ_rest P :=
    Integrable.of_bound
      (hχ_eq ▸ (hχ_map_m.comp (Measurable.of_eval fun b : S_rest ↦
        (hX b.1).prodMk ((hY b.1).prodMk (hZ b.1)))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [χ_rest]
        by_cases hall : ∀ k ∈ (Finset.univ.erase i).erase j, Φ k ω ∈ E k
        · rw [Finset.prod_eq_one fun k hk ↦
            Set.indicator_of_mem (s := Φ k ⁻¹' E k) (hall k hk) _, abs_one]
        · push Not at hall
          obtain ⟨k, hk, hnk⟩ := hall
          rw [Finset.prod_eq_zero hk (Set.indicator_of_notMem (s := Φ k ⁻¹' E k) hnk _), abs_zero]
          exact zero_le_one)
  have hi_S₁₂ : i.1 ∈ S₁₂ := Finset.mem_insert_self _ _
  have hj_S₁₂ : j.1 ∈ S₁₂ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hind_pair_rest : IndepFun (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) χ_rest P := by
    have hl_eq : (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) =
        (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦
          let pi := u ⟨i.1, hi_S₁₂⟩
          let pj := u ⟨j.1, hj_S₁₂⟩
          ⟪(E i).indicator (fun _ ↦ pi.2.1 - g_P pi.2.2) (pi.1, pi.2.2),
            (E j).indicator (fun _ ↦ pj.2.1 - g_P pj.2.2) (pj.1, pj.2.2)⟫_ℝ) ∘
        (fun ω (a : S₁₂) ↦ (X_seq a.1 ω, Y_seq a.1 ω, Z_seq a.1 ω)) := by
      ext ω; dsimp only [Function.comp_apply, U_i, U_j, Φ, ξ_k]
      by_cases h1 : (X_seq i ω, Z_seq i ω) ∈ E i <;>
        by_cases h2 : (X_seq j ω, Z_seq j ω) ∈ E j <;> simp [Set.mem_preimage, h1, h2]
    rw [hl_eq, hχ_eq]
    refine hind_rest.comp ?_ hχ_map_m
    have hpi : Measurable (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦ u ⟨i.1, hi_S₁₂⟩) :=
      measurable_pi_apply (⟨i.1, hi_S₁₂⟩ : S₁₂)
    have hpj : Measurable (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦ u ⟨j.1, hj_S₁₂⟩) :=
      measurable_pi_apply (⟨j.1, hj_S₁₂⟩ : S₁₂)
    have hmi : Measurable (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦
        (E i).indicator (fun _ ↦ (u ⟨i.1, hi_S₁₂⟩).2.1 - g_P (u ⟨i.1, hi_S₁₂⟩).2.2)
          ((u ⟨i.1, hi_S₁₂⟩).1, (u ⟨i.1, hi_S₁₂⟩).2.2)) := by
      have hs : MeasurableSet {u : (a : S₁₂) → H_X × H_Y × Z₀ |
          ((u ⟨i.1, hi_S₁₂⟩).1, (u ⟨i.1, hi_S₁₂⟩).2.2) ∈ E i} :=
        ((measurable_fst.comp hpi).prodMk (measurable_snd.comp (measurable_snd.comp hpi))) (hE i)
      have heq : (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦
          (E i).indicator (fun _ ↦ (u ⟨i.1, hi_S₁₂⟩).2.1 - g_P (u ⟨i.1, hi_S₁₂⟩).2.2)
            ((u ⟨i.1, hi_S₁₂⟩).1, (u ⟨i.1, hi_S₁₂⟩).2.2)) =
          {u | ((u ⟨i.1, hi_S₁₂⟩).1, (u ⟨i.1, hi_S₁₂⟩).2.2) ∈ E i}.indicator
            (fun u ↦ (u ⟨i.1, hi_S₁₂⟩).2.1 - g_P (u ⟨i.1, hi_S₁₂⟩).2.2) := by
        ext u; by_cases hu : ((u ⟨i.1, hi_S₁₂⟩).1, (u ⟨i.1, hi_S₁₂⟩).2.2) ∈ E i <;> simp [hu]
      rw [heq]
      exact (((measurable_fst.comp (measurable_snd.comp hpi)).sub
        (hgP.comp (measurable_snd.comp (measurable_snd.comp hpi)))).indicator hs)
    have hmj : Measurable (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦
        (E j).indicator (fun _ ↦ (u ⟨j.1, hj_S₁₂⟩).2.1 - g_P (u ⟨j.1, hj_S₁₂⟩).2.2)
          ((u ⟨j.1, hj_S₁₂⟩).1, (u ⟨j.1, hj_S₁₂⟩).2.2)) := by
      have hs : MeasurableSet {u : (a : S₁₂) → H_X × H_Y × Z₀ |
          ((u ⟨j.1, hj_S₁₂⟩).1, (u ⟨j.1, hj_S₁₂⟩).2.2) ∈ E j} :=
        ((measurable_fst.comp hpj).prodMk (measurable_snd.comp (measurable_snd.comp hpj))) (hE j)
      have heq : (fun u : (a : S₁₂) → H_X × H_Y × Z₀ ↦
          (E j).indicator (fun _ ↦ (u ⟨j.1, hj_S₁₂⟩).2.1 - g_P (u ⟨j.1, hj_S₁₂⟩).2.2)
            ((u ⟨j.1, hj_S₁₂⟩).1, (u ⟨j.1, hj_S₁₂⟩).2.2)) =
          {u | ((u ⟨j.1, hj_S₁₂⟩).1, (u ⟨j.1, hj_S₁₂⟩).2.2) ∈ E j}.indicator
            (fun u ↦ (u ⟨j.1, hj_S₁₂⟩).2.1 - g_P (u ⟨j.1, hj_S₁₂⟩).2.2) := by
        ext u; by_cases hu : ((u ⟨j.1, hj_S₁₂⟩).1, (u ⟨j.1, hj_S₁₂⟩).2.2) ∈ E j <;> simp [hu]
      rw [heq]
      exact (((measurable_fst.comp (measurable_snd.comp hpj)).sub
        (hgP.comp (measurable_snd.comp (measurable_snd.comp hpj)))).indicator hs)
    exact (continuous_inner (𝕜 := ℝ)).measurable.comp (hmi.prodMk hmj)
  have hUi_lp2 : MemLp U_i 2 P := (hξ_lp2 i).indicator (hΦ i (hE i)).nullMeasurableSet
  have hUj_lp2 : MemLp U_j 2 P := (hξ_lp2 j).indicator (hΦ j (hE j)).nullMeasurableSet
  have hUij_int : Integrable (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) P := by
    have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hUi_lp2.aestronglyMeasurable.prodMk hUj_lp2.aestronglyMeasurable)
    exact (hUi_lp2.norm.integrable_mul hUj_lp2.norm).mono' hasm
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hfac1 := hind_pair_rest.integral_bilin hUij_int hχ_int (ContinuousLinearMap.mul ℝ ℝ)
  dsimp only [ContinuousLinearMap.mul_apply'] at hfac1
  rw [hfac1]
  have hind_Ui_Uj : IndepFun U_i U_j P := by
    let φ_U : Fin n → H_X × H_Y × Z₀ → H_Y := fun k ↦
      {p : H_X × H_Y × Z₀ | (p.1, p.2.2) ∈ E k}.indicator (fun p ↦ p.2.1 - g_P p.2.2)
    have hm_U : ∀ k : Fin n, Measurable (φ_U k) := fun k ↦
      (((measurable_fst.comp measurable_snd).sub
        (hgP.comp (measurable_snd.comp measurable_snd)))).indicator
        ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (hE k))
    have hi_eq : U_i = fun ω ↦ φ_U i (X_seq i ω, Y_seq i ω, Z_seq i ω) := by
      ext ω; dsimp only [U_i, φ_U, Φ, ξ_k]
      by_cases hm : (X_seq i ω, Z_seq i ω) ∈ E i <;> simp [Set.mem_preimage, hm]
    have hj_eq : U_j = fun ω ↦ φ_U j (X_seq j ω, Y_seq j ω, Z_seq j ω) := by
      ext ω; dsimp only [U_j, φ_U, Φ, ξ_k]
      by_cases hm : (X_seq j ω, Z_seq j ω) ∈ E j <;> simp [Set.mem_preimage, hm]
    rw [hi_eq, hj_eq]
    exact (hindep.indepFun hij_val).comp (hm_U i) (hm_U j)
  have hfac2 := hind_Ui_Uj.integral_bilin (hUi_lp2.integrable one_le_two)
    (hUj_lp2.integrable one_le_two) (innerSL ℝ)
  have hUi_zero : ∫ ω, U_i ω ∂P = 0 := by
    refine _root_.ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right]
    change (innerSL ℝ v) (∫ ω, U_i ω ∂P) = 0
    rw [← (innerSL ℝ v).integral_comp_comm (hUi_lp2.integrable one_le_two)]
    have hind_v : (fun ω ↦ (innerSL ℝ v) (U_i ω)) =
        (Φ i ⁻¹' E i).indicator (fun ω ↦ ⟪v, ξ_k i ω⟫_ℝ) := by
      ext ω; dsimp only [U_i]
      by_cases hm : Φ i ω ∈ E i <;> simp [Set.mem_preimage, hm]
    rw [hind_v, integral_indicator (hΦ i (hE i))]
    let ψ_v : H_Y × Z₀ → ℝ := fun p ↦ ⟪v, p.1 - g_P p.2⟫_ℝ
    have hψ_m : Measurable ψ_v :=
      (innerSL ℝ v).continuous.measurable.comp (measurable_fst.sub (hgP.comp measurable_snd))
    have hξ_i1 : Integrable (ξ_k i) P := (hξ_lp2 i).integrable one_le_two
    have hψ_i : Integrable (fun ω ↦ ψ_v (Y_seq i ω, Z_seq i ω)) P :=
      (innerSL ℝ v).integrable_comp hξ_i1
    have hce_Z0 : P[(fun ω ↦ ψ_v (Y_seq i ω, Z_seq i ω)) | mZ.comap (Z_seq i)] =ᵐ[P] 0 := by
      have h1 := ((innerSL ℝ v).comp_condExp_comm (m := mZ.comap (Z_seq i)) hξ_i1).symm
      filter_upwards [h1, hξ_ce i] with ω hω1 hω2
      dsimp only [Function.comp_apply, Pi.zero_apply] at hω1 hω2 ⊢
      exact hω1.trans (by rw [hω2, map_zero])
    have hce_XZ0 := (condExp_comp_YZ_given_ZX (hX i) (hY i) (hZ i) (hCI i) hψ_m hψ_i).trans hce_Z0
    have hEi_mXZ : MeasurableSet[MeasurableSpace.comap (Φ i) inferInstance] (Φ i ⁻¹' E i) :=
      ⟨E i, hE i, rfl⟩
    change ∫ ω in Φ i ⁻¹' E i, ψ_v (Y_seq i ω, Z_seq i ω) ∂P = 0
    rw [← setIntegral_condExp (hΦ i).comap_le hψ_i hEi_mXZ,
      setIntegral_congr_ae (hΦ i (hE i)) (hce_XZ0.mono fun ω hω _ ↦ hω)]
    simp
  change (∫ ω, (innerSL ℝ) (U_i ω) (U_j ω) ∂P) * ∫ ω, χ_rest ω ∂P = 0
  rw [hfac2, innerSL_apply_apply, hUi_zero, inner_zero_left, zero_mul]

end NullCondIndepVerification

/-! ## 3. Theorem 2: Uniform Asymptotic Normality and Covariance Estimation -/

/-- **Theorem 2 (`thm:asymptotic normality and covariance estimation`, `article.tex:719–739`)**:
let $\tilde{\mathcal{P}}_0 \subseteq \mathcal{P}_0$ be indexed by $\theta \in \Theta$, where for
each $\theta \in \Theta$, $((X_{k, \theta}, Y_{k, \theta}, Z_{k, \theta}))_{k \in \mathbb{N}}$ is
an i.i.d. sequence with the same law as $(X_\theta, Y_\theta, Z_\theta)$ satisfying
$X_\theta \perp\!\!\!\perp Y_\theta \mid Z_\theta$, conditional regression functions
$f_\theta(Z_\theta) = \mathbb{E}_\theta[X_\theta \mid Z_\theta]$ and
$g_\theta(Z_\theta) = \mathbb{E}_\theta[Y_\theta \mid Z_\theta]$, residuals
$\varepsilon_\theta = X_\theta - f_\theta(Z_\theta)$ and
$\xi_\theta = Y_\theta - g_\theta(Z_\theta)$,
conditional expected squared residual norms
$u_\theta(Z_\theta) = \mathbb{E}_\theta[\lVert \varepsilon_\theta \rVert^2 \mid Z_\theta]$ and
$v_\theta(Z_\theta) = \mathbb{E}_\theta[\lVert \xi_\theta \rVert^2 \mid Z_\theta]$, and regression
estimators $\hat{f}^{(n)}(Z_i)$ (measurable with respect to $(X_1, Z_1), \dots, (X_n, Z_n)$) and
$\hat{g}^{(n)}(Z_i)$ (measurable with respect to $(Y_1, Z_1), \dots, (Y_n, Z_n)$).

Suppose uniformly over $\theta \in \Theta$:
- **(i)** $n M_{n, \theta}^f M_{n, \theta}^g \overset{P}{\rightrightarrows} 0$,
- **(ii)** $\tilde{M}_{n, \theta}^f \overset{P}{\rightrightarrows} 0$ and
  $\tilde{M}_{n, \theta}^g \overset{P}{\rightrightarrows} 0$,
- **(iii)** $\inf_\theta \mathbb{E}_\theta[\lVert \varepsilon_\theta \rVert^2 \lVert \xi_\theta
  \rVert^2] \ge c_{\mathrm{var}} > 0$ and $\sup_\theta \mathbb{E}_\theta[\lVert \varepsilon_\theta
  \rVert^{2+\eta} \lVert \xi_\theta \rVert^{2+\eta}] \le K_{\mathrm{mom}}$ for some $\eta > 0$,
- **(iv)** $\lim_{K \to \infty} \sup_\theta \sum_{(i, j) : i + j \ge K}
  \mathbb{E}_\theta[\langle e_{X, i}, \varepsilon_\theta \rangle^2 \langle e_{Y, j}, \xi_\theta
  \rangle^2] = 0$.

Then uniformly over $\theta \in \Theta$:
\[
  \mathscr{T}_n \overset{\mathcal{D}}{\rightrightarrows} \mathcal{N}(0, \mathscr{C}_\theta)
  \qquad \text{and} \qquad
  \lVert \hat{\mathscr{C}} - \mathscr{C}_\theta \rVert_{\mathrm{TR}}
    \overset{P}{\rightrightarrows} 0,
\]
where $\mathscr{C}_\theta = \mathbb{E}_\theta[(\varepsilon_\theta \otimes \xi_\theta)
\otimes_{\mathrm{HS}} (\varepsilon_\theta \otimes \xi_\theta)]$. -/
theorem thm2_ghcm_asymptotic_normality_and_cov {Θ Ω Z₀ ι_X ι_Y H_X H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {X : Θ → Ω → H_X} {Y : Θ → Ω → H_Y} {Z : Θ → Ω → Z₀}
    {X_seq : ℕ → Θ → Ω → H_X} {Y_seq : ℕ → Θ → Ω → H_Y} {Z_seq : ℕ → Θ → Ω → Z₀}
    {f_P : Θ → Z₀ → H_X} {g_P : Θ → Z₀ → H_Y}
    {u_P v_P : Θ → Z₀ → ℝ}
    {f_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {g_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hX_meas : ∀ θ, Measurable (X θ)) (hY_meas : ∀ θ, Measurable (Y θ))
    (hZ_meas : ∀ θ, Measurable (Z θ))
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hY_seq_meas : ∀ k θ, Measurable (Y_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (hfP_meas : ∀ θ, Measurable (f_P θ)) (hgP_meas : ∀ θ, Measurable (g_P θ))
    (huP_meas : ∀ θ, Measurable (u_P θ)) (hvP_meas : ∀ θ, Measurable (v_P θ))
    (hindep_sample : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hident_sample : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Y θ ω, Z θ ω)) (P θ) (P θ))
    (hCI : ∀ θ, CondIndepRV (P θ) (X θ) (Y θ) (Z θ))
    (hCI_seq : ∀ k θ, CondIndepRV (P θ) (X_seq k θ) (Y_seq k θ) (Z_seq k θ))
    (hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - f_P θ (Z θ ω)) 2 (P θ))
    (hξ_lp2 : ∀ θ, MemLp (fun ω ↦ Y θ ω - g_P θ (Z θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ, (P θ)[(fun ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)) |
      mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hξ_ce : ∀ k θ, (P θ)[(fun ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)) |
      mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hu_ce : ∀ k θ, (P θ)[(fun ω ↦ ‖X_seq k θ ω - f_P θ (Z_seq k θ ω)‖ ^ 2) |
      mZ.comap (Z_seq k θ)] =ᵐ[P θ] fun ω ↦ u_P θ (Z_seq k θ ω))
    (hv_ce : ∀ k θ, (P θ)[(fun ω ↦ ‖Y_seq k θ ω - g_P θ (Z_seq k θ ω)‖ ^ 2) |
      mZ.comap (Z_seq k θ)] =ᵐ[P θ] fun ω ↦ v_P θ (Z_seq k θ ω))
    (hf_hat_meas : ∀ n θ i,
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance] (f_hat n θ i))
    (hg_hat_meas : ∀ n θ i,
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance] (g_hat n θ i))
    -- Condition (i): `n M_{n,P}^f M_{n,P}^g \rightrightarrows^P 0`
    (hcond_i : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) *
        ghcmMSPE (fun i : Fin n ↦ f_P θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) *
        ghcmMSPE (fun i : Fin n ↦ g_P θ (Z_seq i θ ω)) (fun i ↦ g_hat n θ i ω))
      (fun _ _ ↦ 0))
    -- Condition (ii): weighted MSPEs converge uniformly in probability to `0`
    (hcond_ii_f : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i : Fin n ↦ f_P θ (Z_seq i θ ω))
        (fun i ↦ f_hat n θ i ω) (fun i ↦ v_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    (hcond_ii_g : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i : Fin n ↦ g_P θ (Z_seq i θ ω))
        (fun i ↦ g_hat n θ i ω) (fun i ↦ u_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    -- Condition (iii): uniform lower 2nd-moment and upper `(2 + η)`-moment bounds
    {c_var η K_mom : ℝ} (_hc_var : 0 < c_var) (hη : 0 < η) (hK_mom : 0 < K_mom)
    (_hmom_low : ∀ θ, c_var ≤ ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ 2 * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ 2 ∂P θ)
    (hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η) ∂P θ ≤ K_mom)
    -- Condition (iv): uniform basis-tail decay
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, X θ ω - f_P θ (Z θ ω)⟫_ℝ ^ 2 *
          ⟪b_Y p.1.2, Y θ ω - g_P θ (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ X_seq i θ ω - f_hat n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ Y_seq i θ ω - g_hat n θ i ω
    let C_pop : Θ → TraceClassOp (HSOp H_X H_Y) := fun θ ↦
      ghcmPopCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω)) (fun ω ↦ Y θ ω - g_P θ (Z θ ω))
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)))
        (hilbertGaussian 0 (C_pop θ).op))) atTop (𝓝 0) ∧
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ C_pop θ) := by
  intro ε_hat ξ_hat C_pop
  let ε : Θ → Ω → H_X := fun θ ω ↦ X θ ω - f_P θ (Z θ ω)
  let ξ : Θ → Ω → H_Y := fun θ ω ↦ Y θ ω - g_P θ (Z θ ω)
  let ε_seq : ℕ → Θ → Ω → H_X := fun k θ ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)
  let ξ_seq : ℕ → Θ → Ω → H_Y := fun k θ ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)
  let Δf : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ f_P θ (Z_seq i θ ω) - f_hat n θ i ω
  let Δg : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ g_P θ (Z_seq i θ ω) - g_hat n θ i ω
  have hε_m : ∀ θ, Measurable (ε θ) := fun θ ↦ (hX_meas θ).sub ((hfP_meas θ).comp (hZ_meas θ))
  have hξ_m : ∀ θ, Measurable (ξ θ) := fun θ ↦ (hY_meas θ).sub ((hgP_meas θ).comp (hZ_meas θ))
  have hε_seq_m : ∀ k θ, Measurable (ε_seq k θ) := fun k θ ↦
    (hX_seq_meas k θ).sub ((hfP_meas θ).comp (hZ_seq_meas k θ))
  have hξ_seq_m : ∀ k θ, Measurable (ξ_seq k θ) := fun k θ ↦
    (hY_seq_meas k θ).sub ((hgP_meas θ).comp (hZ_seq_meas k θ))
  have hres_map : ∀ θ, Measurable (fun p : H_X × H_Y × Z₀ ↦
      (p.1 - f_P θ p.2.2, p.2.1 - g_P θ p.2.2)) := fun θ ↦
    (measurable_fst.sub ((hfP_meas θ).comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fst.comp measurable_snd).sub
        ((hgP_meas θ).comp (measurable_snd.comp measurable_snd)))
  have hindep_εξ : ∀ θ, iIndepFun (fun k ω ↦ (ε_seq k θ ω, ξ_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp _ (fun _ ↦ hres_map θ)
  have hident_εξ : ∀ k θ, IdentDistrib (fun ω ↦ (ε_seq k θ ω, ξ_seq k θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ) := fun k θ ↦
    (hident_sample k θ).comp (hres_map θ)
  have hε_seq_lp2 : ∀ k θ, MemLp (ε_seq k θ) 2 (P θ) := fun k θ ↦
    ((hident_εξ k θ).comp measurable_fst).memLp_iff.2 (hε_lp2 θ)
  have hξ_seq_lp2 : ∀ k θ, MemLp (ξ_seq k θ) 2 (P θ) := fun k θ ↦
    ((hident_εξ k θ).comp measurable_snd).memLp_iff.2 (hξ_lp2 θ)
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_m θ).aestronglyMeasurable (hξ_m θ).aestronglyMeasurable
      (hint_mom θ)
  have hK_zero : ∀ θ, ghcmExpCondCov (P θ) (ε θ) (ξ θ) = 0 := fun θ ↦ by
    have hξ0_ce : (P θ)[ξ θ | mZ.comap (Z θ)] =ᵐ[P θ] 0 := by
      have hid_YZ : IdentDistrib (fun ω ↦ (Y_seq 0 θ ω, Z_seq 0 θ ω))
          (fun ω ↦ (Y θ ω, Z θ ω)) (P θ) (P θ) :=
        (hident_sample 0 θ).comp measurable_snd
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq (hZ_meas θ).comap_le
        ((hξ_lp2 θ).integrable one_le_two) (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn)
        ?_ stronglyMeasurable_zero.aestronglyMeasurable
      intro s hs _
      rcases hs with ⟨B, hB, rfl⟩
      simp only [Pi.zero_apply, integral_zero]
      symm
      let φ_B : H_Y × Z₀ → H_Y :=
        {p : H_Y × Z₀ | p.2 ∈ B}.indicator (fun p ↦ p.1 - g_P θ p.2)
      have hφ_m : Measurable φ_B :=
        (measurable_fst.sub ((hgP_meas θ).comp measurable_snd)).indicator (measurable_snd hB)
      have hid_φ := hid_YZ.comp hφ_m
      have hid_eq : ∫ ω, φ_B (Y_seq 0 θ ω, Z_seq 0 θ ω) ∂P θ =
          ∫ ω, φ_B (Y θ ω, Z θ ω) ∂P θ := hid_φ.integral_eq
      have h1 : ∫ ω in Z θ ⁻¹' B, ξ θ ω ∂P θ = ∫ ω, φ_B (Y θ ω, Z θ ω) ∂P θ := by
        rw [← integral_indicator ((hZ_meas θ) hB)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hz : Z θ ω ∈ B <;> simp [Set.mem_preimage, φ_B, ξ, hz]
      have h2 : ∫ ω in Z_seq 0 θ ⁻¹' B, ξ_seq 0 θ ω ∂P θ =
          ∫ ω, φ_B (Y_seq 0 θ ω, Z_seq 0 θ ω) ∂P θ := by
        rw [← integral_indicator ((hZ_seq_meas 0 θ) hB)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hz : Z_seq 0 θ ω ∈ B <;> simp [Set.mem_preimage, φ_B, ξ_seq, hz]
      rw [h1, ← hid_eq, ← h2]
      have hB0_mZ : MeasurableSet[mZ.comap (Z_seq 0 θ)] (Z_seq 0 θ ⁻¹' B) := ⟨B, hB, rfl⟩
      rw [← setIntegral_condExp (hZ_seq_meas 0 θ).comap_le
        ((hξ_seq_lp2 0 θ).integrable one_le_two) hB0_mZ,
        setIntegral_congr_ae ((hZ_seq_meas 0 θ) hB) ((hξ_ce 0 θ).mono fun ω hω _ ↦ hω)]
      simp
    exact ghcmExpCondCov_eq_zero_of_condIndep (hX_meas θ) (hY_meas θ) (hZ_meas θ)
      (hfP_meas θ) (hgP_meas θ) (hCI θ) ((hξ_lp2 θ).integrable one_le_two) hξ0_ce
      ((hW_lp2 θ).integrable one_le_two)
  have hC_eq : ∀ θ, ghcmCenteredPopCov (P θ) (ε θ) (ξ θ) = C_pop θ := fun θ ↦
    ghcmCenteredPopCov_eq_popCov_of_expCondCov_zero (hK_zero θ)
  -- Flip `(X_seq, Y_seq, Z_seq) -> (Y_seq, X_seq, Z_seq)` for symmetric `ε` conditioning
  have hindep_flip : ∀ θ, iIndepFun (fun k ω ↦ (Y_seq k θ ω, X_seq k θ ω, Z_seq k θ ω)) (P θ) :=
    fun θ ↦ (hindep_sample θ).comp (fun _ p ↦ (p.2.1, p.1, p.2.2))
      (fun _ ↦ (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmFf : ∀ n θ,
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance ≤ m₀ :=
    fun n θ ↦ (Measurable.of_eval fun k : Fin n ↦
      (hX_seq_meas k θ).prodMk (hZ_seq_meas k θ)).comap_le
  have hmFg : ∀ n θ,
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance ≤ m₀ :=
    fun n θ ↦ (Measurable.of_eval fun k : Fin n ↦
      (hY_seq_meas k θ).prodMk (hZ_seq_meas k θ)).comap_le
  have hΔf_sm : ∀ n θ i, StronglyMeasurable[
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance]
      (Δf n θ i) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → H_X × Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun f : Fin n → H_X × Z₀ ↦ f_P θ (f i).2) :=
      (hfP_meas θ).comp (measurable_snd.comp hpi)
    have hfZ : Measurable[
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance]
        (fun ω ↦ f_P θ (Z_seq i θ ω)) :=
      h1.comp (comap_measurable (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)))
    exact hfZ.stronglyMeasurable.sub (hf_hat_meas n θ i)
  have hΔg_sm : ∀ n θ i, StronglyMeasurable[
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance]
      (Δg n θ i) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → H_Y × Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun f : Fin n → H_Y × Z₀ ↦ g_P θ (f i).2) :=
      (hgP_meas θ).comp (measurable_snd.comp hpi)
    have hgZ : Measurable[
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance]
        (fun ω ↦ g_P θ (Z_seq i θ ω)) :=
      h1.comp (comap_measurable (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)))
    exact hgZ.stronglyMeasurable.sub (hg_hat_meas n θ i)
  have hwf_sm : ∀ n θ (i : Fin n), StronglyMeasurable[
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance]
      (fun ω ↦ v_P θ (Z_seq i θ ω)) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → H_X × Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun f : Fin n → H_X × Z₀ ↦ v_P θ (f i).2) :=
      (hvP_meas θ).comp (measurable_snd.comp hpi)
    exact (h1.comp
      (comap_measurable (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)))).stronglyMeasurable
  have hwg_sm : ∀ n θ (i : Fin n), StronglyMeasurable[
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance]
      (fun ω ↦ u_P θ (Z_seq i θ ω)) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → H_Y × Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun f : Fin n → H_Y × Z₀ ↦ u_P θ (f i).2) :=
      (huP_meas θ).comp (measurable_snd.comp hpi)
    exact (h1.comp
      (comap_measurable (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)))).stronglyMeasurable
  have ⟨hop_norm, hcov_cons⟩ := ghcm_general_asymptotic_normality_and_cov P emb_X b_X emb_Y b_Y
    hmFf hmFg
    (fun θ ↦ (hε_m θ).stronglyMeasurable) (fun θ ↦ (hξ_m θ).stronglyMeasurable)
    (fun k θ ↦ (hε_seq_m k θ).stronglyMeasurable) (fun k θ ↦ (hξ_seq_m k θ).stronglyMeasurable)
    hε_lp2 hξ_lp2 hindep_εξ hident_εξ hΔf_sm hΔg_sm hwf_sm hwg_sm
    (fun n θ i j hij ↦ condExp_inner_ne_given_sample_XZ (fun k ↦ hX_seq_meas k θ)
      (fun k ↦ hY_seq_meas k θ) (fun k ↦ hZ_seq_meas k θ) (hgP_meas θ) (hindep_sample θ)
      (fun k ↦ hCI_seq k θ) (fun k ↦ hξ_seq_lp2 k θ) (fun k ↦ hξ_ce k θ) n hij)
    (fun n θ i ↦ condExp_norm_sq_given_sample_XZ (fun k ↦ hX_seq_meas k θ)
      (fun k ↦ hY_seq_meas k θ) (fun k ↦ hZ_seq_meas k θ) (hgP_meas θ) (hvP_meas θ)
      (hindep_sample θ) (fun k ↦ hCI_seq k θ) (fun k ↦ hξ_seq_lp2 k θ) (fun k ↦ hv_ce k θ) n i)
    (fun n θ i j hij ↦ condExp_inner_ne_given_sample_XZ (fun k ↦ hY_seq_meas k θ)
      (fun k ↦ hX_seq_meas k θ) (fun k ↦ hZ_seq_meas k θ) (hfP_meas θ) (hindep_flip θ)
      (fun k ↦ (hCI_seq k θ).symm) (fun k ↦ hε_seq_lp2 k θ) (fun k ↦ hε_ce k θ) n hij)
    (fun n θ i ↦ condExp_norm_sq_given_sample_XZ (fun k ↦ hY_seq_meas k θ)
      (fun k ↦ hX_seq_meas k θ) (fun k ↦ hZ_seq_meas k θ) (hfP_meas θ) (huP_meas θ)
      (hindep_flip θ) (fun k ↦ (hCI_seq k θ).symm) (fun k ↦ hε_seq_lp2 k θ) (fun k ↦ hu_ce k θ)
      n i)
    hcond_i hcond_ii_f hcond_ii_g hη hK_mom hint_mom hmom_high hcond_iv
  have hε_hat_eq : ∀ n θ (i : Fin n) ω, ε_seq i θ ω + Δf n θ i ω = ε_hat n θ i ω :=
    fun _ _ _ _ ↦ sub_add_sub_cancel _ _ _
  have hξ_hat_eq : ∀ n θ (i : Fin n) ω, ξ_seq i θ ω + Δg n θ i ω = ξ_hat n θ i ω :=
    fun _ _ _ _ ↦ sub_add_sub_cancel _ _ _
  refine ⟨hop_norm.congr fun n ↦ ?_, fun ε_p hε_p ↦ (hcov_cons ε_p hε_p).congr fun n ↦ ?_⟩
  · congr 1; congr 1; funext θ
    dsimp only
    rw [hC_eq θ]
    congr 1; congr 1; funext ω
    simp [ghcmOpStat, hK_zero θ, hε_hat_eq, hξ_hat_eq]
  · congr 1; congr 1; funext θ
    dsimp only
    rw [hC_eq θ]
    congr 1; ext ω
    have he : (fun i : Fin n ↦ ε_seq i θ ω + Δf n θ i ω) = fun i ↦ ε_hat n θ i ω :=
      funext fun i ↦ hε_hat_eq n θ i ω
    have hx : (fun i : Fin n ↦ ξ_seq i θ ω + Δg n θ i ω) = fun i ↦ ξ_hat n θ i ω :=
      funext fun i ↦ hξ_hat_eq n θ i ω
    simp only [mem_ofPred_eq, he, hx]

end Papers.arxiv_2101_07108
