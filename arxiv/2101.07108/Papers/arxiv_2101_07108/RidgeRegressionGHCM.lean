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

public import Papers.arxiv_2101_07108.RidgeRegressionBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform Asymptotic Level of the Ridge-Regression GHCM Test (§4.3, §C.4: Theorem 5)

Formalization of **Theorem 5 (`thm:kernel-regression-ghcm`, `article.tex:890–910, 3601–3629`)**
of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with
Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), proving uniform asymptotic level
$\lim_{n \to \infty} \sup_{\theta \in \Theta} |\mathbb{P}_\theta(\psi_n = 1) - \alpha| = 0$ for the
GHCM test using closed-ray GCV-tuned Hilbertian ridge regressions $\hat{f} = \hat{\mathscr{S}}^X$
and $\hat{g} = \hat{\mathscr{S}}^Y$ (`ridgeGCVFitted`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

section Theorem5

private lemma integral_sqrt_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U V : Ω → ℝ}
    (hU_nn : ∀ ω, 0 ≤ U ω) (hV_nn : ∀ ω, 0 ≤ V ω)
    (hU_int : Integrable U μ) (hV_int : Integrable V μ) :
    Integrable (fun ω ↦ Real.sqrt (U ω * V ω)) μ ∧
      (∫ ω, Real.sqrt (U ω * V ω) ∂μ) ≤
        Real.sqrt (∫ ω, U ω ∂μ) * Real.sqrt (∫ ω, V ω ∂μ) := by
  have hpt_amgm : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → Real.sqrt (x * y) ≤ 2⁻¹ * (x + y) :=
    fun {x y} hx hy ↦ by
      have hnn : 0 ≤ 2⁻¹ * (x + y) := by positivity
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (x - y)]
  have hasm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (U ω * V ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (hU_int.aestronglyMeasurable.mul hV_int.aestronglyMeasurable)
  have hint : Integrable (fun ω ↦ Real.sqrt (U ω * V ω)) μ := by
    refine ((hU_int.add hV_int).const_mul (2⁻¹ : ℝ)).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hpt_amgm (hU_nn ω) (hV_nn ω)
  refine ⟨hint, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let A := ∫ ω, U ω ∂μ
  let B := ∫ ω, V ω ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg hU_nn
  have hB_nn : 0 ≤ B := integral_nonneg hV_nn
  let δ : ℝ := min (ε / (Real.sqrt A + Real.sqrt B + 2)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  let a := Real.sqrt A + δ
  let b := Real.sqrt B + δ
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hpt_scaled : ∀ ω, Real.sqrt (U ω * V ω) ≤
      (a * b * 2⁻¹) * ((a ^ 2)⁻¹ * U ω + (b ^ 2)⁻¹ * V ω) := fun ω ↦ by
    have h1 := hpt_amgm (mul_nonneg (by positivity : 0 ≤ (a ^ 2)⁻¹) (hU_nn ω))
      (mul_nonneg (by positivity : 0 ≤ (b ^ 2)⁻¹) (hV_nn ω))
    have h2 : Real.sqrt (((a ^ 2)⁻¹ * U ω) * ((b ^ 2)⁻¹ * V ω)) =
        (a * b)⁻¹ * Real.sqrt (U ω * V ω) := by
      have hprod : ((a ^ 2)⁻¹ * U ω) * ((b ^ 2)⁻¹ * V ω) =
          ((a * b)⁻¹ ^ 2) * (U ω * V ω) := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha_pos.le hb_pos.le)
    have hl : (a * b) * ((a * b)⁻¹ * Real.sqrt (U ω * V ω)) = Real.sqrt (U ω * V ω) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    linarith
  have hrhs_int : Integrable (fun ω ↦ (a * b * 2⁻¹) * ((a ^ 2)⁻¹ * U ω + (b ^ 2)⁻¹ * V ω)) μ :=
    ((hU_int.const_mul _).add (hV_int.const_mul _)).const_mul _
  have hint_le : (∫ ω, Real.sqrt (U ω * V ω) ∂μ) ≤ a * b := by
    refine (integral_mono hint hrhs_int hpt_scaled).trans ?_
    rw [integral_const_mul, integral_add (hU_int.const_mul _) (hV_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hAa : (a ^ 2)⁻¹ * A ≤ 1 := by
      rw [inv_mul_le_one₀ (sq_pos_of_pos ha_pos)]
      calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA_nn).symm
        _ ≤ (Real.sqrt A + δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have hBb : (b ^ 2)⁻¹ * B ≤ 1 := by
      rw [inv_mul_le_one₀ (sq_pos_of_pos hb_pos)]
      calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_nn).symm
        _ ≤ (Real.sqrt B + δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    nlinarith [mul_pos ha_pos hb_pos]
  refine hint_le.trans ?_
  have hexp : a * b = Real.sqrt A * Real.sqrt B + δ * (Real.sqrt A + Real.sqrt B + δ) := by
    dsimp only [a, b]; ring
  rw [hexp]
  have hδ_mul : δ * (Real.sqrt A + Real.sqrt B + δ) ≤ ε := by
    calc δ * (Real.sqrt A + Real.sqrt B + δ)
        ≤ δ * (Real.sqrt A + Real.sqrt B + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ ≤ (ε / (Real.sqrt A + Real.sqrt B + 2)) * (Real.sqrt A + Real.sqrt B + 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  linarith

private lemma uniformlyConvergesInProb_zero_of_ae_le_expect_bound {Θ Ω : Type*}
    [MeasurableSpace Ω] (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {G F : ℕ → Θ → Ω → ℝ} {B : ℕ → ℝ}
    (hF_meas : ∀ n θ, Measurable (F n θ))
    (hF_nn : ∀ n θ, ∀ ω, 0 ≤ F n θ ω)
    (hGF_le : ∀ n θ, ∀ᵐ ω ∂P θ, |G n θ ω| ≤ F n θ ω)
    (hF_int : ∀ n θ, Integrable (F n θ) (P θ))
    (hB_nn : ∀ n, 0 ≤ B n)
    (hF_expect : ∀ n θ, (∫ ω, F n θ ω ∂P θ) ≤ B n)
    (hB_tend : Tendsto B atTop (𝓝 0)) :
    UniformlyConvergesInProb P G (fun _ _ ↦ 0) := by
  intro ε hε
  have hupper_tend : Tendsto (fun n : ℕ ↦ ε⁻¹ * B n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ε⁻¹)).mul hB_tend
  refine squeeze_zero
    (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))
    (fun n ↦ ?_) hupper_tend
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    let E_G : Set Ω := {ω | ε ≤ ‖G n θ ω - 0‖}
    let E_F : Set Ω := {ω | ε ≤ F n θ ω}
    have hEF_m : MeasurableSet E_F := measurableSet_le measurable_const (hF_meas n θ)
    have hsub_ae : E_G ≤ᵐ[P θ] E_F :=
      (hGF_le n θ).mono fun ω hω hEG ↦ by
        have hEG' : ε ≤ ‖G n θ ω - 0‖ := hEG
        have h1 : ε ≤ |G n θ ω| := by simpa only [sub_zero, Real.norm_eq_abs] using hEG'
        exact h1.trans hω
    have hmeas_le : (P θ).real E_G ≤ (P θ).real E_F :=
      ENNReal.toReal_mono (measure_ne_top (P θ) E_F) (measure_mono_ae hsub_ae)
    have hmarkov : ε * (P θ).real E_F ≤ B n := by
      have h1 : ε * (P θ).real E_F = ∫ _ in E_F, ε ∂P θ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : (∫ _ in E_F, ε ∂P θ) ≤ ∫ ω in E_F, F n θ ω ∂P θ :=
        setIntegral_mono_on (integrable_const ε).integrableOn (hF_int n θ).integrableOn hEF_m
          fun _ hω ↦ hω
      have h3 : (∫ ω in E_F, F n θ ω ∂P θ) ≤ ∫ ω, F n θ ω ∂P θ :=
        setIntegral_le_integral (hF_int n θ) (Eventually.of_forall (hF_nn n θ))
      exact (h1.trans_le (h2.trans h3)).trans (hF_expect n θ)
    refine hmeas_le.trans ?_
    have hm := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.2 hε.le)
    rwa [inv_mul_cancel_left₀ hε.ne'] at hm
  · have : IsEmpty Θ := not_nonempty_iff.1 hΘ
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact mul_nonneg (inv_nonneg.2 hε.le) (hB_nn n)

private lemma sqrt_n_mul_ridge_gcv_inf_tendsto_zero {Θ Ω H_Z : Type*} [MeasurableSpace Ω]
    {κ : Θ → Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Z : Θ → Ω → H_Z} (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    (b_Z : (θ : Θ) → HilbertBasis (κ θ) ℝ H_Z) {μ : (θ : Θ) → κ θ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    {M_Z : ℝ} (hMZ : ∀ θ, ∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ ≤ M_Z)
    (heig_tendsto : Tendsto
      (fun γ : ℝ ↦ sSup (Set.range fun θ : Θ ↦ ∑' k : κ θ, min (μ θ k) γ)) (𝓝[>] 0) (𝓝 0)) :
    let B_inf : ℕ → ℝ := fun n ↦
      if n = 0 then 0
      else Real.sqrt (n : ℝ) *
        sSup (Set.range fun θ : Θ ↦
          sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0))
    (∀ n, 0 ≤ B_inf n) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ θ : Θ,
      Real.sqrt (n : ℝ) *
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) ≤
        B_inf n) ∧
    Tendsto B_inf atTop (𝓝 0) := by
  intro B_inf
  have hμ_props : ∀ θ : Θ, (∀ k : κ θ, 0 ≤ μ θ k) ∧ Summable (μ θ) ∧
      (∑' k : κ θ, μ θ k) ≤ max M_Z 0 := fun θ ↦ by
    have : Countable (κ θ) := countable_hilbertBasis_index (b_Z θ)
    have hinner : ∀ k : κ θ, ∫ ω, ⟪Z θ ω, b_Z θ k⟫_ℝ ^ 2 ∂P θ = μ θ k := fun k ↦ by
      have h1 := inner_crossCovOp (hZ_lp2 θ) (hZ_lp2 θ) (b_Z θ k) (b_Z θ k)
      rw [hZ_mean θ] at h1
      simp only [sub_zero, ← sq] at h1
      rw [← h1]
      change ⟪covOp (P θ) (Z θ) (b_Z θ k), b_Z θ k⟫_ℝ = μ θ k
      rw [hcoveig θ k, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        (b_Z θ).orthonormal.1 k, one_pow, mul_one]
    have hnn : ∀ k : κ θ, 0 ≤ μ θ k := fun k ↦ by
      rw [← hinner k]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hparseval : ∀ ω, HasSum (fun k : κ θ ↦ ⟪Z θ ω, b_Z θ k⟫_ℝ ^ 2) (‖Z θ ω‖ ^ 2) := fun ω ↦ by
      simpa only [real_inner_comm (Z θ ω) (b_Z θ _), ← sq, real_inner_self_eq_norm_sq] using
        (b_Z θ).hasSum_inner_mul_inner (Z θ ω) (Z θ ω)
    have hZ2_int : Integrable (fun ω ↦ ‖Z θ ω‖ ^ 2) (P θ) :=
      (hZ_lp2 θ).integrable_norm_pow (by norm_num)
    have hk_int : ∀ k : κ θ, Integrable (fun ω ↦ ⟪Z θ ω, b_Z θ k⟫_ℝ ^ 2) (P θ) := fun k ↦
      ((innerSLFlip ℝ (b_Z θ k)).comp_memLp' (hZ_lp2 θ)).integrable_sq
    have henn : (∑' k : κ θ, ENNReal.ofReal (μ θ k)) =
        ENNReal.ofReal (∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ) := by
      have hlk : ∀ k : κ θ,
          ENNReal.ofReal (μ θ k) = ∫⁻ ω, ENNReal.ofReal (⟪Z θ ω, b_Z θ k⟫_ℝ ^ 2) ∂P θ := fun k ↦ by
        rw [← hinner k, ofReal_integral_eq_lintegral_ofReal (hk_int k)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simp_rw [hlk]
      rw [← lintegral_tsum fun k ↦ (hk_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hZ2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← (hparseval ω).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hparseval ω).summable]
    have hsum : Summable (μ θ) :=
      (ENNReal.summable_toReal (henn.symm ▸ ENNReal.ofReal_ne_top)).congr
        fun k ↦ ENNReal.toReal_ofReal (hnn k)
    have hts : (∑' k : κ θ, μ θ k) ≤ max M_Z 0 := by
      have h1 : ENNReal.ofReal (∑' k : κ θ, μ θ k) = ENNReal.ofReal (∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum, henn]
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (tsum_nonneg hnn),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
      exact h2.le.trans ((hMZ θ).trans (le_max_left M_Z 0))
    exact ⟨hnn, hsum, hts⟩
  have hB_nn : ∀ n, 0 ≤ B_inf n := fun n ↦ by
    dsimp only [B_inf]
    split_ifs with hn0
    · exact le_rfl
    · refine mul_nonneg (Real.sqrt_nonneg _) (Real.sSup_nonneg ?_)
      rintro _ ⟨θ, rfl⟩
      refine Real.sInf_nonneg ?_
      rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
      have hts : 0 ≤ ∑' k : κ θ, min (μ θ k) γ :=
        tsum_nonneg fun k ↦ le_min ((hμ_props θ).1 k) hγ.le
      positivity
  have hB_ge : ∀ {n : ℕ}, 1 ≤ n → ∀ θ : Θ,
      Real.sqrt (n : ℝ) *
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) ≤
        B_inf n := by
    intro n hn θ
    have hn0 : n ≠ 0 := by omega
    dsimp only [B_inf]
    simp only [hn0, ↓reduceIte]
    have hbdd := bddAbove_ridge_gcv_inf_of_l2_bound P hZ_lp2 hZ_mean b_Z hcoveig hMZ n hn
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨θ, rfl⟩) (Real.sqrt_nonneg _)
  refine ⟨hB_nn, hB_ge, ?_⟩
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 3) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le_ε3 : δ ≤ ε / 3 := min_le_left _ _
    obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.1 heig_tendsto) (δ ^ 2) (sq_pos_of_pos hδ_pos)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r₀⁻¹ ^ 2 + 1)
    refine ⟨max N₀ 1, fun n hn_max ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn_max
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hn_gt_r : r₀⁻¹ ^ 2 < (n : ℝ) := by
      have h := hN₀.trans (Nat.cast_le.2 (le_of_max_le_left hn_max))
      linarith
    have hinv_rt_lt : (Real.sqrt (n : ℝ))⁻¹ < r₀ := by
      have h1 : r₀⁻¹ < Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (inv_nonneg.2 hr₀_pos.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt_r
      exact inv_lt_of_inv_lt₀ hr₀_pos h1
    let γ_n : ℝ := δ / Real.sqrt (n : ℝ)
    have hγn_pos : 0 < γ_n := div_pos hδ_pos hrt_pos
    have hγn_lt_r : γ_n < r₀ := by
      calc γ_n = δ * (Real.sqrt (n : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hδ_le1 (by positivity)
        _ < r₀ := by rw [one_mul]; exact hinv_rt_lt
    have hΦ_bdd : BddAbove (Set.range fun θ : Θ ↦ ∑' k : κ θ, min (μ θ k) γ_n) := by
      refine ⟨max M_Z 0, ?_⟩
      rintro _ ⟨θ, rfl⟩
      obtain ⟨hnn, hsum, hts⟩ := hμ_props θ
      have hs_min : Summable (fun k : κ θ ↦ min (μ θ k) γ_n) :=
        Summable.of_nonneg_of_le (fun k ↦ le_min (hnn k) hγn_pos.le)
          (fun _ ↦ min_le_left _ _) hsum
      exact (Summable.tsum_le_tsum (fun _ ↦ min_le_left _ _) hs_min hsum).trans hts
    have hΦ_lt : sSup (Set.range fun θ : Θ ↦ ∑' k : κ θ, min (μ θ k) γ_n) < δ ^ 2 := by
      have hd := hr₀_bd (Set.mem_Ioi.2 hγn_pos) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hγn_pos]; exact hγn_lt_r)
      have hΦ_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦ ∑' k : κ θ, min (μ θ k) γ_n) :=
        Real.sSup_nonneg (by
          rintro _ ⟨θ, rfl⟩
          exact tsum_nonneg fun k ↦ le_min ((hμ_props θ).1 k) hγn_pos.le)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hΦ_nn] at hd
    have hsup_le : sSup (Set.range fun θ : Θ ↦
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0)) ≤
        2 * δ / Real.sqrt (n : ℝ) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      have hbdd_inf : BddBelow ((fun γ : ℝ ↦
          (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) :=
        ⟨0, by
          rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
          have hts : 0 ≤ ∑' k : κ θ, min (μ θ k) γ :=
            tsum_nonneg fun k ↦ le_min ((hμ_props θ).1 k) hγ.le
          positivity⟩
      refine (csInf_le hbdd_inf ⟨γ_n, hγn_pos, rfl⟩).trans ?_
      dsimp only
      have hφ_le : (∑' k : κ θ, min (μ θ k) γ_n) ≤ δ ^ 2 :=
        (le_csSup hΦ_bdd ⟨θ, rfl⟩).trans hΦ_lt.le
      have hγn_mul : γ_n * (n : ℝ) = δ * Real.sqrt (n : ℝ) := by
        dsimp only [γ_n]
        have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt hn_pos.le).symm
        nth_rw 2 [hsq]
        field_simp [hrt_pos.ne']
      rw [hγn_mul]
      calc (δ * Real.sqrt (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ_n) + γ_n
          ≤ (δ * Real.sqrt (n : ℝ))⁻¹ * (δ ^ 2) + δ / Real.sqrt (n : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hφ_le (by positivity)) (le_of_eq rfl)
        _ = 2 * δ / Real.sqrt (n : ℝ) := by
            field_simp [hδ_pos.ne', hrt_pos.ne']; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn n)]
    dsimp only [B_inf]
    simp only [hn0, ↓reduceIte]
    calc Real.sqrt (n : ℝ) * sSup (Set.range fun θ : Θ ↦
            sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0))
        ≤ Real.sqrt (n : ℝ) * (2 * δ / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsup_le hrt_pos.le
      _ = 2 * δ := mul_div_cancel₀ _ hrt_pos.ne'
      _ ≤ 2 * (ε / 3) := by linarith
      _ < ε := by linarith
  · have : IsEmpty Θ := not_nonempty_iff.1 hΘ
    have h0 : B_inf = fun _ ↦ 0 := by
      ext n; dsimp only [B_inf]; split_ifs <;> simp [Set.range_eq_empty, Real.sSup_empty]
    rw [h0]
    exact tendsto_const_nhds

private lemma ridge_ghcm_uv_seq_ae {Ω H_Z H_X H_Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [NormedAddCommGroup H_Y] [mZ : MeasurableSpace H_Z]
    {P₀ : Measure Ω}
    {Z Zk : Ω → H_Z} {Xk : Ω → H_X} {Yk : Ω → H_Y}
    {SX : H_Z → H_X} {SY : H_Z → H_Y}
    {uP vP : H_Z → ℝ} {C_uv : ℝ}
    (hZ_m : Measurable Z) (hZk_m : Measurable Zk)
    (huP_m : Measurable uP) (hvP_m : Measurable vP)
    (hid_Z : IdentDistrib Zk Z P₀ P₀)
    (hbd : ∀ᵐ ω ∂P₀, max (uP (Z ω)) (vP (Z ω)) ≤ C_uv)
    (hu_ce : P₀[(fun ω ↦ ‖Xk ω - SX (Zk ω)‖ ^ 2) | mZ.comap Zk] =ᵐ[P₀] fun ω ↦ uP (Zk ω))
    (hv_ce : P₀[(fun ω ↦ ‖Yk ω - SY (Zk ω)‖ ^ 2) | mZ.comap Zk] =ᵐ[P₀] fun ω ↦ vP (Zk ω)) :
    ∀ᵐ ω ∂P₀,
      (0 ≤ uP (Zk ω) ∧ uP (Zk ω) ≤ C_uv) ∧
      (0 ≤ vP (Zk ω) ∧ vP (Zk ω) ≤ C_uv) := by
  have hbd_Z : ∀ᵐ ω ∂P₀, max (uP (Zk ω)) (vP (Zk ω)) ≤ C_uv := by
    let S_bad : Set H_Z := {z | ¬ max (uP z) (vP z) ≤ C_uv}
    have hS_m : MeasurableSet S_bad :=
      (measurableSet_le (huP_m.max hvP_m) measurable_const).compl
    have h0 : P₀ (Z ⁻¹' S_bad) = 0 := ae_iff.1 hbd
    have heq : P₀ (Zk ⁻¹' S_bad) = P₀ (Z ⁻¹' S_bad) := by
      rw [← Measure.map_apply hZk_m hS_m, ← Measure.map_apply hZ_m hS_m, hid_Z.map_eq]
    exact ae_iff.2 (heq.trans h0)
  have hu_nn : 0 ≤ᵐ[P₀] fun ω ↦ uP (Zk ω) := by
    filter_upwards [condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (μ := P₀) (m := mZ.comap Zk) (f := fun ω ↦ ‖Xk ω - SX (Zk ω)‖ ^ 2), hu_ce] with ω h1 h2
    exact h1.trans_eq h2
  have hv_nn : 0 ≤ᵐ[P₀] fun ω ↦ vP (Zk ω) := by
    filter_upwards [condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (μ := P₀) (m := mZ.comap Zk) (f := fun ω ↦ ‖Yk ω - SY (Zk ω)‖ ^ 2), hv_ce] with ω h1 h2
    exact h1.trans_eq h2
  filter_upwards [hbd_Z, hu_nn, hv_nn] with ω hmax hu0 hv0
  exact ⟨⟨hu0, (le_max_left _ _).trans hmax⟩, ⟨hv0, (le_max_right _ _).trans hmax⟩⟩

private lemma ridge_prod_mspe_prob_zero {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {M_f M_g : ℕ → Θ → Ω → ℝ} {B_sqrt : ℕ → ℝ}
    (hMf_m : ∀ n θ, Measurable (M_f n θ)) (hMg_m : ∀ n θ, Measurable (M_g n θ))
    (hMf_nn : ∀ n θ ω, 0 ≤ M_f n θ ω) (hMg_nn : ∀ n θ ω, 0 ≤ M_g n θ ω)
    (hMf_int : ∀ n θ, Integrable (M_f n θ) (P θ))
    (hMg_int : ∀ n θ, Integrable (M_g n θ) (P θ))
    (hBsqrt_nn : ∀ n, 0 ≤ B_sqrt n)
    (hMf_sqrt_bd : ∀ (n : ℕ) θ, Real.sqrt (n : ℝ) * (∫ ω, M_f n θ ω ∂P θ) ≤ B_sqrt n)
    (hMg_sqrt_bd : ∀ (n : ℕ) θ, Real.sqrt (n : ℝ) * (∫ ω, M_g n θ ω ∂P θ) ≤ B_sqrt n)
    (hBsqrt_tend : Tendsto B_sqrt atTop (𝓝 0)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) * M_f n θ ω * M_g n θ ω) (fun _ _ ↦ 0) := by
  let F_cs : ℕ → Θ → Ω → ℝ := fun n θ ω ↦
    Real.sqrt ((Real.sqrt (n : ℝ) * M_f n θ ω) * (Real.sqrt (n : ℝ) * M_g n θ ω))
  have hFcs_m : ∀ n θ, Measurable (F_cs n θ) := fun n θ ↦
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.mul (hMf_m n θ)).mul (measurable_const.mul (hMg_m n θ)))
  have hcs := fun n θ ↦ integral_sqrt_mul_le_sqrt_mul_sqrt
    (fun ω ↦ mul_nonneg (Real.sqrt_nonneg _) (hMf_nn n θ ω))
    (fun ω ↦ mul_nonneg (Real.sqrt_nonneg _) (hMg_nn n θ ω))
    ((hMf_int n θ).const_mul (Real.sqrt (n : ℝ)))
    ((hMg_int n θ).const_mul (Real.sqrt (n : ℝ)))
  have hFcs_prob : UniformlyConvergesInProb P F_cs (fun _ _ ↦ 0) :=
    uniformlyConvergesInProb_zero_of_ae_le_expect_bound P hFcs_m
      (fun _ _ _ ↦ Real.sqrt_nonneg _)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
      (fun n θ ↦ (hcs n θ).1) hBsqrt_nn
      (fun n θ ↦ by
        refine (hcs n θ).2.trans ?_
        rw [integral_const_mul, integral_const_mul]
        calc Real.sqrt (Real.sqrt (n : ℝ) * ∫ ω, M_f n θ ω ∂P θ) *
                Real.sqrt (Real.sqrt (n : ℝ) * ∫ ω, M_g n θ ω ∂P θ)
            ≤ Real.sqrt (B_sqrt n) * Real.sqrt (B_sqrt n) :=
              mul_le_mul (Real.sqrt_le_sqrt (hMf_sqrt_bd n θ))
                (Real.sqrt_le_sqrt (hMg_sqrt_bd n θ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = B_sqrt n := Real.mul_self_sqrt (hBsqrt_nn n))
      hBsqrt_tend
  intro ε hε
  have hset_eq : ∀ (n : ℕ) θ,
      {ω | ε ≤ ‖(n : ℝ) * M_f n θ ω * M_g n θ ω - 0‖} =
        {ω | Real.sqrt ε ≤ ‖F_cs n θ ω - 0‖} := fun n θ ↦ by
    ext ω
    have hprod_eq : (Real.sqrt (n : ℝ) * M_f n θ ω) * (Real.sqrt (n : ℝ) * M_g n θ ω) =
        (n : ℝ) * M_f n θ ω * M_g n θ ω := by
      calc (Real.sqrt (n : ℝ) * M_f n θ ω) * (Real.sqrt (n : ℝ) * M_g n θ ω)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * M_f n θ ω * M_g n θ ω := by ring
        _ = (n : ℝ) * M_f n θ ω * M_g n θ ω := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hnn1 : 0 ≤ (n : ℝ) * M_f n θ ω * M_g n θ ω :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hMf_nn n θ ω)) (hMg_nn n θ ω)
    dsimp only [F_cs]
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, hprod_eq,
      abs_of_nonneg hnn1, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨fun h ↦ Real.sqrt_le_sqrt h, fun h ↦ by
      have hs := mul_le_mul h h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hε.le, Real.mul_self_sqrt hnn1] at hs⟩
  simp_rw [hset_eq]
  exact hFcs_prob (Real.sqrt ε) (Real.sqrt_pos.2 hε)

private lemma ridge_weighted_mspe_prob_zero {Θ Ω H_Z H_X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_X]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Z_seq : ℕ → Θ → Ω → H_Z}
    {f_true : Θ → H_Z → H_X}
    {f_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {w_P : Θ → H_Z → ℝ} {C_uv : ℝ} (hCuv_pos : 0 < C_uv)
    {B_sqrt : ℕ → ℝ} (hBsqrt_nn : ∀ n, 0 ≤ B_sqrt n)
    (hBsqrt_tend : Tendsto B_sqrt atTop (𝓝 0))
    (hM_m : ∀ n θ,
      Measurable (fun ω ↦ ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω)))
    (hM_int : ∀ n θ,
      Integrable (fun ω ↦ ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω))
        (P θ))
    (hM_sqrt_bd : ∀ (n : ℕ) θ,
      Real.sqrt (n : ℝ) *
        (∫ ω, ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) ∂P θ) ≤
        B_sqrt n)
    (hw_ae : ∀ k θ, ∀ᵐ ω ∂P θ, 0 ≤ w_P θ (Z_seq k θ ω) ∧ w_P θ (Z_seq k θ ω) ≤ C_uv) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ f_true θ (Z_seq i θ ω))
        (fun i ↦ f_hat n θ i ω) (fun i ↦ w_P θ (Z_seq i θ ω))) (fun _ _ ↦ 0) := by
  have hM_nn : ∀ n θ ω,
      0 ≤ ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) :=
    fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hM_bd : ∀ n θ,
      (∫ ω, ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) ∂P θ) ≤
        B_sqrt n := fun n θ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [ghcmMSPE, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero]
      exact hBsqrt_nn 0
    · have hrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
      have hnn :
          0 ≤ ∫ ω, ghcmMSPE (fun i ↦ f_true θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) ∂P θ :=
        integral_nonneg (hM_nn n θ)
      exact ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hrt1 hnn)).trans
        (hM_sqrt_bd n θ)
  exact uniformlyConvergesInProb_zero_of_ae_le_expect_bound P
    (fun n θ ↦ (hM_m n θ).const_mul C_uv)
    (fun n θ ω ↦ mul_nonneg hCuv_pos.le (hM_nn n θ ω))
    (fun n θ ↦ by
      filter_upwards [ae_all_iff.2 (fun i : Fin n ↦ hw_ae i θ)] with ω hω
      have hnn : 0 ≤ ghcmWeightedMSPE (fun i ↦ f_true θ (Z_seq i θ ω))
          (fun i ↦ f_hat n θ i ω) (fun i ↦ w_P θ (Z_seq i θ ω)) :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hω i).1)
      rw [abs_of_nonneg hnn]
      dsimp only [ghcmWeightedMSPE, ghcmMSPE]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖f_true θ (Z_seq i θ ω) - f_hat n θ i ω‖ ^ 2 * w_P θ (Z_seq i θ ω)
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖f_true θ (Z_seq i θ ω) - f_hat n θ i ω‖ ^ 2 * C_uv :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hω i).2 (sq_nonneg _))
              (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
        _ = C_uv * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖f_true θ (Z_seq i θ ω) - f_hat n θ i ω‖ ^ 2) := by
            rw [← Finset.sum_mul]; ring)
    (fun n θ ↦ (hM_int n θ).const_mul C_uv)
    (fun n ↦ mul_nonneg hCuv_pos.le (hBsqrt_nn n))
    (fun n θ ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM_bd n θ) hCuv_pos.le)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := C_uv)).mul hBsqrt_tend)

private lemma ridge_single_response_mspe_props {Θ Ω H_Z H_X : Type*}
    {κ : Θ → Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H_X} {Z : Θ → Ω → H_Z}
    {X_seq : ℕ → Θ → Ω → H_X} {Z_seq : ℕ → Θ → Ω → H_Z}
    (S : Θ → HSOp H_Z H_X)
    {C_S C_uv : ℝ} (hCS_pos : 0 < C_S) (hCuv_pos : 0 < C_uv)
    (hS_le : ∀ θ, ‖S θ‖ ≤ C_S)
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (hindep_XZ : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hid_XZ : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ))
    (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    (b_Z : (θ : Θ) → HilbertBasis (κ θ) ℝ H_Z) {μ : (θ : Θ) → κ θ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    (hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - (S θ).op (Z θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hε_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ C_uv)
    {B_inf : ℕ → ℝ} (hBinf_nn : ∀ n, 0 ≤ B_inf n)
    (hBinf_ge : ∀ {n : ℕ}, 1 ≤ n → ∀ θ : Θ,
      Real.sqrt (n : ℝ) *
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) ≤
        B_inf n) :
    let f_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦
      ridgeGCVFitted (fun k : Fin n ↦ Z_seq k θ ω) (fun k : Fin n ↦ X_seq k θ ω) i
    (∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance] (f_hat n θ i)) ∧
    (∀ n θ,
      Measurable (fun ω ↦
        ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω))) ∧
    (∀ n θ,
      Integrable (fun ω ↦
        ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω)) (P θ)) ∧
    (∀ (n : ℕ) θ,
      Real.sqrt (n : ℝ) *
        (∫ ω, ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) ∂P θ) ≤
        max C_uv (C_S ^ 2) * B_inf n) := by
  intro f_hat
  have hid_Z : ∀ k θ, IdentDistrib (Z_seq k θ) (Z θ) (P θ) (P θ) := fun k θ ↦
    (hid_XZ k θ).comp measurable_snd
  have hZk_lp2 : ∀ k θ, MemLp (Z_seq k θ) 2 (P θ) := fun k θ ↦
    (hid_Z k θ).memLp_iff.2 (hZ_lp2 θ)
  have hεk_lp2 : ∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ) :=
    fun k θ ↦
      ((hid_XZ k θ).comp (measurable_fst.sub
        ((S θ).op.continuous.measurable.comp measurable_snd))).memLp_iff.2 (hε_lp2 θ)
  have hmF : ∀ n θ,
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance ≤ m₀ :=
    fun n θ ↦ (Measurable.of_eval fun k : Fin n ↦
      (hX_seq_meas k θ).prodMk (hZ_seq_meas k θ)).comap_le
  have hf_hat_sm : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance] (f_hat n θ i) :=
    fun n θ i ↦ stronglyMeasurable_ridgeGCVFitted (fun k ↦ X_seq k θ) (fun k ↦ Z_seq k θ) i
  have hM_m : ∀ n θ,
      Measurable (fun ω ↦
        ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω)) := fun n θ ↦
    (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
      ((((S θ).op.continuous.measurable.comp (hZ_seq_meas i θ)).sub
        ((hf_hat_sm n θ i).mono (hmF n θ)).measurable).norm).pow_const 2).const_mul _
  have hM_int : ∀ n θ,
      Integrable (fun ω ↦
        ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω)) (P θ) :=
    fun n θ ↦
      ridgeFitted_mspe_integrable (S θ) (hZ_seq_meas · θ) (hZk_lp2 · θ) (hεk_lp2 · θ) (n := n)
        (γ_sel := fun z : Fin n → H_Z ↦ ridgeGCVGamma (normGramMatrix z))
        measurable_ridgeGCVGamma_normGram
  have hM_sqrt : ∀ (n : ℕ) θ,
      Real.sqrt (n : ℝ) *
        (∫ ω, ghcmMSPE (fun i ↦ (S θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) ∂P θ) ≤
        max C_uv (C_S ^ 2) * B_inf n := fun n θ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
      exact mul_nonneg (le_max_of_le_left hCuv_pos.le) (hBinf_nn 0)
    · have h19 := (lemma19_ridge_gcv_mspe_upper_bound P S hCS_pos hCuv_pos hS_le hX_seq_meas
        hZ_seq_meas hindep_XZ hid_XZ hZ_lp2 hZ_mean b_Z hcoveig hεk_lp2 hε_ce hε_var hn_pos).2.1 θ
      have hm := mul_le_mul_of_nonneg_left h19 (Real.sqrt_nonneg (n : ℝ))
      have hrw : Real.sqrt (n : ℝ) *
          (max C_uv (C_S ^ 2) *
            sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) ''
              Set.Ioi 0)) =
          max C_uv (C_S ^ 2) *
            (Real.sqrt (n : ℝ) *
              sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) ''
                Set.Ioi 0)) := by ring
      exact hm.trans (hrw.le.trans
        (mul_le_mul_of_nonneg_left (hBinf_ge hn_pos θ) (le_max_of_le_left hCuv_pos.le)))
  exact ⟨hf_hat_sm, hM_m, hM_int, hM_sqrt⟩

/-- **Theorem 5 (`thm:kernel-regression-ghcm`, `article.tex:890–910, 3601–3629`)**:
let $\tilde{\mathcal{P}}_0 = \{P_\theta\}_{\theta \in \Theta} \subset \mathcal{P}_0$ satisfy the
Hilbertian linear regression models $X_\theta = \mathscr{S}^X_\theta Z_\theta + \varepsilon_\theta$
and $Y_\theta = \mathscr{S}^Y_\theta Z_\theta + \xi_\theta$ (`eq:x_mod`, `eq:y_mod`), Conditions
(iii) and (iv) of Theorem 2, and Equation (14) (`eq:degen`), and suppose further that:
1. $\sup_{\theta \in \Theta} \max(\lVert \mathscr{S}^X_\theta \rVert_{\mathrm{HS}},
   \lVert \mathscr{S}^Y_\theta \rVert_{\mathrm{HS}}) \le C_S < \infty$,
2. $\max(u_\theta(Z_\theta), v_\theta(Z_\theta)) \le C_{uv} < \infty$ $P_\theta$-almost surely for
   all $\theta \in \Theta$, and
3. $\sup_{\theta \in \Theta} \mathbb{E}_\theta \lVert Z_\theta \rVert^2 \le M_Z < \infty$ (with
   centred $Z_\theta$) and $\lim_{\gamma \downarrow 0} \sup_{\theta \in \Theta} \sum_k
   \min(\mu_{\theta, k}, \gamma) = 0$, where $(\mu_{\theta, k})_{k \in \kappa_\theta}$ are the
   eigenvalues of $\mathrm{Cov}_\theta(Z_\theta)$.

Then the $\alpha$-level GHCM test $\psi_n$ (`ghcmTest α`) formed from the closed-ray GCV ridge
regression fitted values $\hat{f}(Z_{i, \theta}) = \hat{\mathscr{S}}^X(Z_{i, \theta})$ and
$\hat{g}(Z_{i, \theta}) = \hat{\mathscr{S}}^Y(Z_{i, \theta})$ (`ridgeGCVFitted`, Eq. 22) has uniform
asymptotic level $\alpha$:
\[
  \lim_{n \to \infty} \sup_{\theta \in \Theta} |\mathbb{P}_\theta(\psi_n = 1) - \alpha| = 0.
\] -/
theorem thm5_ridge_regression_ghcm_uniform_level {Θ Ω ι_X ι_Y H_Z H_X H_Y : Type*}
    {κ : Θ → Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {X : Θ → Ω → H_X} {Y : Θ → Ω → H_Y} {Z : Θ → Ω → H_Z}
    {X_seq : ℕ → Θ → Ω → H_X} {Y_seq : ℕ → Θ → Ω → H_Y} {Z_seq : ℕ → Θ → Ω → H_Z}
    (S_X : Θ → HSOp H_Z H_X) (S_Y : Θ → HSOp H_Z H_Y)
    {u_P : Θ → H_Z → ℝ} {v_P : Θ → H_Z → ℝ}
    (hX_meas : ∀ θ, Measurable (X θ)) (hY_meas : ∀ θ, Measurable (Y θ))
    (hZ_meas : ∀ θ, Measurable (Z θ))
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hY_seq_meas : ∀ k θ, Measurable (Y_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (huP_meas : ∀ θ, Measurable (u_P θ)) (hvP_meas : ∀ θ, Measurable (v_P θ))
    (hindep_sample : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hident_sample : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Y θ ω, Z θ ω)) (P θ) (P θ))
    (hCI : ∀ θ, CondIndepRV (P θ) (X θ) (Y θ) (Z θ))
    (hCI_seq : ∀ k θ, CondIndepRV (P θ) (X_seq k θ) (Y_seq k θ) (Z_seq k θ))
    (hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - (S_X θ).op (Z θ ω)) 2 (P θ))
    (hξ_lp2 : ∀ θ, MemLp (fun ω ↦ Y θ ω - (S_Y θ).op (Z θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hξ_ce : ∀ k θ,
      (P θ)[(fun ω ↦ Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hu_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] =ᵐ[P θ] fun ω ↦ u_P θ (Z_seq k θ ω))
    (hv_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] =ᵐ[P θ] fun ω ↦ v_P θ (Z_seq k θ ω))
    -- Condition (i) of Theorem 5 (`article.tex:895`)
    {C_S : ℝ} (hCS_pos : 0 < C_S)
    (hcond_5i : ∀ θ, max ‖S_X θ‖ ‖S_Y θ‖ ≤ C_S)
    -- Condition (ii) of Theorem 5 (`article.tex:896`)
    {C_uv : ℝ} (hCuv_pos : 0 < C_uv)
    (hcond_5ii : ∀ θ, ∀ᵐ ω ∂P θ, max (u_P θ (Z θ ω)) (v_P θ (Z θ ω)) ≤ C_uv)
    -- Condition (iii) of Theorem 5 (`article.tex:897`)
    (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    {M_Z : ℝ} (hMZ : ∀ θ, ∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ ≤ M_Z)
    (b_Z : (θ : Θ) → HilbertBasis (κ θ) ℝ H_Z) {μ : (θ : Θ) → κ θ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    (hcond_5iii : Tendsto
      (fun γ : ℝ ↦ sSup (Set.range fun θ : Θ ↦ ∑' k : κ θ, min (μ θ k) γ)) (𝓝[>] 0) (𝓝 0))
    -- Conditions (iii) & (iv) of Theorem 2 and Equation (14) (`article.tex:892`)
    {c_var η K_mom c_op : ℝ} (hc_var : 0 < c_var) (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hc_op_pos : 0 < c_op)
    (hmom_low : ∀ θ, c_var ≤ ∫ ω,
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ 2 * ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ 2 ∂P θ)
    (hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ (2 + η) ∂P θ ≤
        K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, X θ ω - (S_X θ).op (Z θ ω)⟫_ℝ ^ 2 *
          ⟪b_Y p.1.2, Y θ ω - (S_Y θ).op (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    (heq14_degen : ∀ θ, c_op ≤
      ‖(ghcmPopCov (P θ) (fun ω ↦ X θ ω - (S_X θ).op (Z θ ω))
        (fun ω ↦ Y θ ω - (S_Y θ).op (Z θ ω))).op‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let f_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦
      ridgeGCVFitted (fun k : Fin n ↦ Z_seq k θ ω) (fun k : Fin n ↦ X_seq k θ ω) i
    let g_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦
      ridgeGCVFitted (fun k : Fin n ↦ Z_seq k θ ω) (fun k : Fin n ↦ Y_seq k θ ω) i
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ X_seq i θ ω - f_hat n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ Y_seq i θ ω - g_hat n θ i ω
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |(P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} - α|))
      atTop (𝓝 0) := by
  intro f_hat g_hat ε_hat ξ_hat
  have hSX_le : ∀ θ, ‖S_X θ‖ ≤ C_S := fun θ ↦ (le_max_left _ _).trans (hcond_5i θ)
  have hSY_le : ∀ θ, ‖S_Y θ‖ ≤ C_S := fun θ ↦ (le_max_right _ _).trans (hcond_5i θ)
  have hid_XZ : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ) := fun k θ ↦
    (hident_sample k θ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hid_YZ : ∀ k θ, IdentDistrib (fun ω ↦ (Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (Y θ ω, Z θ ω)) (P θ) (P θ) := fun k θ ↦
    (hident_sample k θ).comp measurable_snd
  have hid_Z : ∀ k θ, IdentDistrib (Z_seq k θ) (Z θ) (P θ) (P θ) := fun k θ ↦
    (hid_YZ k θ).comp measurable_snd
  have hindep_XZ : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp (fun _ p ↦ (p.1, p.2.2))
      (fun _ ↦ measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hindep_YZ : ∀ θ, iIndepFun (fun k ω ↦ (Y_seq k θ ω, Z_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hZk_lp2 : ∀ k θ, MemLp (Z_seq k θ) 2 (P θ) := fun k θ ↦
    (hid_Z k θ).memLp_iff.2 (hZ_lp2 θ)
  have hεk_lp2 : ∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)) 2 (P θ) :=
    fun k θ ↦
      ((hid_XZ k θ).comp (measurable_fst.sub
        ((S_X θ).op.continuous.measurable.comp measurable_snd))).memLp_iff.2 (hε_lp2 θ)
  have hξk_lp2 : ∀ k θ, MemLp (fun ω ↦ Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)) 2 (P θ) :=
    fun k θ ↦
      ((hid_YZ k θ).comp (measurable_fst.sub
        ((S_Y θ).op.continuous.measurable.comp measurable_snd))).memLp_iff.2 (hξ_lp2 θ)
  have huv_seq_ae : ∀ k θ,
      ∀ᵐ ω ∂P θ,
        (0 ≤ u_P θ (Z_seq k θ ω) ∧ u_P θ (Z_seq k θ ω) ≤ C_uv) ∧
        (0 ≤ v_P θ (Z_seq k θ ω) ∧ v_P θ (Z_seq k θ ω) ≤ C_uv) := fun k θ ↦
    ridge_ghcm_uv_seq_ae (hZ_meas θ) (hZ_seq_meas k θ) (huP_meas θ) (hvP_meas θ) (hid_Z k θ)
      (hcond_5ii θ) (hu_ce k θ) (hv_ce k θ)
  have hε_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ C_uv := fun k θ ↦ by
    filter_upwards [hu_ce k θ, huv_seq_ae k θ] with ω h1 h2
    exact h1.le.trans h2.1.2
  have hξ_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ C_uv := fun k θ ↦ by
    filter_upwards [hv_ce k θ, huv_seq_ae k θ] with ω h1 h2
    exact h1.le.trans h2.2.2
  obtain ⟨hBinf_nn, hBinf_ge, hBinf_tend⟩ := sqrt_n_mul_ridge_gcv_inf_tendsto_zero P hZ_lp2
    hZ_mean b_Z hcoveig hMZ hcond_5iii
  let C_max : ℝ := max C_uv (C_S ^ 2)
  have hCmax_pos : 0 < C_max := lt_max_of_lt_left hCuv_pos
  let B_sqrt : ℕ → ℝ := fun n ↦
    C_max *
      if n = 0 then 0
      else Real.sqrt (n : ℝ) *
        sSup (Set.range fun θ : Θ ↦
          sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0))
  have hBsqrt_nn : ∀ n, 0 ≤ B_sqrt n := fun n ↦ mul_nonneg hCmax_pos.le (hBinf_nn n)
  have hBsqrt_tend : Tendsto B_sqrt atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_max)).mul hBinf_tend
  obtain ⟨hf_hat_sm, hMf_m, hMf_int, hMf_sqrt_bd⟩ :=
    ridge_single_response_mspe_props P S_X hCS_pos hCuv_pos hSX_le hX_seq_meas hZ_seq_meas
      hindep_XZ hid_XZ hZ_lp2 hZ_mean b_Z hcoveig hε_lp2 hε_ce hε_var hBinf_nn hBinf_ge
  obtain ⟨hg_hat_sm, hMg_m, hMg_int, hMg_sqrt_bd⟩ :=
    ridge_single_response_mspe_props P S_Y hCS_pos hCuv_pos hSY_le hY_seq_meas hZ_seq_meas
      hindep_YZ hid_YZ hZ_lp2 hZ_mean b_Z hcoveig hξ_lp2 hξ_ce hξ_var hBinf_nn hBinf_ge
  have hMf_nn : ∀ n θ ω,
      0 ≤ ghcmMSPE (fun i ↦ (S_X θ).op (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) :=
    fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hMg_nn : ∀ n θ ω,
      0 ≤ ghcmMSPE (fun i ↦ (S_Y θ).op (Z_seq i θ ω)) (fun i ↦ g_hat n θ i ω) :=
    fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcond_i := ridge_prod_mspe_prob_zero P hMf_m hMg_m hMf_nn hMg_nn hMf_int hMg_int
    hBsqrt_nn hMf_sqrt_bd hMg_sqrt_bd hBsqrt_tend
  have hcond_ii_f := ridge_weighted_mspe_prob_zero P hCuv_pos hBsqrt_nn hBsqrt_tend
    hMf_m hMf_int hMf_sqrt_bd (fun k θ ↦ (huv_seq_ae k θ).mono fun _ h ↦ h.2)
  have hcond_ii_g := ridge_weighted_mspe_prob_zero P hCuv_pos hBsqrt_nn hBsqrt_tend
    hMg_m hMg_int hMg_sqrt_bd (fun k θ ↦ (huv_seq_ae k θ).mono fun _ h ↦ h.1)
  exact thm3_ghcm_uniform_level P emb_X b_X emb_Y b_Y hX_meas hY_meas hZ_meas hX_seq_meas
    hY_seq_meas hZ_seq_meas (fun θ ↦ (S_X θ).op.continuous.measurable)
    (fun θ ↦ (S_Y θ).op.continuous.measurable) huP_meas hvP_meas hindep_sample hident_sample hCI
    hCI_seq hε_lp2 hξ_lp2 hε_ce hξ_ce hu_ce hv_ce hf_hat_sm hg_hat_sm hcond_i hcond_ii_f
    hcond_ii_g hc_var hη hK_mom hc_op_pos hmom_low hint_mom hmom_high hcond_iv heq14_degen hα0
    hα1

end Theorem5

end Papers.arxiv_2101_07108
