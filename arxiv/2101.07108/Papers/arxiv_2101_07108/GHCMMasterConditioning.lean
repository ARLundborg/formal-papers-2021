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

public import Papers.arxiv_2101_07108.GHCMPopulationCov

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# GHCM Master Conditioning Engine for Asymptotic Normality and Covariance Estimation

Unified asymptotic-normality and trace-class covariance consistency engine for **Appendix C.2.2**
(**Theorem 2**, `article.tex:3056–3171`) and **Appendix C.2.3** (**Theorem 4**,
`article.tex:3253–3270`) of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence
Testing in Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`):

- `ghcm_crossTerm_op_unif_prob_zero`, `ghcm_crossTerm_sq_unif_prob_zero`, and
  `ghcm_crossTerm_unif_prob_zero`: truncation-and-Fatou cross-term bounds requiring no finite
  moments on $\hat{f}^{(n)}$ or $\hat{g}^{(n)}$.
- `isUniformlyTight_sub_expectation_of_schauder` and `ghcm_opStat_asymptotic_normality`: Banach
  centering tightness and uniform Hilbert-Gaussian convergence of the centered GHCM operator
  statistic $\tilde{\mathscr{T}}_n \overset{\mathcal{D}}{\rightrightarrows} \mathcal{N}(0,
  \mathscr{C}_\theta^{\mathrm{cent}})$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Elementary Uniform-in-Probability Helpers and Cross-Term Engines -/

theorem uniform_prob_zero_add {Θ Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {A B : ℕ → Θ → Ω → E}
    (hA : UniformlyConvergesInProb P A (fun _ _ ↦ 0))
    (hB : UniformlyConvergesInProb P B (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P (fun n θ ω ↦ A n θ ω + B n θ ω) (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hA hB ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [(Metric.tendsto_nhds.1 (hA θ_seq (ε / 2) (half_pos hε))) (η / 2) (half_pos hη),
    (Metric.tendsto_nhds.1 (hB θ_seq (ε / 2) (half_pos hε))) (η / 2) (half_pos hη)]
    with n hnA hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnA hnB ⊢
  have hsub : {ω | ε ≤ ‖(A n (θ_seq n) ω + B n (θ_seq n) ω) - 0‖} ⊆
      {ω | ε / 2 ≤ ‖A n (θ_seq n) ω - 0‖} ∪ {ω | ε / 2 ≤ ‖B n (θ_seq n) ω - 0‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, sub_zero, mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    linarith [norm_add_le (A n (θ_seq n) ω) (B n (θ_seq n) ω), hnot.1, hnot.2]
  calc (P (θ_seq n)).real {ω | ε ≤ ‖(A n (θ_seq n) ω + B n (θ_seq n) ω) - 0‖}
      ≤ (P (θ_seq n)).real ({ω | ε / 2 ≤ ‖A n (θ_seq n) ω - 0‖} ∪
          {ω | ε / 2 ≤ ‖B n (θ_seq n) ω - 0‖}) := measureReal_mono hsub
    _ ≤ (P (θ_seq n)).real {ω | ε / 2 ≤ ‖A n (θ_seq n) ω - 0‖} +
          (P (θ_seq n)).real {ω | ε / 2 ≤ ‖B n (θ_seq n) ω - 0‖} := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hnA hnB
    _ = η := add_halves η

theorem uniform_prob_zero_of_norm_le {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {A : ℕ → Θ → Ω → E} {B : ℕ → Θ → Ω → ℝ}
    (hle : ∀ n θ ω, ‖A n θ ω‖ ≤ B n θ ω)
    (hB : UniformlyConvergesInProb P B (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P A (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hB ⊢
  intro θ_seq ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hB θ_seq ε hε)
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact (hω.trans (hle n (θ_seq n) ω)).trans (le_abs_self _)

theorem finset_sum_mul_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i) ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)) := by
  have hnn : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b)

/-- Operator cross-term bound (`article.tex:3076–3108`): conditional orthogonality and weighted MSPE
convergence imply $\frac{1}{\sqrt{n}} \sum_{i=1}^n \Delta_i \otimes \zeta_i
\overset{P}{\rightrightarrows} 0$ without moment assumptions on $\Delta_i$. -/
theorem ghcm_crossTerm_op_unif_prob_zero {Θ Ω H₁ H₂ : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {mF : ℕ → Θ → MeasurableSpace Ω} (hmF : ∀ n θ, mF n θ ≤ m₀)
    {Δ : (n : ℕ) → Θ → Fin n → Ω → H₁}
    {ζ : (n : ℕ) → Θ → Fin n → Ω → H₂}
    {w : (n : ℕ) → Θ → Fin n → Ω → ℝ}
    (hΔ_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (Δ n θ i))
    (hζ_meas : ∀ n θ i, StronglyMeasurable[m₀] (ζ n θ i))
    (hζ_lp2 : ∀ n θ i, MemLp (ζ n θ i) 2 (P θ))
    (hw_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (w n θ i))
    (hcond_orth : ∀ n θ (i j : Fin n), i ≠ j →
      (P θ)[fun ω ↦ ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ | mF n θ] =ᵐ[P θ] 0)
    (hcond_var : ∀ n θ (i : Fin n),
      (P θ)[fun ω ↦ ‖ζ n θ i ω‖ ^ 2 | mF n θ] =ᵐ[P θ] w n θ i)
    (hw_err : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω)
      (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δ n θ i ω) (ζ n θ i ω))
      (fun _ _ ↦ 0) := by
  have hw_nn : ∀ n θ (i : Fin n), ∀ᵐ ω ∂P θ, 0 ≤ w n θ i ω := fun n θ i ↦ by
    have h1 : (0 : Ω → ℝ) ≤ᵐ[P θ] (P θ)[fun ω ↦ ‖ζ n θ i ω‖ ^ 2 | mF n θ] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [h1, hcond_var n θ i] with ω hω1 hω2
    exact hω1.trans_eq hω2
  rw [prop8_uniform_conv_prob_seq_iff] at hw_err ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := (η / 3) * ε ^ 2
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (Metric.tendsto_nhds.1 (hw_err θ_seq δ hδ)) (η / 3) (by positivity)] with n hn1 hn_err
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let θ := θ_seq n
  let μ := P θ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_err ⊢
  let Mtilde : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω
  let G_set : Set Ω := {ω | ‖Mtilde ω - 0‖ < δ}
  have hMtilde_mF : StronglyMeasurable[mF n θ] Mtilde := by
    have h1 : Mtilde = (fun _ ↦ (n : ℝ)⁻¹) *
        ∑ i : Fin n, ((fun ω ↦ ‖Δ n θ i ω‖) ^ 2 * w n θ i) := by
      ext ω; simp [Mtilde, Finset.sum_apply]
    rw [h1]
    refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_)
    exact ((hΔ_meas n θ i).norm.pow 2).mul (hw_meas n θ i)
  have hG_mF : MeasurableSet[mF n θ] G_set := by
    let : MeasurableSpace Ω := mF n θ
    exact measurableSet_lt ((hMtilde_mF.sub stronglyMeasurable_const).norm.measurable)
      measurable_const
  have hG_m0 : MeasurableSet[m₀] G_set := hmF n θ _ hG_mF
  let b_rv : Ω → HSOp H₁ H₂ :=
    fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δ n θ i ω) (ζ n θ i ω)
  have hnorm_sq_eq : ∀ (u : Fin n → Ω → H₁) (ω : Ω),
      ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (u i ω) (ζ n θ i ω)‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪u i ω, u j ω⟫_ℝ * ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ :=
    fun u ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hn_pos)),
        mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, lemma9_hilbert_sum_norm_sq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact inner_hsOuter _ _ _ _
  have hnorm_sq_meas : ∀ (u : Fin n → Ω → H₁), (∀ i, StronglyMeasurable[m₀] (u i)) →
      Measurable[m₀] (fun ω ↦
        ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (u i ω) (ζ n θ i ω)‖ ^ 2) :=
    fun u hu ↦ by
      simp_rw [hnorm_sq_eq u]
      refine (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_).const_mul _
      exact (((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable
        ((hu i).prodMk (hu j))).measurable).mul
        (((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable
          ((hζ_meas n θ i).prodMk (hζ_meas n θ j))).measurable)
  let Δ_M : ℕ → Fin n → Ω → H₁ := fun M i ω ↦
    if ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ) then Δ n θ i ω else 0
  have hΔM_mF : ∀ M i, StronglyMeasurable[mF n θ] (Δ_M M i) := fun M i ↦ by
    have hset : MeasurableSet[mF n θ] {ω | ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ)} := by
      let : MeasurableSpace Ω := mF n θ
      exact hG_mF.inter (measurableSet_le (hΔ_meas n θ i).norm.measurable measurable_const)
    have heq : Δ_M M i = {ω | ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ)}.indicator (Δ n θ i) := by
      ext ω; by_cases h : ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ) <;> simp [Δ_M, h]
    rw [heq]; exact (hΔ_meas n θ i).indicator hset
  have hΔM_bd : ∀ M i ω, ‖Δ_M M i ω‖ ≤ (M : ℝ) := fun M i ω ↦ by
    dsimp only [Δ_M]; split_ifs with h
    · exact h.2
    · simp
  let f_M : ℕ → Ω → ℝ≥0∞ := fun M ω ↦
    ENNReal.ofReal (‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δ_M M i ω) (ζ n θ i ω)‖ ^ 2)
  let f_inf : Ω → ℝ≥0∞ := G_set.indicator (fun ω ↦ ENNReal.ofReal (‖b_rv ω‖ ^ 2))
  have hfM_meas : ∀ M, Measurable (f_M M) := fun M ↦
    (hnorm_sq_meas (Δ_M M) (fun i ↦ (hΔM_mF M i).mono (hmF n θ))).ennreal_ofReal
  have hfinf_meas : Measurable f_inf :=
    (hnorm_sq_meas (Δ n θ) (fun i ↦ (hΔ_meas n θ i).mono (hmF n θ))).ennreal_ofReal.indicator
      hG_m0
  have hfM_int_le : ∀ M : ℕ, ∫⁻ ω, f_M M ω ∂μ ≤ ENNReal.ofReal δ := fun M ↦ by
    have hij_int : ∀ i j : Fin n, Integrable
        (fun ω ↦ ⟪Δ_M M i ω, Δ_M M j ω⟫_ℝ * ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ) μ := fun i j ↦ by
      have hζ_ij : Integrable (fun ω ↦ ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ) μ := by
        have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hζ_lp2 n θ i).aestronglyMeasurable.prodMk (hζ_lp2 n θ j).aestronglyMeasurable)
        exact ((hζ_lp2 n θ i).norm.integrable_mul (hζ_lp2 n θ j).norm).mono' hasm
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hΔ_ij_asm : AEStronglyMeasurable (fun ω ↦ ⟪Δ_M M i ω, Δ_M M j ω⟫_ℝ) μ :=
        ((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable
          (((hΔM_mF M i).mono (hmF n θ)).prodMk
            ((hΔM_mF M j).mono (hmF n θ)))).aestronglyMeasurable
      refine (hζ_ij.norm.const_mul ((M : ℝ) * (M : ℝ))).mono'
        (hΔ_ij_asm.mul hζ_ij.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul ?_ le_rfl (abs_nonneg _) (by positivity)
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hΔM_bd M i ω) (hΔM_bd M j ω) (norm_nonneg _) (by positivity))
    have hSM_sq_int : Integrable (fun ω ↦
        ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δ_M M i ω) (ζ n θ i ω)‖ ^ 2) μ := by
      simp_rw [hnorm_sq_eq (Δ_M M)]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hij_int i j).const_mul _
    dsimp only [f_M]
    rw [← ofReal_integral_eq_lintegral_ofReal hSM_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hnorm_sq_eq (Δ_M M)]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ (fun j _ ↦ hij_int i j))]
    have hrow : ∀ i : Fin n,
        (∫ ω, ∑ j : Fin n, ⟪Δ_M M i ω, Δ_M M j ω⟫_ℝ * ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ ∂μ) =
          ∫ ω, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω ∂μ := fun i ↦ by
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hij_int i j),
        Finset.sum_eq_single i]
      · have hζ2_int : Integrable (fun ω ↦ ‖ζ n θ i ω‖ ^ 2) μ :=
          (hζ_lp2 n θ i).integrable_norm_pow (by norm_num)
        have hΔ2_mF : StronglyMeasurable[mF n θ] (fun ω ↦ ‖Δ_M M i ω‖ ^ 2) :=
          (hΔM_mF M i).norm.pow 2
        have hprod_int : Integrable (fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2) μ := by
          simpa only [real_inner_self_eq_norm_sq] using hij_int i i
        have hpulled := condExp_mul_of_stronglyMeasurable_left (μ := μ) hΔ2_mF hprod_int hζ2_int
        have htower := (integral_condExp (μ := μ) (hmF n θ)
          (f := fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2)).symm
        have hself : (fun ω ↦ ⟪Δ_M M i ω, Δ_M M i ω⟫_ℝ * ⟪ζ n θ i ω, ζ n θ i ω⟫_ℝ) =
            fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2 := by
          ext ω; simp
        rw [hself, htower]
        refine integral_congr_ae ?_
        filter_upwards [hpulled, hcond_var n θ i] with ω h1 h2
        dsimp only [Pi.mul_apply, Pi.pow_apply] at h1
        exact h1.trans (by rw [h2])
      · intro j _ hji
        have hζ_ij : Integrable (fun ω ↦ ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ) μ := by
          have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
            ((hζ_lp2 n θ i).aestronglyMeasurable.prodMk (hζ_lp2 n θ j).aestronglyMeasurable)
          exact ((hζ_lp2 n θ i).norm.integrable_mul (hζ_lp2 n θ j).norm).mono' hasm
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        have hΔ_ij_mF : StronglyMeasurable[mF n θ] (fun ω ↦ ⟪Δ_M M i ω, Δ_M M j ω⟫_ℝ) :=
          (continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable
            ((hΔM_mF M i).prodMk (hΔM_mF M j))
        have hpulled := condExp_mul_of_stronglyMeasurable_left (μ := μ) hΔ_ij_mF
          (hij_int i j) hζ_ij
        rw [← integral_condExp (hmF n θ)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpulled, hcond_orth n θ i j (Ne.symm hji)] with ω h1 h2
        dsimp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
        exact h1.trans (by rw [h2, mul_zero])
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    simp_rw [hrow]
    have hw_i_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) μ := fun i ↦ by
      have hw_int : Integrable (w n θ i) μ :=
        (integrable_condExp (μ := μ) (m := mF n θ)
          (f := fun ω ↦ ‖ζ n θ i ω‖ ^ 2)).congr (hcond_var n θ i)
      have hasm := (((hΔM_mF M i).mono (hmF n θ)).norm.pow 2).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable
      refine (hw_int.norm.const_mul ((M : ℝ) ^ 2)).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hΔM_bd M i ω) 2) (abs_nonneg _)
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hw_i_int i), ← integral_const_mul]
    have hae_le : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) ≤ᵐ[μ]
        fun _ ↦ δ := by
      filter_upwards [ae_all_iff.2 (fun i ↦ hw_nn n θ i)] with ω hω
      by_cases hG : ω ∈ G_set
      · have hle_sum : (∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) ≤
            ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (by dsimp only [Δ_M]; split_ifs <;> [exact le_rfl; simp]) (hω i)
        have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω ≤ Mtilde ω :=
          mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.2 hn_pos.le)
        have hG' : |Mtilde ω| < δ := by simpa [G_set, sub_zero, Real.norm_eq_abs] using hG
        linarith [(le_abs_self (Mtilde ω)).trans_lt hG']
      · have h0 : ∀ i : Fin n, Δ_M M i ω = 0 := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_right (fun h ↦ hG h.1)
        simp [h0, hδ.le]
    exact (integral_mono_ae
      ((integrable_finsetSum Finset.univ (fun i _ ↦ hw_i_int i)).const_mul _)
      (integrable_const δ) hae_le).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hliminf_pt : ∀ ω, Filter.liminf (fun M ↦ f_M M ω) atTop = f_inf ω := fun ω ↦ by
    let M₀ : ℕ := ∑ i : Fin n, (Nat.ceil ‖Δ n θ i ω‖ + 1)
    have hev : (fun M ↦ f_M M ω) =ᶠ[atTop] fun _ ↦ f_inf ω := by
      filter_upwards [eventually_ge_atTop M₀] with M hM
      by_cases hG : ω ∈ G_set
      · have hall_le : ∀ i : Fin n, ‖Δ n θ i ω‖ ≤ (M : ℝ) := fun i ↦ by
          have hi : Nat.ceil ‖Δ n θ i ω‖ + 1 ≤ M₀ :=
            Finset.single_le_sum (f := fun j : Fin n ↦ Nat.ceil ‖Δ n θ j ω‖ + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
        have hΔ_eq : ∀ i : Fin n, Δ_M M i ω = Δ n θ i ω := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_left ⟨hG, hall_le i⟩
        dsimp only [f_M, f_inf, b_rv]
        simp_rw [hΔ_eq, indicator_of_mem hG]
      · have hΔ_zero : ∀ i : Fin n, Δ_M M i ω = 0 := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_right (fun h ↦ hG h.1)
        dsimp only [f_M, f_inf]; simp [hΔ_zero, indicator_of_notMem hG]
    exact (tendsto_const_nhds.congr' hev.symm).liminf_eq
  have hfatou : ∫⁻ ω, f_inf ω ∂μ ≤ ENNReal.ofReal δ := by
    calc ∫⁻ ω, f_inf ω ∂μ
        = ∫⁻ ω, Filter.liminf (fun M ↦ f_M M ω) atTop ∂μ := by simp_rw [hliminf_pt]
      _ ≤ Filter.liminf (fun M ↦ ∫⁻ ω, f_M M ω ∂μ) atTop := lintegral_liminf_le hfM_meas
      _ ≤ ENNReal.ofReal δ :=
          liminf_le_of_le ⟨(0 : ℝ≥0∞), Eventually.of_forall fun _ ↦ zero_le⟩
            fun b hb ↦ by obtain ⟨M, hM⟩ := hb.exists; exact hM.trans (hfM_int_le M)
  have hG_tail : μ.real (G_set ∩ {ω | ε ≤ ‖b_rv ω - 0‖}) ≤ η / 3 := by
    have hsub : G_set ∩ {ω | ε ≤ ‖b_rv ω - 0‖} ⊆
        {ω | ENNReal.ofReal (ε ^ 2) ≤ f_inf ω} := fun ω ⟨hG, hω⟩ ↦ by
      simp only [mem_ofPred_eq, sub_zero] at hω ⊢
      dsimp only [f_inf]
      rw [indicator_of_mem hG]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hmarkov := (mul_meas_ge_le_lintegral₀ hfinf_meas.aemeasurable
      (ENNReal.ofReal (ε ^ 2))).trans hfatou
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ε),
      ENNReal.toReal_ofReal hδ.le] at hreal
    have hpos_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1 : μ.real {ω | ENNReal.ofReal (ε ^ 2) ≤ f_inf ω} ≤ δ / ε ^ 2 := by
      rw [Measure.real_def, le_div_iff₀' hpos_sq]; exact hreal
    have h2 : δ / ε ^ 2 = η / 3 := by dsimp only [δ]; field_simp [hpos_sq.ne']
    exact (measureReal_mono hsub).trans (h1.trans_eq h2)
  have hcov : {ω | ε ≤ ‖b_rv ω - 0‖} ⊆ G_setᶜ ∪ (G_set ∩ {ω | ε ≤ ‖b_rv ω - 0‖}) :=
    fun ω hω ↦ by by_cases hG : ω ∈ G_set <;> [exact Or.inr ⟨hG, hω⟩; exact Or.inl hG]
  have hGc_eq : G_setᶜ = {ω | δ ≤ ‖Mtilde ω - 0‖} := by ext ω; simp [G_set]
  calc μ.real {ω | ε ≤ ‖b_rv ω - 0‖}
      ≤ μ.real (G_setᶜ ∪ (G_set ∩ {ω | ε ≤ ‖b_rv ω - 0‖})) := measureReal_mono hcov
    _ ≤ μ.real G_setᶜ + μ.real (G_set ∩ {ω | ε ≤ ‖b_rv ω - 0‖}) := measureReal_union_le _ _
    _ < η / 3 + η / 3 + η / 3 := by rw [hGc_eq]; linarith [hn_err, hG_tail]
    _ = η := by ring

/-- Squared cross-term bound (`article.tex:3146–3153`): conditional variance identity and weighted
MSPE convergence imply $\frac{1}{n} \sum_{i=1}^n \lVert \Delta_i \rVert^2 \lVert \zeta_i \rVert^2
\overset{P}{\rightrightarrows} 0$ without moment assumptions on $\Delta_i$. -/
theorem ghcm_crossTerm_sq_unif_prob_zero {Θ Ω H₁ H₂ : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {mF : ℕ → Θ → MeasurableSpace Ω} (hmF : ∀ n θ, mF n θ ≤ m₀)
    {Δ : (n : ℕ) → Θ → Fin n → Ω → H₁}
    {ζ : (n : ℕ) → Θ → Fin n → Ω → H₂}
    {w : (n : ℕ) → Θ → Fin n → Ω → ℝ}
    (hΔ_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (Δ n θ i))
    (hζ_meas : ∀ n θ i, StronglyMeasurable[m₀] (ζ n θ i))
    (hζ_lp2 : ∀ n θ i, MemLp (ζ n θ i) 2 (P θ))
    (hw_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (w n θ i))
    (hcond_var : ∀ n θ (i : Fin n),
      (P θ)[fun ω ↦ ‖ζ n θ i ω‖ ^ 2 | mF n θ] =ᵐ[P θ] w n θ i)
    (hw_err : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω)
      (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2)
      (fun _ _ ↦ 0) := by
  have hw_nn : ∀ n θ (i : Fin n), ∀ᵐ ω ∂P θ, 0 ≤ w n θ i ω := fun n θ i ↦ by
    have h1 : (0 : Ω → ℝ) ≤ᵐ[P θ] (P θ)[fun ω ↦ ‖ζ n θ i ω‖ ^ 2 | mF n θ] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [h1, hcond_var n θ i] with ω hω1 hω2
    exact hω1.trans_eq hω2
  rw [prop8_uniform_conv_prob_seq_iff] at hw_err ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := (η / 3) * ε
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (Metric.tendsto_nhds.1 (hw_err θ_seq δ hδ)) (η / 3) (by positivity)] with n hn1 hn_err
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let θ := θ_seq n
  let μ := P θ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_err ⊢
  let Mtilde : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω
  let G_set : Set Ω := {ω | ‖Mtilde ω - 0‖ < δ}
  have hMtilde_mF : StronglyMeasurable[mF n θ] Mtilde := by
    have h1 : Mtilde = (fun _ ↦ (n : ℝ)⁻¹) *
        ∑ i : Fin n, ((fun ω ↦ ‖Δ n θ i ω‖) ^ 2 * w n θ i) := by
      ext ω; simp [Mtilde, Finset.sum_apply]
    rw [h1]
    refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_)
    exact ((hΔ_meas n θ i).norm.pow 2).mul (hw_meas n θ i)
  have hG_mF : MeasurableSet[mF n θ] G_set := by
    let : MeasurableSpace Ω := mF n θ
    exact measurableSet_lt ((hMtilde_mF.sub stronglyMeasurable_const).norm.measurable)
      measurable_const
  have hG_m0 : MeasurableSet[m₀] G_set := hmF n θ _ hG_mF
  let btilde : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2
  have hbt_meas : StronglyMeasurable[m₀] btilde := by
    have h1 : btilde = (fun _ ↦ (n : ℝ)⁻¹) *
        ∑ i : Fin n, ((fun ω ↦ ‖Δ n θ i ω‖) ^ 2 * (fun ω ↦ ‖ζ n θ i ω‖) ^ 2) := by
      ext ω; simp [btilde, Finset.sum_apply]
    rw [h1]
    refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_)
    exact (((hΔ_meas n θ i).mono (hmF n θ)).norm.pow 2).mul ((hζ_meas n θ i).norm.pow 2)
  let Δ_M : ℕ → Fin n → Ω → H₁ := fun M i ω ↦
    if ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ) then Δ n θ i ω else 0
  have hΔM_mF : ∀ M i, StronglyMeasurable[mF n θ] (Δ_M M i) := fun M i ↦ by
    have hset : MeasurableSet[mF n θ] {ω | ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ)} := by
      let : MeasurableSpace Ω := mF n θ
      exact hG_mF.inter (measurableSet_le (hΔ_meas n θ i).norm.measurable measurable_const)
    have heq : Δ_M M i = {ω | ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ)}.indicator (Δ n θ i) := by
      ext ω; by_cases h : ω ∈ G_set ∧ ‖Δ n θ i ω‖ ≤ (M : ℝ) <;> simp [Δ_M, h]
    rw [heq]; exact (hΔ_meas n θ i).indicator hset
  have hΔM_bd : ∀ M i ω, ‖Δ_M M i ω‖ ≤ (M : ℝ) := fun M i ω ↦ by
    dsimp only [Δ_M]; split_ifs with h
    · exact h.2
    · simp
  let f_M : ℕ → Ω → ℝ≥0∞ := fun M ω ↦
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2)
  let f_inf : Ω → ℝ≥0∞ := G_set.indicator (fun ω ↦ ENNReal.ofReal (btilde ω))
  have hfM_meas : ∀ M, Measurable (f_M M) := fun M ↦ by
    have hs : StronglyMeasurable[m₀]
        (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2) := by
      have h1 : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2) =
          (fun _ ↦ (n : ℝ)⁻¹) *
            ∑ i : Fin n, ((fun ω ↦ ‖Δ_M M i ω‖) ^ 2 * (fun ω ↦ ‖ζ n θ i ω‖) ^ 2) := by
        ext ω; simp [Finset.sum_apply]
      rw [h1]
      exact stronglyMeasurable_const.mul (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (((hΔM_mF M i).mono (hmF n θ)).norm.pow 2).mul ((hζ_meas n θ i).norm.pow 2))
    exact hs.measurable.ennreal_ofReal
  have hfinf_meas : Measurable f_inf := hbt_meas.measurable.ennreal_ofReal.indicator hG_m0
  have hfM_int_le : ∀ M : ℕ, ∫⁻ ω, f_M M ω ∂μ ≤ ENNReal.ofReal δ := fun M ↦ by
    have hi_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2) μ :=
      fun i ↦ by
        have hζ2 := (hζ_lp2 n θ i).integrable_norm_pow (by norm_num)
        have hasm := (((hΔM_mF M i).mono (hmF n θ)).norm.pow 2).aestronglyMeasurable.mul
          hζ2.aestronglyMeasurable
        refine (hζ2.const_mul ((M : ℝ) ^ 2)).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hΔM_bd M i ω) 2) (sq_nonneg _)
    have htot_int : Integrable
        (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hi_int i).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal htot_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.2 hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hi_int i)]
    have hrow : ∀ i : Fin n,
        (∫ ω, ‖Δ_M M i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2 ∂μ) =
          ∫ ω, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω ∂μ := fun i ↦ by
      have hζ2 := (hζ_lp2 n θ i).integrable_norm_pow (by norm_num)
      have hpulled := condExp_mul_of_stronglyMeasurable_left (μ := μ)
        ((hΔM_mF M i).norm.pow 2) (hi_int i) hζ2
      rw [← integral_condExp (hmF n θ)]
      refine integral_congr_ae ?_
      filter_upwards [hpulled, hcond_var n θ i] with ω h1 h2
      dsimp only [Pi.mul_apply, Pi.pow_apply] at h1
      exact h1.trans (by rw [h2])
    simp_rw [hrow]
    have hw_i_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) μ := fun i ↦ by
      have hw_int : Integrable (w n θ i) μ :=
        (integrable_condExp (μ := μ) (m := mF n θ)
          (f := fun ω ↦ ‖ζ n θ i ω‖ ^ 2)).congr (hcond_var n θ i)
      have hasm := (((hΔM_mF M i).mono (hmF n θ)).norm.pow 2).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable
      refine (hw_int.norm.const_mul ((M : ℝ) ^ 2)).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hΔM_bd M i ω) 2) (abs_nonneg _)
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hw_i_int i), ← integral_const_mul]
    have hae_le : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) ≤ᵐ[μ]
        fun _ ↦ δ := by
      filter_upwards [ae_all_iff.2 (fun i ↦ hw_nn n θ i)] with ω hω
      by_cases hG : ω ∈ G_set
      · have hle_sum : (∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω) ≤
            ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (by dsimp only [Δ_M]; split_ifs <;> [exact le_rfl; simp]) (hω i)
        have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ_M M i ω‖ ^ 2 * w n θ i ω ≤ Mtilde ω :=
          mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.2 hn_pos.le)
        have hG' : |Mtilde ω| < δ := by simpa [G_set, sub_zero, Real.norm_eq_abs] using hG
        linarith [(le_abs_self (Mtilde ω)).trans_lt hG']
      · have h0 : ∀ i : Fin n, Δ_M M i ω = 0 := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_right (fun h ↦ hG h.1)
        simp [h0, hδ.le]
    exact (integral_mono_ae
      ((integrable_finsetSum Finset.univ (fun i _ ↦ hw_i_int i)).const_mul _)
      (integrable_const δ) hae_le).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hliminf_pt : ∀ ω, Filter.liminf (fun M ↦ f_M M ω) atTop = f_inf ω := fun ω ↦ by
    let M₀ : ℕ := ∑ i : Fin n, (Nat.ceil ‖Δ n θ i ω‖ + 1)
    have hev : (fun M ↦ f_M M ω) =ᶠ[atTop] fun _ ↦ f_inf ω := by
      filter_upwards [eventually_ge_atTop M₀] with M hM
      by_cases hG : ω ∈ G_set
      · have hall_le : ∀ i : Fin n, ‖Δ n θ i ω‖ ≤ (M : ℝ) := fun i ↦ by
          have hi : Nat.ceil ‖Δ n θ i ω‖ + 1 ≤ M₀ :=
            Finset.single_le_sum (f := fun j : Fin n ↦ Nat.ceil ‖Δ n θ j ω‖ + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
        have hΔ_eq : ∀ i : Fin n, Δ_M M i ω = Δ n θ i ω := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_left ⟨hG, hall_le i⟩
        dsimp only [f_M, f_inf, btilde]
        simp_rw [hΔ_eq, indicator_of_mem hG]
      · have hΔ_zero : ∀ i : Fin n, Δ_M M i ω = 0 := fun i ↦ by
          dsimp only [Δ_M]; exact ite_eq_right (fun h ↦ hG h.1)
        dsimp only [f_M, f_inf]; simp [hΔ_zero, indicator_of_notMem hG]
    exact (tendsto_const_nhds.congr' hev.symm).liminf_eq
  have hfatou : ∫⁻ ω, f_inf ω ∂μ ≤ ENNReal.ofReal δ := by
    calc ∫⁻ ω, f_inf ω ∂μ
        = ∫⁻ ω, Filter.liminf (fun M ↦ f_M M ω) atTop ∂μ := by simp_rw [hliminf_pt]
      _ ≤ Filter.liminf (fun M ↦ ∫⁻ ω, f_M M ω ∂μ) atTop := lintegral_liminf_le hfM_meas
      _ ≤ ENNReal.ofReal δ :=
          liminf_le_of_le ⟨(0 : ℝ≥0∞), Eventually.of_forall fun _ ↦ zero_le⟩
            fun b hb ↦ by obtain ⟨M, hM⟩ := hb.exists; exact hM.trans (hfM_int_le M)
  have hbt_nn : ∀ ω, 0 ≤ btilde ω := fun ω ↦
    mul_nonneg (inv_nonneg.2 hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hG_tail : μ.real (G_set ∩ {ω | ε ≤ ‖btilde ω - 0‖}) ≤ η / 3 := by
    have hsub : G_set ∩ {ω | ε ≤ ‖btilde ω - 0‖} ⊆
        {ω | ENNReal.ofReal ε ≤ f_inf ω} := fun ω ⟨hG, hω⟩ ↦ by
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hbt_nn ω)] at hω ⊢
      dsimp only [f_inf]
      rw [indicator_of_mem hG]
      exact ENNReal.ofReal_le_ofReal hω
    have hmarkov := (mul_meas_ge_le_lintegral₀ hfinf_meas.aemeasurable
      (ENNReal.ofReal ε)).trans hfatou
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal hδ.le] at hreal
    have h1 : μ.real {ω | ENNReal.ofReal ε ≤ f_inf ω} ≤ δ / ε := by
      rw [Measure.real_def, le_div_iff₀' hε]; exact hreal
    have h2 : δ / ε = η / 3 := by dsimp only [δ]; field_simp [hε.ne']
    exact (measureReal_mono hsub).trans (h1.trans_eq h2)
  have hcov : {ω | ε ≤ ‖btilde ω - 0‖} ⊆ G_setᶜ ∪ (G_set ∩ {ω | ε ≤ ‖btilde ω - 0‖}) :=
    fun ω hω ↦ by by_cases hG : ω ∈ G_set <;> [exact Or.inr ⟨hG, hω⟩; exact Or.inl hG]
  have hGc_eq : G_setᶜ = {ω | δ ≤ ‖Mtilde ω - 0‖} := by ext ω; simp [G_set]
  calc μ.real {ω | ε ≤ ‖btilde ω - 0‖}
      ≤ μ.real (G_setᶜ ∪ (G_set ∩ {ω | ε ≤ ‖btilde ω - 0‖})) := measureReal_mono hcov
    _ ≤ μ.real G_setᶜ + μ.real (G_set ∩ {ω | ε ≤ ‖btilde ω - 0‖}) := measureReal_union_le _ _
    _ < η / 3 + η / 3 + η / 3 := by rw [hGc_eq]; linarith [hn_err, hG_tail]
    _ = η := by ring

theorem ghcm_crossTerm_unif_prob_zero {Θ Ω H₁ H₂ : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {mF : ℕ → Θ → MeasurableSpace Ω} (hmF : ∀ n θ, mF n θ ≤ m₀)
    {Δ : (n : ℕ) → Θ → Fin n → Ω → H₁}
    {ζ : (n : ℕ) → Θ → Fin n → Ω → H₂}
    {w : (n : ℕ) → Θ → Fin n → Ω → ℝ}
    (hΔ_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (Δ n θ i))
    (hζ_meas : ∀ n θ i, StronglyMeasurable[m₀] (ζ n θ i))
    (hζ_lp2 : ∀ n θ i, MemLp (ζ n θ i) 2 (P θ))
    (hw_meas : ∀ n θ i, StronglyMeasurable[mF n θ] (w n θ i))
    (hcond_orth : ∀ n θ (i j : Fin n), i ≠ j →
      (P θ)[fun ω ↦ ⟪ζ n θ i ω, ζ n θ j ω⟫_ℝ | mF n θ] =ᵐ[P θ] 0)
    (hcond_var : ∀ n θ (i : Fin n),
      (P θ)[fun ω ↦ ‖ζ n θ i ω‖ ^ 2 | mF n θ] =ᵐ[P θ] w n θ i)
    (hw_err : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * w n θ i ω)
      (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δ n θ i ω) (ζ n θ i ω))
      (fun _ _ ↦ 0) ∧
    UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ n θ i ω‖ ^ 2 * ‖ζ n θ i ω‖ ^ 2)
      (fun _ _ ↦ 0) :=
  ⟨ghcm_crossTerm_op_unif_prob_zero P hmF hΔ_meas hζ_meas hζ_lp2 hw_meas hcond_orth hcond_var
      hw_err,
    ghcm_crossTerm_sq_unif_prob_zero P hmF hΔ_meas hζ_meas hζ_lp2 hw_meas hcond_var hw_err⟩

/-! ## 2. Banach Centering Tightness and Master Conditioning Theorem -/

/-- On a Banach space admitting a `SchauderBasis`, subtracting Bochner expectations preserves
`IsUniformlyTight` under a uniform $(1 + \eta)$th moment bound. -/
theorem isUniformlyTight_sub_expectation_of_schauder {Θ Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (sb : SchauderBasis B)
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Y : Θ → Ω → B} (hY_aem : ∀ θ, AEMeasurable (Y θ) (P θ))
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖Y θ ω‖ ^ (1 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖Y θ ω‖ ^ (1 + η) ∂P θ ≤ C)
    (htight : IsUniformlyTight P Y) :
    IsUniformlyTight P (fun θ ω ↦ Y θ ω - ∫ ω', Y θ ω' ∂P θ) := by
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    let c : Θ → B := fun θ ↦ ∫ ω, Y θ ω ∂P θ
    have hY_int : ∀ θ, Integrable (Y θ) (P θ) := fun θ ↦
      ((integrable_const (1 : ℝ)).fun_add (h_int θ)).mono' (hY_aem θ).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ norm_le_one_add_rpow (Y θ ω) (by linarith))
    have hc_bd : ∀ θ, ‖c θ‖ ≤ 1 + C := fun θ ↦ by
      calc ‖c θ‖ ≤ ∫ ω, ‖Y θ ω‖ ∂P θ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (1 + ‖Y θ ω‖ ^ (1 + η)) ∂P θ :=
            integral_mono (hY_int θ).norm ((integrable_const 1).fun_add (h_int θ))
              (fun ω ↦ norm_le_one_add_rpow (Y θ ω) (by linarith))
        _ = 1 + ∫ ω, ‖Y θ ω‖ ^ (1 + η) ∂P θ := by
            rw [integral_add (integrable_const 1) (h_int θ), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ ≤ 1 + C := by linarith [h_mom θ]
    have htot_c : TotallyBounded (Set.range c) := by
      rw [Metric.totallyBounded_iff]
      intro δ hδ
      obtain ⟨M_op, hM_nn, hM_op⟩ := sb.exists_opNorm_bound
      let L : ℝ := 1 + M_op
      have hL_pos : 0 < L := by linarith
      have hM_lim : Tendsto (fun M_cut : ℝ ↦ L * C * M_cut ^ (-η)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hη)
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
        (hM_lim.eventually (gt_mem_nhds (show 0 < δ / 6 by positivity)))
      let M_cut : ℝ := max 1 M₀
      have hM_ge1 : 1 ≤ M_cut := le_max_left 1 M₀
      have hM_pos : 0 < M_cut := zero_lt_one.trans_le hM_ge1
      have hLCM : L * C * M_cut ^ (-η) < δ / 6 := hM₀ M_cut (le_max_right 1 M₀)
      let τ_t : ℝ := δ / (6 * (L * M_cut))
      obtain ⟨K_set, hK_set, hK_tight⟩ := htight τ_t (by positivity)
      let r_cov : ℝ := δ / (12 * L)
      obtain ⟨F_cov, hF_cov⟩ := hK_set.elim_finite_subcover
        (fun x : B ↦ Metric.ball x r_cov) (fun _ ↦ Metric.isOpen_ball)
        (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (by positivity)⟩)
      have hev_F : ∀ᶠ K : ℕ in atTop, ∀ z ∈ F_cov, ‖z - sb.partialProj K z‖ < δ / 12 :=
        eventually_all_finset F_cov |>.2 fun z _ ↦ by
          have hz : Tendsto (fun K : ℕ ↦ ‖z - sb.partialProj K z‖) atTop (𝓝 0) := by
            have h1 : Tendsto (fun K : ℕ ↦ sb.partialProj K z) atTop (𝓝 z) := by
              simpa only [SchauderBasis.partialProj_apply] using sb.tendsto_partialSum z
            simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := z)).sub h1).norm
          filter_upwards [(Metric.tendsto_nhds.1 hz) (δ / 12) (by positivity)] with K hK
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hK
      obtain ⟨K, hK_F⟩ := hev_F.exists
      have hK_unif : ∀ x ∈ K_set, ‖x - sb.partialProj K x‖ < δ / 6 := fun x hx ↦ by
        have hx_m := hF_cov hx
        simp only [Set.mem_iUnion, exists_prop] at hx_m
        obtain ⟨z, hzF, hxz⟩ := hx_m
        rw [Metric.mem_ball, dist_eq_norm] at hxz
        have hdiff : x - sb.partialProj K x =
            (x - z) - sb.partialProj K (x - z) + (z - sb.partialProj K z) := by
          rw [map_sub]; abel
        have hRK_xz : ‖(x - z) - sb.partialProj K (x - z)‖ ≤ L * ‖x - z‖ := by
          calc ‖(x - z) - sb.partialProj K (x - z)‖
              ≤ ‖x - z‖ + ‖sb.partialProj K (x - z)‖ := norm_sub_le _ _
            _ ≤ 1 * ‖x - z‖ + M_op * ‖x - z‖ := by
                rw [one_mul]
                exact add_le_add le_rfl (((sb.partialProj K).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hM_op K) (norm_nonneg _)))
            _ = L * ‖x - z‖ := by ring
        calc ‖x - sb.partialProj K x‖
            ≤ L * ‖x - z‖ + ‖z - sb.partialProj K z‖ := by
              rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add hRK_xz le_rfl)
          _ < L * r_cov + δ / 12 := add_lt_add (mul_lt_mul_of_pos_left hxz hL_pos) (hK_F z hzF)
          _ = δ / 6 := by dsimp only [r_cov]; field_simp [hL_pos.ne']; ring
      have hc_proj_lt : ∀ θ : Θ, ‖c θ - sb.partialProj K (c θ)‖ < δ / 2 := fun θ ↦ by
        let R_K : B →L[ℝ] B := ContinuousLinearMap.id ℝ B - sb.partialProj K
        have hRK_norm : ∀ x : B, ‖R_K x‖ ≤ L * ‖x‖ := fun x ↦ by
          calc ‖x - sb.partialProj K x‖
              ≤ ‖x‖ + ‖sb.partialProj K x‖ := norm_sub_le _ _
            _ ≤ 1 * ‖x‖ + M_op * ‖x‖ := by
                rw [one_mul]
                exact add_le_add le_rfl (((sb.partialProj K).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hM_op K) (norm_nonneg _)))
            _ = L * ‖x‖ := by ring
        have hRK_c : c θ - sb.partialProj K (c θ) = ∫ ω, R_K (Y θ ω) ∂P θ := by
          change R_K (∫ ω, Y θ ω ∂P θ) = _; exact (R_K.integral_comp_comm (hY_int θ)).symm
        have hbdd_K : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (Y θ')).real K_setᶜ) :=
          ⟨1, by
            rintro _ ⟨θ', rfl⟩
            have := isProbabilityMeasure_map_any (P θ') (Y θ')
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        have hprob_RK : (P θ).real {ω | δ / 6 < ‖R_K (Y θ ω)‖} ≤ τ_t := by
          have hsub : {ω | δ / 6 < ‖R_K (Y θ ω)‖} ⊆ Y θ ⁻¹' K_setᶜ :=
            fun ω hω hyK ↦ not_lt.2 (hK_unif (Y θ ω) hyK).le hω
          have hmap : ((P θ).map (Y θ)).real K_setᶜ = (P θ).real (Y θ ⁻¹' K_setᶜ) := by
            rw [Measure.real_def, Measure.real_def,
              Measure.map_apply_of_aemeasurable (hY_aem θ) hK_set.isClosed.measurableSet.compl]
          exact (measureReal_mono hsub).trans
            (hmap ▸ ((le_csSup hbdd_K ⟨θ, rfl⟩).trans_lt hK_tight).le)
        have hnm_RK : NullMeasurableSet {ω | δ / 6 < ‖R_K (Y θ ω)‖} (P θ) :=
          nullMeasurableSet_lt aemeasurable_const
            (R_K.continuous.norm.comp_aestronglyMeasurable
              (hY_aem θ).aestronglyMeasurable).aemeasurable
        have hind_i : Integrable
            (fun ω ↦ (L * M_cut) * {ω' | δ / 6 < ‖R_K (Y θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω)
            (P θ) :=
          ((integrable_const (1 : ℝ)).indicator₀ hnm_RK).const_mul (L * M_cut)
        have hdom_i : Integrable
            (fun ω ↦ δ / 6 + L * M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) +
              (L * M_cut) * {ω' | δ / 6 < ‖R_K (Y θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω) (P θ) :=
          ((integrable_const (δ / 6)).fun_add
            ((h_int θ).const_mul (L * M_cut ^ (-η)))).fun_add hind_i
        have hpt_d : ∀ ω, ‖R_K (Y θ ω)‖ ≤ δ / 6 + L * M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) +
            (L * M_cut) * {ω' | δ / 6 < ‖R_K (Y θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω :=
          fun ω ↦ by
            have ht2 : 0 ≤ L * M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) :=
              mul_nonneg (mul_nonneg hL_pos.le (Real.rpow_nonneg hM_pos.le _))
                (Real.rpow_nonneg (norm_nonneg _) _)
            have ht3 : 0 ≤
                (L * M_cut) * {ω' | δ / 6 < ‖R_K (Y θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω :=
              mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            by_cases hyM : M_cut < ‖Y θ ω‖
            · have hrpow : ‖Y θ ω‖ ≤ M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) := by
                have h1 : (1 : ℝ) ≤ (‖Y θ ω‖ / M_cut) ^ η :=
                  Real.one_le_rpow ((one_le_div hM_pos).2 hyM.le) hη.le
                have h2 : ‖Y θ ω‖ ≤ ‖Y θ ω‖ * (‖Y θ ω‖ / M_cut) ^ η :=
                  le_mul_of_one_le_right (norm_nonneg _) h1
                calc ‖Y θ ω‖ ≤ ‖Y θ ω‖ * (‖Y θ ω‖ ^ η / M_cut ^ η) := by
                      rwa [Real.div_rpow (norm_nonneg _) hM_pos.le] at h2
                  _ = M_cut ^ (-η) * (‖Y θ ω‖ ^ (1 : ℝ) * ‖Y θ ω‖ ^ η) := by
                      rw [Real.rpow_neg hM_pos.le, Real.rpow_one, div_eq_mul_inv]; ring
                  _ = M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) := by
                      rw [← Real.rpow_add (hM_pos.trans hyM)]
              have h1 := (hRK_norm (Y θ ω)).trans (mul_le_mul_of_nonneg_left hrpow hL_pos.le)
              linarith
            · push Not at hyM
              by_cases hgt : δ / 6 < ‖R_K (Y θ ω)‖
              · rw [Set.indicator_of_mem hgt, mul_one]
                have h1 := (hRK_norm (Y θ ω)).trans (mul_le_mul_of_nonneg_left hyM hL_pos.le)
                linarith
              · push Not at hgt; linarith
        rw [hRK_c]
        calc ‖∫ ω, R_K (Y θ ω) ∂P θ‖
            ≤ ∫ ω, ‖R_K (Y θ ω)‖ ∂P θ := norm_integral_le_integral_norm _
          _ ≤ ∫ ω, (δ / 6 + L * M_cut ^ (-η) * ‖Y θ ω‖ ^ (1 + η) +
                (L * M_cut) * {ω' | δ / 6 < ‖R_K (Y θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω)
                ∂P θ :=
              integral_mono (R_K.integrable_comp (hY_int θ)).norm hdom_i hpt_d
          _ = δ / 6 + L * M_cut ^ (-η) * (∫ ω, ‖Y θ ω‖ ^ (1 + η) ∂P θ) +
                (L * M_cut) * (P θ).real {ω | δ / 6 < ‖R_K (Y θ ω)‖} := by
              rw [integral_add ((integrable_const (δ / 6)).fun_add
                  ((h_int θ).const_mul (L * M_cut ^ (-η)))) hind_i,
                integral_add (integrable_const (δ / 6)) ((h_int θ).const_mul _),
                integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
                integral_const_mul, integral_indicator₀ hnm_RK, setIntegral_const, smul_eq_mul,
                mul_one]
          _ < δ / 6 + δ / 6 + δ / 6 := by
              have hm1 : L * M_cut ^ (-η) * (∫ ω, ‖Y θ ω‖ ^ (1 + η) ∂P θ) ≤
                  L * C * M_cut ^ (-η) := by
                calc L * M_cut ^ (-η) * (∫ ω, ‖Y θ ω‖ ^ (1 + η) ∂P θ)
                    ≤ L * M_cut ^ (-η) * C :=
                      mul_le_mul_of_nonneg_left (h_mom θ) (by positivity)
                  _ = L * C * M_cut ^ (-η) := by ring
              have hm2 : (L * M_cut) * (P θ).real {ω | δ / 6 < ‖R_K (Y θ ω)‖} ≤ δ / 6 := by
                calc (L * M_cut) * (P θ).real {ω | δ / 6 < ‖R_K (Y θ ω)‖}
                    ≤ (L * M_cut) * τ_t := mul_le_mul_of_nonneg_left hprob_RK (by positivity)
                  _ = δ / 6 := by dsimp only [τ_t]; field_simp [hL_pos.ne', hM_pos.ne']
              linarith
          _ = δ / 2 := by ring
      let S_sup : ℝ≥0 := Finset.sup (Finset.range K) fun k ↦ ‖sb.coord k‖₊
      let R_box : ℝ := (S_sup : ℝ) * (1 + C)
      let Ψ_fin : (Fin K → ℝ) →L[ℝ] B :=
        ∑ k : Fin K, (ContinuousLinearMap.proj k).smulRight (sb.vec k.1)
      have hB_tot : TotallyBounded (Ψ_fin '' Metric.closedBall 0 R_box) :=
        (isCompact_closedBall (0 : Fin K → ℝ) R_box).totallyBounded.image Ψ_fin.uniformContinuous
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hB_tot (δ / 2) (half_pos hδ)
      refine ⟨t, ht_fin, ?_⟩
      rintro _ ⟨θ, rfl⟩
      let a : Fin K → ℝ := fun k ↦ sb.coord k.1 (c θ)
      have ha_mem : a ∈ Metric.closedBall (0 : Fin K → ℝ) R_box := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun k ↦ ?_
        rw [Real.norm_eq_abs]
        have hk_le : ‖sb.coord k.1‖ ≤ (S_sup : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun j ↦ ‖sb.coord j‖₊) (Finset.mem_range.2 k.2)
        exact ((sb.coord k.1).le_opNorm (c θ)).trans
          (mul_le_mul hk_le (hc_bd θ) (norm_nonneg _) (by positivity))
      have hΨa : Ψ_fin a = sb.partialProj K (c θ) := by
        simp [Ψ_fin, sum_apply, SchauderBasis.partialProj_apply, ← Fin.sum_univ_eq_sum_range, a]
      have hcov_a := ht_cov ⟨a, ha_mem, rfl⟩
      rw [Set.mem_iUnion₂] at hcov_a
      obtain ⟨y, hyt, hay⟩ := hcov_a
      rw [Metric.mem_ball] at hay
      refine Set.mem_iUnion₂.2 ⟨y, hyt, Metric.mem_ball.2 ?_⟩
      have hd1 : dist (c θ) (Ψ_fin a) < δ / 2 := by
        rw [dist_eq_norm, hΨa]; exact hc_proj_lt θ
      calc dist (c θ) y ≤ dist (c θ) (Ψ_fin a) + dist (Ψ_fin a) y := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hd1 hay
        _ = δ := add_halves δ
    have hKc_comp : IsCompact (closure (Set.range c)) :=
      isCompact_iff_totallyBounded_isComplete.2 ⟨htot_c.closure, isClosed_closure.isComplete⟩
    intro ε hε
    obtain ⟨K_Y, hKY_comp, hKY_lt⟩ := htight ε hε
    let K_diff : Set B := (fun p : B × B ↦ p.1 - p.2) '' (K_Y ×ˢ closure (Set.range c))
    have hKd_comp : IsCompact K_diff :=
      (hKY_comp.prod hKc_comp).image (continuous_fst.sub continuous_snd)
    refine ⟨K_diff, hKd_comp, ?_⟩
    have hbdd_KY : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (Y θ)).real K_Yᶜ) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        have := isProbabilityMeasure_map_any (P θ) (Y θ)
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_) hKY_lt
    rintro _ ⟨θ, rfl⟩
    dsimp only
    have hsub_aem : AEMeasurable (fun ω ↦ Y θ ω - c θ) (P θ) :=
      (hY_aem θ).sub aemeasurable_const
    rw [Measure.real_def, Measure.map_apply_of_aemeasurable hsub_aem
      hKd_comp.isClosed.measurableSet.compl, ← Measure.real_def]
    have hmap_KY : ((P θ).map (Y θ)).real K_Yᶜ = (P θ).real (Y θ ⁻¹' K_Yᶜ) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable (hY_aem θ) hKY_comp.isClosed.measurableSet.compl]
    have hpre_sub : (fun ω ↦ Y θ ω - c θ) ⁻¹' K_diffᶜ ⊆ Y θ ⁻¹' K_Yᶜ :=
      fun ω hω hy ↦ hω ⟨(Y θ ω, c θ), ⟨hy, subset_closure ⟨θ, rfl⟩⟩, rfl⟩
    exact (measureReal_mono hpre_sub).trans (hmap_KY ▸ le_csSup hbdd_KY ⟨θ, rfl⟩)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    intro ε hε; refine ⟨∅, isCompact_empty, ?_⟩
    rw [Set.range_eq_empty _, Real.sSup_empty]; exact hε

theorem ghcm_opStat_asymptotic_normality {Θ Ω ι_X ι_Y H_X H_Y : Type*}
    [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_seq : ℕ → Θ → Ω → H_X} {ξ_seq : ℕ → Θ → Ω → H_Y}
    {Δf : (n : ℕ) → Θ → Fin n → Ω → H_X} {Δg : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    {mFf mFg : ℕ → Θ → MeasurableSpace Ω}
    (hmFf : ∀ n θ, mFf n θ ≤ m₀) (hmFg : ∀ n θ, mFg n θ ≤ m₀)
    (hε_meas : ∀ θ, StronglyMeasurable[m₀] (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable[m₀] (ξ θ))
    (hε_seq_meas : ∀ i θ, StronglyMeasurable[m₀] (ε_seq i θ))
    (hξ_seq_meas : ∀ i θ, StronglyMeasurable[m₀] (ξ_seq i θ))
    (hindep_εξ : ∀ θ, iIndepFun (fun i ω ↦ (ε_seq i θ ω, ξ_seq i θ ω)) (P θ))
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    (hΔf_meas : ∀ n θ i, StronglyMeasurable[mFf n θ] (Δf n θ i))
    (hΔg_meas : ∀ n θ i, StronglyMeasurable[mFg n θ] (Δg n θ i))
    (hrem_op_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)))
      (fun _ _ ↦ 0))
    {η K_mom : ℝ} (hη : 0 < η) (_hK_mom : 0 < K_mom)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ ε_seq i θ ω + Δf n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ ξ_seq i θ ω + Δg n θ i ω
    let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
    let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) :=
      fun θ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) •
          ∑ i : Fin n, (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)))
        (hilbertGaussian 0 (C_cent θ).op))) atTop (𝓝 0) := by
  intro ε_hat ξ_hat K_op C_cent
  let Φ := hsConjIsometry emb_X b_X emb_Y b_Y
  let Ψ := hsRetrCLM emb_X b_X emb_Y b_Y
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
      (hint_mom θ)
  have hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
      ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
    have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
      (integrable_const 1).fun_add (hint_mom θ)
    calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
        ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
          integral_mono h1 h2 fun ω ↦ by
            have hr := norm_sq_le_one_add_rpow (hsOuter (ε θ ω) (ξ θ ω)) (p := 2 + η) (by linarith)
            rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
      _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
          rw [integral_add (integrable_const 1) (hint_mom θ), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ 1 + K_mom := by linarith [hmom_high θ]
  have hK_norm_le : ∀ θ, ‖K_op θ‖ ≤ Real.sqrt (1 + K_mom) := fun θ ↦ by
    have hsq : ‖K_op θ‖ ^ 2 ≤ 1 + K_mom := by
      let m := ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ∂P θ
      have hnn : 0 ≤ ∫ ω, (‖hsOuter (ε θ ω) (ξ θ ω)‖ - m) ^ 2 ∂P θ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ ω, (‖hsOuter (ε θ ω) (ξ θ ω)‖ - m) ^ 2 =
          ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 - (2 * m) * ‖hsOuter (ε θ ω) (ξ θ ω)‖ + m ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp] at hnn
      have hi2 := (hW_lp2 θ).integrable_norm_pow (by norm_num)
      have hi1 := ((hW_lp2 θ).integrable one_le_two).norm.const_mul (2 * m)
      have hsub_i : Integrable
          (fun ω ↦ ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 - (2 * m) * ‖hsOuter (ε θ ω) (ξ θ ω)‖) (P θ) :=
        hi2.sub hi1
      rw [integral_add hsub_i (integrable_const (m ^ 2)), integral_sub hi2 hi1,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hnn
      have h1 : ‖K_op θ‖ ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      have h2 : ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom := by
        refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_) |>.trans_le (hM2_bd θ))
        rw [norm_hsOuter, mul_pow]
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (K_op θ))]; exact Real.sqrt_le_sqrt hsq
  have htails := tendsto_seqHSBasis_tail_of_double_tail P emb_X b_X emb_Y b_Y
    (fun θ ↦ (hε_meas θ).aestronglyMeasurable) (fun θ ↦ (hξ_meas θ).aestronglyMeasurable)
    (by positivity : 0 ≤ 1 + K_mom) hW_lp2 hM2_bd hcond_iv
  let Wc : Θ → Ω → HSOp H_X H_Y := fun θ ω ↦ hsOuter (ε θ ω) (ξ θ ω) - K_op θ
  let Wc_seq : ℕ → Θ → Ω → HSOp H_X H_Y := fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω) - K_op θ
  have hWc_mean : ∀ θ, ∫ ω, Φ (Wc θ ω) ∂P θ = 0 := fun θ ↦ by
    have hW_int := (hW_lp2 θ).integrable one_le_two
    have hdiff_int : Integrable (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω) - K_op θ) (P θ) :=
      hW_int.sub (integrable_const (K_op θ))
    change ∫ ω, Φ.toContinuousLinearMap (hsOuter (ε θ ω) (ξ θ ω) - K_op θ) ∂P θ = 0
    rw [Φ.toContinuousLinearMap.integral_comp_comm hdiff_int,
      integral_sub hW_int (integrable_const (K_op θ)), integral_const, probReal_univ, one_smul]
    simp [K_op, ghcmExpCondCov]
  let K_clt : ℝ := (2 : ℝ) ^ (2 + η) * (K_mom + (Real.sqrt (1 + K_mom)) ^ (2 + η)) + 1
  have hKclt_pos : 0 < K_clt := by positivity
  have hWc_rpow : ∀ θ, Integrable (fun ω ↦ ‖Φ (Wc θ ω)‖ ^ (2 + η)) (P θ) ∧
      ∫ ω, ‖Φ (Wc θ ω)‖ ^ (2 + η) ∂P θ ≤ K_clt := fun θ ↦ by
    have hp_nn : 0 ≤ 2 + η := by linarith
    have hdom : ∀ ω, ‖Φ (Wc θ ω)‖ ^ (2 + η) ≤
        (2 : ℝ) ^ (2 + η) * (‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) +
          (Real.sqrt (1 + K_mom)) ^ (2 + η)) := fun ω ↦ by
      rw [Φ.norm_map]
      have h1 : ‖Wc θ ω‖ ≤ ‖hsOuter (ε θ ω) (ξ θ ω)‖ + Real.sqrt (1 + K_mom) :=
        (norm_sub_le _ _).trans (by linarith [hK_norm_le θ])
      have h2 : (‖hsOuter (ε θ ω) (ξ θ ω)‖ + Real.sqrt (1 + K_mom)) ^ (2 + η) ≤
          (2 * max ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom)),
            le_max_right ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom))]) hp_nn
      have h3 : (max ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) ≤
          ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ (2 + η) + (Real.sqrt (1 + K_mom)) ^ (2 + η) := by
        rcases max_cases ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom)) with ⟨hm, _⟩ | ⟨hm, _⟩
          <;> rw [hm]
        · linarith [Real.rpow_nonneg (Real.sqrt_nonneg (1 + K_mom)) (2 + η)]
        · linarith [Real.rpow_nonneg (norm_nonneg (hsOuter (ε θ ω) (ξ θ ω))) (2 + η)]
      calc ‖Wc θ ω‖ ^ (2 + η)
          ≤ (2 * max ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
            (Real.rpow_le_rpow (norm_nonneg _) h1 hp_nn).trans h2
        _ = (2 : ℝ) ^ (2 + η) *
              (max ‖hsOuter (ε θ ω) (ξ θ ω)‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ (2 : ℝ) ^ (2 + η) * (‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) +
              (Real.sqrt (1 + K_mom)) ^ (2 + η)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [norm_hsOuter, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] using h3
    have hint_dom : Integrable (fun ω ↦ (2 : ℝ) ^ (2 + η) *
        (‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) + (Real.sqrt (1 + K_mom)) ^ (2 + η))) (P θ) :=
      ((hint_mom θ).fun_add (integrable_const _)).const_mul _
    have hasm : AEStronglyMeasurable (fun ω ↦ ‖Φ (Wc θ ω)‖ ^ (2 + η)) (P θ) :=
      ((Real.continuous_rpow_const hp_nn).comp continuous_norm).comp_aestronglyMeasurable
        (Φ.continuous.comp_aestronglyMeasurable
          (((hW_lp2 θ).sub (memLp_const _)).aestronglyMeasurable))
    have hint_Wc : Integrable (fun ω ↦ ‖Φ (Wc θ ω)‖ ^ (2 + η)) (P θ) :=
      hint_dom.mono' hasm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hdom ω)
    refine ⟨hint_Wc, (integral_mono hint_Wc hint_dom hdom).trans ?_⟩
    rw [integral_const_mul, integral_add (hint_mom θ) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [K_clt]
    have hmul : (2 : ℝ) ^ (2 + η) * ((∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ) +
        (Real.sqrt (1 + K_mom)) ^ (2 + η)) ≤
        (2 : ℝ) ^ (2 + η) * (K_mom + (Real.sqrt (1 + K_mom)) ^ (2 + η)) :=
      mul_le_mul_of_nonneg_left (by linarith [hmom_high θ]) (by positivity)
    linarith
  have hWc_indep : ∀ θ, iIndepFun (fun i ω ↦ Φ (Wc_seq i θ ω)) (P θ) := fun θ ↦
    (hindep_εξ θ).comp (fun _ p ↦ Φ (hsOuter p.1 p.2 - K_op θ))
      (fun _ ↦ (Φ.continuous.comp (continuous_hsOuter.sub continuous_const)).measurable)
  have hWc_ident : ∀ i θ, IdentDistrib (fun ω ↦ Φ (Wc_seq i θ ω)) (fun ω ↦ Φ (Wc θ ω))
      (P θ) (P θ) := fun i θ ↦
    (hident_εξ i θ).comp (Φ.continuous.comp (continuous_hsOuter.sub continuous_const)).measurable
  have hcov_Φ : ∀ θ, covOp (P θ) (fun ω ↦ Φ (Wc θ ω)) = (tcConjByIsometry Φ (C_cent θ)).op :=
    fun θ ↦ by
      have hΦWc_lp : MemLp (fun ω ↦ Φ (Wc θ ω)) 2 (P θ) :=
        Φ.toContinuousLinearMap.comp_memLp' ((hW_lp2 θ).sub (memLp_const _))
      refine ContinuousLinearMap.ext fun S ↦ _root_.ext_inner_right ℝ fun T ↦ ?_
      rw [covOp, inner_crossCovOp hΦWc_lp hΦWc_lp T S, hWc_mean θ, tcConjByIsometry_op,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← adjoint_inner_right Φ.toContinuousLinearMap _ T,
        ghcmCenteredPopCov_op_eq_covOp (hW_lp2 θ), covOp,
        inner_crossCovOp (hW_lp2 θ) (hW_lp2 θ)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [sub_zero, Wc, K_op, ghcmExpCondCov]
      change ⟪Φ.toContinuousLinearMap _, T⟫_ℝ * ⟪Φ.toContinuousLinearMap _, S⟫_ℝ = _
      rw [← adjoint_inner_right Φ.toContinuousLinearMap _ S,
        ← adjoint_inner_right Φ.toContinuousLinearMap _ T]
  have hclt_tail : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ⟪covOp (P θ) (fun ω ↦ Φ (Wc θ ω)) (seqHSBasis (K + k)),
        seqHSBasis (K + k)⟫_ℝ)) atTop (𝓝 0) := by
    refine htails.2.congr fun K ↦ ?_
    congr 1; ext r; simp only [Set.mem_range]
    refine exists_congr fun θ ↦ ?_
    have hts : (∑' k : ℕ, ⟪(tcConjByIsometry Φ (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ))).op
          (seqHSBasis (K + k)), seqHSBasis (K + k)⟫_ℝ) =
        ∑' k : ℕ, ⟪covOp (P θ) (fun ω ↦ Φ (Wc θ ω)) (seqHSBasis (K + k)),
          seqHSBasis (K + k)⟫_ℝ :=
      tsum_congr fun k ↦ by rw [hcov_Φ θ]
    rw [hts]
  have hclt_seq := prop19_uniform_hilbert_clt_law P seqHSBasis hWc_mean hη hKclt_pos
    (fun θ ↦ (hWc_rpow θ).1) (fun θ ↦ (hWc_rpow θ).2) hWc_indep hWc_ident hclt_tail
  have hclt_U : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ ω))
        (hilbertGaussian 0 (C_cent θ).op))) atTop (𝓝 0) := by
    have hΨ_lip : LipschitzWith 1 Ψ := by
      have h1 : ‖Ψ‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact norm_hsRetrCLM_le emb_X b_X emb_Y b_Y
      exact Ψ.lipschitzWith.weaken h1
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      have hbdd_seq : ∀ n : ℕ, BddAbove (Set.range fun θ : Θ ↦
          MeasureTheory.boundedLipDist
            ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, Φ (Wc_seq i θ ω)))
            (hilbertGaussian 0 (covOp (P θ) (fun ω ↦ Φ (Wc θ ω))))) :=
        fun n ↦ ⟨2, by
          rintro _ ⟨θ, rfl⟩
          exact MeasureTheory.boundedLipDist_le_two
            ⟨(P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, Φ (Wc_seq i θ ω)),
              isProbabilityMeasure_map_any (P θ) _⟩
            ⟨hilbertGaussian 0 (covOp (P θ) (fun ω ↦ Φ (Wc θ ω))), inferInstance⟩⟩
      refine squeeze_zero
        (fun _ ↦ Real.sSup_nonneg
          (by rintro _ ⟨_, rfl⟩; exact MeasureTheory.boundedLipDist_nonneg _ _))
        (fun n ↦ csSup_le (Set.range_nonempty _) ?_) hclt_seq
      rintro _ ⟨θ, rfl⟩
      refine le_trans ?_ (le_csSup (hbdd_seq n) ⟨θ, rfl⟩)
      let U_n : Ω → HSOp H_X H_Y := fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ ω
      have hU_meas : Measurable U_n :=
        (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
          ((continuous_hsOuter.comp_stronglyMeasurable
            ((hε_seq_meas i.1 θ).prodMk (hξ_seq_meas i.1 θ))).sub
            (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ K_op θ)).measurable)
          |>.const_smul ((Real.sqrt (n : ℝ))⁻¹)
      have hΦU_eq : (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, Φ (Wc_seq i θ ω)) =
          Φ ∘ U_n := by
        funext ω
        dsimp only [U_n, Function.comp_apply]
        rw [map_smul, map_sum, Fin.sum_univ_eq_sum_range (fun i ↦ Φ (Wc_seq i θ ω))]
      have hΨ_map_U : ((P θ).map (Φ ∘ U_n)).map Ψ = (P θ).map U_n := by
        rw [Measure.map_map Ψ.measurable (Φ.continuous.measurable.comp hU_meas)]
        congr 1; funext ω; exact hsRetrCLM_conj emb_X b_X emb_Y b_Y (U_n ω)
      have hΨ_map_G : (hilbertGaussian 0 (covOp (P θ) (fun ω ↦ Φ (Wc θ ω)))).map Ψ =
          hilbertGaussian 0 (C_cent θ).op := by
        rw [hcov_Φ θ,
          ← hilbertGaussian_map_isometry Φ (isPositive_ghcmCenteredPopCov (hW_lp2 θ)),
          Measure.map_map Ψ.measurable Φ.toContinuousLinearMap.measurable]
        have hid : Ψ ∘ Φ.toContinuousLinearMap = id := by
          funext T; exact hsRetrCLM_conj emb_X b_X emb_Y b_Y T
        rw [hid, Measure.map_id]
      let Ω₂ := HSOp SeqL2 SeqL2 × HSOp SeqL2 SeqL2
      let μ₂ : Measure Ω₂ :=
        ((P θ).map (Φ ∘ U_n)).prod (hilbertGaussian 0 (covOp (P θ) (fun ω ↦ Φ (Wc θ ω))))
      have : IsProbabilityMeasure ((P θ).map (Φ ∘ U_n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (Φ.continuous.measurable.comp hU_meas).aemeasurable).2 inferInstance
      have hd_prod := dBL_comp_lipschitz_le μ₂ measurable_fst.aemeasurable
        measurable_snd.aemeasurable hΨ_lip
      have hfst : μ₂.map Prod.fst = (P θ).map (Φ ∘ U_n) := by simp [μ₂, Measure.map_fst_prod]
      have hsnd : μ₂.map Prod.snd = hilbertGaussian 0 (covOp (P θ) (fun ω ↦ Φ (Wc θ ω))) := by
        simp [μ₂, Measure.map_snd_prod]
      have hΨfst : μ₂.map (fun p : Ω₂ ↦ Ψ p.1) = (P θ).map U_n := by
        have h1 : (fun p : Ω₂ ↦ Ψ p.1) = Ψ ∘ Prod.fst := rfl
        rw [h1, ← Measure.map_map Ψ.measurable measurable_fst, hfst, hΨ_map_U]
      have hΨsnd : μ₂.map (fun p : Ω₂ ↦ Ψ p.2) = hilbertGaussian 0 (C_cent θ).op := by
        have h1 : (fun p : Ω₂ ↦ Ψ p.2) = Ψ ∘ Prod.snd := rfl
        rw [h1, ← Measure.map_map Ψ.measurable measurable_snd, hsnd, hΨ_map_G]
      dsimp only [dBL] at hd_prod
      rw [hfst, hsnd, hΨfst, hΨsnd, ← hΦU_eq] at hd_prod
      simpa only [NNReal.coe_one, max_self, one_mul] using hd_prod
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      have hemp : ∀ n : ℕ, (Set.range fun θ : Θ ↦ MeasureTheory.boundedLipDist
          ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ ω))
          (hilbertGaussian 0 (C_cent θ).op)) = ∅ := fun _ ↦ Set.range_eq_empty _
      simp_rw [hemp, Real.sSup_empty]
      exact tendsto_const_nhds
  let P' : Θ → Measure (Ω × HSOp H_X H_Y) :=
    fun θ ↦ (P θ).prod (hilbertGaussian 0 (C_cent θ).op)
  have : ∀ θ, IsProbabilityMeasure (P' θ) := fun _ ↦ inferInstance
  let U'_seq : ℕ → Θ → Ω × HSOp H_X H_Y → HSOp H_X H_Y := fun n θ p ↦
    ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ p.1
  let R'_seq : ℕ → Θ → Ω × HSOp H_X H_Y → HSOp H_X H_Y := fun n θ p ↦
    ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
      (hsOuter (Δf n θ i p.1) (Δg n θ i p.1) + hsOuter (Δf n θ i p.1) (ξ_seq i θ p.1) +
        hsOuter (ε_seq i θ p.1) (Δg n θ i p.1))
  let G' : Θ → Ω × HSOp H_X H_Y → HSOp H_X H_Y := fun _ ↦ Prod.snd
  have hU_m : ∀ (n : ℕ) θ, Measurable (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) •
      ∑ i : Fin n, Wc_seq i θ ω) := fun n θ ↦
    (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
      ((continuous_hsOuter.comp_stronglyMeasurable
        ((hε_seq_meas i.1 θ).prodMk (hξ_seq_meas i.1 θ))).sub
        (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ K_op θ)).measurable)
      |>.const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hR_m : ∀ (n : ℕ) θ, Measurable (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
      (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
        hsOuter (ε_seq i θ ω) (Δg n θ i ω))) := fun n θ ↦
    (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
      (((continuous_hsOuter.comp_stronglyMeasurable
        (((hΔf_meas n θ i).mono (hmFf n θ)).prodMk ((hΔg_meas n θ i).mono (hmFg n θ)))).add
        (continuous_hsOuter.comp_stronglyMeasurable
          (((hΔf_meas n θ i).mono (hmFf n θ)).prodMk (hξ_seq_meas i.1 θ)))).add
        (continuous_hsOuter.comp_stronglyMeasurable
          ((hε_seq_meas i.1 θ).prodMk ((hΔg_meas n θ i).mono (hmFg n θ))))).measurable)
      |>.const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hU'_dBL : UniformlyConvergesInDistrib P' U'_seq G' := by
    unfold UniformlyConvergesInDistrib
    refine hclt_U.congr fun n ↦ ?_
    congr 1; ext r; simp only [Set.mem_range]
    refine exists_congr fun θ ↦ ?_
    have hfst : (P' θ).map (U'_seq n θ) =
        (P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) := by
      have hU'_eq : U'_seq n θ =
          (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) ∘ Prod.fst := rfl
      rw [hU'_eq, ← Measure.map_map (hU_m n θ) measurable_fst]
      simp [P', Measure.map_fst_prod]
    have hsnd : (P' θ).map (G' θ) = hilbertGaussian 0 (C_cent θ).op := by
      dsimp only [P', G']
      rw [Measure.map_snd_prod]
      simp
    rw [dBL, hfst, hsnd]
  have hR'_prob : UniformlyConvergesInProb P' R'_seq (fun _ _ ↦ 0) := by
    intro ε hε
    refine (hrem_op_zero ε hε).congr fun n ↦ ?_
    congr 1; ext r; simp only [Set.mem_range]
    refine exists_congr fun θ ↦ ?_
    have hm : MeasurableSet {ω : Ω | ε ≤ ‖(((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω))) - 0‖} :=
      measurableSet_le measurable_const (by simpa [sub_zero] using (hR_m n θ).norm)
    have hval : ((P' θ).real {p : Ω × HSOp H_X H_Y | ε ≤ ‖R'_seq n θ p - 0‖}) =
        (P θ).real {ω : Ω | ε ≤ ‖(((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
          (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
            hsOuter (ε_seq i θ ω) (Δg n θ i ω))) - 0‖} := by
      have hset_eq : {p : Ω × HSOp H_X H_Y | ε ≤ ‖R'_seq n θ p - 0‖} =
          Prod.fst ⁻¹' {ω : Ω | ε ≤ ‖(((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
            (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
              hsOuter (ε_seq i θ ω) (Δg n θ i ω))) - 0‖} := rfl
      rw [Measure.real_def, Measure.real_def, hset_eq, ← Measure.map_apply measurable_fst hm]
      simp [P', Measure.map_fst_prod]
    rw [hval]
  have hU'_m : ∀ n θ, Measurable (U'_seq n θ) := fun n θ ↦ (hU_m n θ).comp measurable_fst
  have hR'_m : ∀ n θ, Measurable (R'_seq n θ) := fun n θ ↦ (hR_m n θ).comp measurable_fst
  have hslut := prop15_uniform_slutsky_add P' hU'_m hR'_m hU'_dBL hR'_prob
  unfold UniformlyConvergesInDistrib at hslut
  refine hslut.congr fun n ↦ ?_
  congr 1; ext r; simp only [Set.mem_range]
  refine exists_congr fun θ ↦ ?_
  have hsum_eq : (fun p : Ω × HSOp H_X H_Y ↦ U'_seq n θ p + R'_seq n θ p) =
      (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)) ∘
        Prod.fst := by
    funext p; dsimp only [U'_seq, R'_seq, Function.comp_apply, ghcmResidualOuter, ε_hat, ξ_hat,
      Wc_seq]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsOuter_add_left, hsOuter_add_right, hsOuter_add_right]; abel
  have hm_tot : Measurable (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) •
      ∑ i : Fin n, (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)) :=
    (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
      ((continuous_hsOuter.comp_stronglyMeasurable
        (((hε_seq_meas i.1 θ).add ((hΔf_meas n θ i).mono (hmFf n θ))).prodMk
          ((hξ_seq_meas i.1 θ).add ((hΔg_meas n θ i).mono (hmFg n θ))))).sub
        (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ K_op θ)).measurable)
      |>.const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hfst : (P' θ).map (fun p : Ω × HSOp H_X H_Y ↦ U'_seq n θ p + R'_seq n θ p) =
      (P θ).map (fun ω : Ω ↦ ((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)) := by
    rw [hsum_eq, ← Measure.map_map hm_tot measurable_fst]
    simp [P', Measure.map_fst_prod]
  have hsnd : (P' θ).map (G' θ) = hilbertGaussian 0 (C_cent θ).op := by
    dsimp only [P', G']
    rw [Measure.map_snd_prod]
    simp
  rw [dBL, hfst, hsnd]

end Papers.arxiv_2101_07108
