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

public import Papers.arxiv_2101_07108.GHCMMasterConditioning

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
/-!
# GHCM Asymptotic Normality and Trace-Class Covariance Consistency (Theorem 2, §4.1 & §C.2.2)

Formalization of **Theorem 2 (`thm:asymptotic normality and covariance estimation`,
`article.tex:719–739, 3056–3171`)** of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`):

- **`ghcm_empCov_trace_consistency` & `ghcm_general_asymptotic_normality_and_cov`**: unified
  asymptotic-normality and trace-class empirical covariance consistency engine (accounting for the
  exact $\frac{1}{n-1}$ denominator in $\hat{\mathscr{C}}$) shared by **Theorem 2** (in-sample null
  GHCM), **Theorem 4** (sample-split GHCM under general alternatives), and **Theorem 5** (ridge
  regression GHCM with GCV).
- **Arbitrary-measurable-space conditional-independence calculus**:
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

private lemma add_group_empCov_decomp {G : Type*} [AddCommGroup G] (a b c d : G) :
    a - b - (c - d) = a - b - c + d := by
  abel

private lemma sum_fin_const_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (n : ℕ) (x : M) : (∑ _i : Fin n, x) = (n : ℝ) • x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma ghcmEmpCov_decomp {H_X H_Y : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    {n : ℕ} (hn : 2 ≤ n) (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y)
    (C : TraceClassOp (HSOp H_X H_Y)) :
    let R := ghcmResidualOuter ε_hat ξ_hat
    let Rbar := ghcmMeanResidualOuter ε_hat ξ_hat
    let Ctilde : TraceClassOp (HSOp H_X H_Y) :=
      ((n : ℝ)⁻¹) • (∑ i : Fin n, tcOuter (R i) (R i)) - tcOuter Rbar Rbar
    ghcmEmpCov ε_hat ξ_hat - C =
      (((n : ℝ) - 1)⁻¹ * (n : ℝ)) • (Ctilde - C) + (((n : ℝ) - 1)⁻¹) • C := by
  intro R Rbar Ctilde
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum_R : ∑ i : Fin n, R i = (n : ℝ) • Rbar := by
    dsimp only [Rbar, ghcmMeanResidualOuter, R]
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hsum_sq : (∑ i : Fin n, tcOuter (R i - Rbar) (R i - Rbar)) = (n : ℝ) • Ctilde := by
    have hexp : ∀ i : Fin n, tcOuter (R i - Rbar) (R i - Rbar) =
        (tcOuter (R i) (R i) - tcOuter (R i) Rbar) - (tcOuter Rbar (R i) - tcOuter Rbar Rbar) :=
      fun i ↦ by rw [tcOuter_sub_left, tcOuter_sub_right, tcOuter_sub_right]
    simp_rw [hexp, Finset.sum_sub_distrib]
    have hL : ∑ i : Fin n, tcOuter (R i) Rbar = (n : ℝ) • tcOuter Rbar Rbar := by
      let φ : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM.flip Rbar
      have h1 : ∑ i : Fin n, tcOuter (R i) Rbar = φ (∑ i : Fin n, R i) := by
        simp [φ]
      rw [h1, hsum_R, map_smul]; simp [φ]
    have hR : ∑ i : Fin n, tcOuter Rbar (R i) = (n : ℝ) • tcOuter Rbar Rbar := by
      let ψ : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM Rbar
      have h1 : ∑ i : Fin n, tcOuter Rbar (R i) = ψ (∑ i : Fin n, R i) := by
        simp [ψ]
      rw [h1, hsum_R, map_smul]; simp [ψ]
    have hconst : ∑ _i : Fin n, tcOuter Rbar Rbar = (n : ℝ) • tcOuter Rbar Rbar :=
      sum_fin_const_smul n (tcOuter Rbar Rbar)
    rw [hL, hR, hconst]
    dsimp only [Ctilde]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self, sub_zero]
  dsimp only [ghcmEmpCov]
  change (((n : ℝ) - 1)⁻¹) • (∑ i : Fin n, tcOuter (R i - Rbar) (R i - Rbar)) - C =
    (((n : ℝ) - 1)⁻¹ * (n : ℝ)) • (Ctilde - C) + (((n : ℝ) - 1)⁻¹) • C
  rw [hsum_sq, smul_smul]
  have hscalar : (((n : ℝ) - 1)⁻¹ * (n : ℝ)) • C - (((n : ℝ) - 1)⁻¹) • C = C := by
    rw [← sub_smul]
    have h1 : ((n : ℝ) - 1)⁻¹ * (n : ℝ) - ((n : ℝ) - 1)⁻¹ = 1 := by
      field_simp [hn1_ne]
    rw [h1, one_smul]
  conv_lhs => rw [← hscalar]
  dsimp only [Ctilde]
  rw [smul_sub, smul_sub, smul_sub]
  exact add_group_empCov_decomp (G := TraceClassOp (HSOp H_X H_Y)) _ _ _ _

private lemma add_group_sq_sub {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) + (c + d) - a = d + (c + b) := by
  abel

private lemma add_group_res_decomp {G : Type*} [AddCommGroup G] (a b c d k : G) :
    (a + b) + (c + d) = k + ((a - k) + (d + c + b)) := by
  abel

private lemma add_group_ctilde_decomp {G : Type*} [AddCommGroup G] (r w wc l1 l2 c kk m : G)
    (hw : w = wc + l1 + l2 + kk) :
    (r - m) - c = ((r - w) + ((wc - c) + (l1 + l2))) + (kk - m) := by
  subst hw; abel

private lemma norm_tcOuter_add_sub_self_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (w d : H) :
    ‖tcOuter (w + d) (w + d) - tcOuter w w‖ ≤ ‖d‖ ^ 2 + 2 * (‖d‖ * ‖w‖) := by
  have hexp : tcOuter (w + d) (w + d) - tcOuter w w =
      tcOuter d d + (tcOuter d w + tcOuter w d) := by
    rw [tcOuter_add_left, tcOuter_add_right, tcOuter_add_right]
    exact add_group_sq_sub (G := TraceClassOp H) _ _ _ _
  rw [hexp]
  calc ‖tcOuter d d + (tcOuter d w + tcOuter w d)‖
      ≤ ‖tcOuter d d‖ + ‖tcOuter d w + tcOuter w d‖ := norm_add_le _ _
    _ ≤ ‖tcOuter d d‖ + (‖tcOuter d w‖ + ‖tcOuter w d‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ = ‖d‖ ^ 2 + 2 * (‖d‖ * ‖w‖) := by
        simp only [norm_tcOuter]; ring

private lemma uniform_prob_zero_sqrt_mul_bounded_l1 {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {D W : ℕ → Θ → Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hD_nn : ∀ n θ ω, 0 ≤ D n θ ω) (hW_nn : ∀ n θ ω, 0 ≤ W n θ ω)
    (hW_int : ∀ n θ, Integrable (W n θ) (P θ))
    (hW_exp : ∀ n θ, ∫ ω, W n θ ω ∂P θ ≤ M)
    (hD_zero : UniformlyConvergesInProb P D (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P (fun n θ ω ↦ Real.sqrt (D n θ ω * W n θ ω)) (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hD_zero ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let B : ℝ := 2 * M / η + 1
  have hB_pos : 0 < B := by positivity
  have hMB_lt : M / B < η / 2 := by
    rw [div_lt_iff₀ hB_pos]
    have h1 : η / 2 * B = M + η / 2 := by dsimp only [B]; field_simp [hη.ne']
    linarith
  filter_upwards [(Metric.tendsto_nhds.1 (hD_zero θ_seq (ε ^ 2 / B) (by positivity)))
    (η / 2) (half_pos hη)] with n hnD
  let θ := θ_seq n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnD ⊢
  have hsub : {ω | ε ≤ ‖Real.sqrt (D n θ ω * W n θ ω) - 0‖} ⊆
      {ω | ε ^ 2 / B ≤ ‖D n θ ω - 0‖} ∪ {ω | B ≤ W n θ ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hD_nn n θ ω), mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have hsq : ε ^ 2 ≤ D n θ ω * W n θ ω := by
      have h1 := pow_le_pow_left₀ hε.le hω 2
      rwa [Real.sq_sqrt (mul_nonneg (hD_nn n θ ω) (hW_nn n θ ω))] at h1
    have hlt : D n θ ω * W n θ ω < (ε ^ 2 / B) * B :=
      mul_lt_mul'' hnot.1 hnot.2 (hD_nn n θ ω) (hW_nn n θ ω)
    rw [div_mul_cancel₀ _ hB_pos.ne'] at hlt
    linarith
  have hW_tail : (P θ).real {ω | B ≤ W n θ ω} < η / 2 :=
    ((real_markov_ineq (hW_nn n θ) (hW_int n θ) hB_pos).trans
      (div_le_div_of_nonneg_right (hW_exp n θ) hB_pos.le)).trans_lt hMB_lt
  calc (P θ).real {ω | ε ≤ ‖Real.sqrt (D n θ ω * W n θ ω) - 0‖}
      ≤ (P θ).real ({ω | ε ^ 2 / B ≤ ‖D n θ ω - 0‖} ∪ {ω | B ≤ W n θ ω}) :=
        measureReal_mono hsub
    _ ≤ (P θ).real {ω | ε ^ 2 / B ≤ ‖D n θ ω - 0‖} + (P θ).real {ω | B ≤ W n θ ω} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hnD hW_tail
    _ = η := add_halves η

private lemma ghcm_empCov_termB_centered_zero {Θ Ω ι_X ι_Y H_X H_Y : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_seq : ℕ → Θ → Ω → H_X} {ξ_seq : ℕ → Θ → Ω → H_Y}
    (hε_meas : ∀ θ, StronglyMeasurable (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable (ξ θ))
    (hindep_εξ : ∀ θ, iIndepFun (fun i ω ↦ (ε_seq i θ ω, ξ_seq i θ ω)) (P θ))
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    {η K_mom : ℝ} (hη : 0 < η) (_hK_mom : 0 < K_mom)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
    let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) :=
      fun θ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)
    let Wc_seq : ℕ → Θ → Ω → HSOp H_X H_Y :=
      fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω) - K_op θ
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) •
        ∑ i : Fin n, (tcOuter (Wc_seq i θ ω) (Wc_seq i θ ω) - C_cent θ))
      (fun _ _ ↦ 0) := by
  intro K_op C_cent Wc_seq
  let Φ := hsConjIsometry emb_X b_X emb_Y b_Y
  let Φ_tc := tcConjByIsometry Φ
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
      (hint_mom θ)
  have hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
      ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
    have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
      (integrable_const (1 : ℝ)).fun_add (hint_mom θ)
    calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
        ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
          integral_mono h1 h2 fun ω ↦ by
            have hr := norm_sq_le_one_add_rpow (hsOuter (ε θ ω) (ξ θ ω)) (p := 2 + η) (by linarith)
            rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
      _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
          rw [integral_add (integrable_const (1 : ℝ)) (hint_mom θ), integral_const, probReal_univ,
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
      have h2 : ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom :=
        (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
      dsimp only [m] at hnn h1
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (K_op θ))]; exact Real.sqrt_le_sqrt hsq
  have htails := tendsto_seqHSBasis_tail_of_double_tail P emb_X b_X emb_Y b_Y
    (fun θ ↦ (hε_meas θ).aestronglyMeasurable) (fun θ ↦ (hξ_meas θ).aestronglyMeasurable)
    (by positivity : 0 ≤ 1 + K_mom) hW_lp2 hM2_bd hcond_iv
  let Wc : Θ → Ω → HSOp H_X H_Y := fun θ ω ↦ hsOuter (ε θ ω) (ξ θ ω) - K_op θ
  have hWc_mean : ∀ θ, ∫ ω, Φ (Wc θ ω) ∂P θ = 0 := fun θ ↦ by
    have hW_int := (hW_lp2 θ).integrable one_le_two
    have hdiff_int : Integrable (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω) - K_op θ) (P θ) :=
      hW_int.sub (integrable_const (K_op θ))
    change ∫ ω, Φ.toContinuousLinearMap (hsOuter (ε θ ω) (ξ θ ω) - K_op θ) ∂P θ = 0
    rw [Φ.toContinuousLinearMap.integral_comp_comm hdiff_int,
      integral_sub hW_int (integrable_const (K_op θ)), integral_const, probReal_univ, one_smul]
    simp [K_op, ghcmExpCondCov]
  have hΦWc_lp2 : ∀ θ, MemLp (fun ω ↦ Φ (Wc θ ω)) 2 (P θ) := fun θ ↦
    Φ.toContinuousLinearMap.comp_memLp' ((hW_lp2 θ).sub (memLp_const (K_op θ)))
  have hΦWc_sq_le : ∀ θ, ∫ ω, ‖Φ (Wc θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have heq : (∫ ω, ‖Φ (Wc θ ω)‖ ^ 2 ∂P θ) = ∫ ω, ‖tcOuter (Wc θ ω) (Wc θ ω)‖ ∂P θ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Φ.norm_map, norm_tcOuter, ← sq])
    have hle : ∫ ω, ‖Wc θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := by
      have h1 : ∫ ω, ‖Wc θ ω‖ ^ 2 ∂P θ ≤ ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 ∂P θ := by
        let W : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)
        have hW_i : Integrable W (P θ) := (hW_lp2 θ).integrable one_le_two
        have hpt : ∀ ω, ‖W ω - K_op θ‖ ^ 2 =
            ‖W ω‖ ^ 2 - 2 * ⟪K_op θ, W ω⟫_ℝ + ‖K_op θ‖ ^ 2 := fun ω ↦ by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_comm (W ω) (K_op θ)]
          ring
        change ∫ ω, ‖W ω - K_op θ‖ ^ 2 ∂P θ ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P θ
        simp_rw [hpt]
        have hi_sq : Integrable (fun ω ↦ ‖W ω‖ ^ 2) (P θ) :=
          (hW_lp2 θ).integrable_norm_pow (by norm_num)
        have hi_in : Integrable (fun ω ↦ 2 * ⟪K_op θ, W ω⟫_ℝ) (P θ) :=
          (((innerSL ℝ (K_op θ)).integrable_comp hW_i).const_mul 2)
        have hsub : Integrable (fun ω ↦ ‖W ω‖ ^ 2 - 2 * ⟪K_op θ, W ω⟫_ℝ) (P θ) :=
          hi_sq.sub hi_in
        rw [integral_add hsub (integrable_const (‖K_op θ‖ ^ 2)),
          integral_sub hi_sq hi_in, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul]
        have hin : (∫ ω, ⟪K_op θ, W ω⟫_ℝ ∂P θ) = ‖K_op θ‖ ^ 2 := by
          change (∫ ω, (innerSL ℝ (K_op θ)) (W ω) ∂P θ) = ‖K_op θ‖ ^ 2
          rw [(innerSL ℝ (K_op θ)).integral_comp_comm hW_i]
          exact real_inner_self_eq_norm_sq (K_op θ)
        rw [hin]; linarith [sq_nonneg ‖K_op θ‖]
      exact h1.trans ((integral_congr_ae (Eventually.of_forall fun ω ↦ by
        rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ))
    exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
      rw [Φ.norm_map])).trans_le hle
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
        (hΦWc_lp2 θ).aestronglyMeasurable
    have hint_Wc : Integrable (fun ω ↦ ‖Φ (Wc θ ω)‖ ^ (2 + η)) (P θ) :=
      hint_dom.mono' hasm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hdom ω)
    refine ⟨hint_Wc, (integral_mono hint_Wc hint_dom hdom).trans ?_⟩
    rw [integral_const_mul,
      integral_add (hint_mom θ) (integrable_const ((Real.sqrt (1 + K_mom)) ^ (2 + η))),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [K_clt]
    have hmul : (2 : ℝ) ^ (2 + η) * ((∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ) +
        (Real.sqrt (1 + K_mom)) ^ (2 + η)) ≤
        (2 : ℝ) ^ (2 + η) * (K_mom + (Real.sqrt (1 + K_mom)) ^ (2 + η)) :=
      mul_le_mul_of_nonneg_left (by linarith [hmom_high θ]) (by positivity)
    linarith
  let Y_tc : Θ → Ω → TraceClassOp (HSOp SeqL2 SeqL2) :=
    fun θ ω ↦ tcOuter (Φ (Wc θ ω)) (Φ (Wc θ ω))
  have hY_tight : IsUniformlyTight P Y_tc :=
    lemma15_outer_self_traceClass_tight P seqHSBasis (by positivity : 0 ≤ 1 + K_mom)
      hΦWc_lp2 hWc_mean hΦWc_sq_le htails.1
  have hY_aem : ∀ θ, AEMeasurable (Y_tc θ) (P θ) := fun θ ↦
    continuous_tcOuter_self.measurable.comp_aemeasurable (hΦWc_lp2 θ).aemeasurable
  have hY_rpow_eq : ∀ θ ω, ‖Y_tc θ ω‖ ^ (1 + η / 2) = ‖Φ (Wc θ ω)‖ ^ (2 + η) := fun θ ω ↦ by
    dsimp only [Y_tc]
    rw [norm_tcOuter, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hY_int_rpow : ∀ θ, Integrable (fun ω ↦ ‖Y_tc θ ω‖ ^ (1 + η / 2)) (P θ) := fun θ ↦ by
    simp_rw [hY_rpow_eq]; exact (hWc_rpow θ).1
  have hY_mom_rpow : ∀ θ, ∫ ω, ‖Y_tc θ ω‖ ^ (1 + η / 2) ∂P θ ≤ K_clt := fun θ ↦ by
    simp_rw [hY_rpow_eq]; exact (hWc_rpow θ).2
  have hY_mean : ∀ θ, ∫ ω, Y_tc θ ω ∂P θ = Φ_tc (C_cent θ) := fun θ ↦ by
    have hint_c : Integrable (fun ω ↦ tcOuter (Wc θ ω) (Wc θ ω)) (P θ) :=
      integrable_tcOuter_self_of_memLp ((hW_lp2 θ).sub (memLp_const (K_op θ)))
    have hY_eq : Y_tc θ = fun ω ↦ Φ_tc.toContinuousLinearMap (tcOuter (Wc θ ω) (Wc θ ω)) := by
      funext ω; exact (tcConjByIsometry_tcOuter Φ (Wc θ ω) (Wc θ ω)).symm
    rw [hY_eq, Φ_tc.toContinuousLinearMap.integral_comp_comm hint_c]
    rfl
  let Z_tc : Θ → Ω → TraceClassOp (HSOp SeqL2 SeqL2) :=
    fun θ ω ↦ Y_tc θ ω - ∫ ω', Y_tc θ ω' ∂P θ
  let Z_seq : ℕ → Θ → Ω → TraceClassOp (HSOp SeqL2 SeqL2) :=
    fun i θ ω ↦ tcOuter (Φ (Wc_seq i θ ω)) (Φ (Wc_seq i θ ω)) - ∫ ω', Y_tc θ ω' ∂P θ
  have hZ_tight : IsUniformlyTight P Z_tc :=
    isUniformlyTight_sub_expectation_of_schauder (traceClassSchauderBasis seqHSBasis) P
      hY_aem (half_pos hη) hKclt_pos hY_int_rpow hY_mom_rpow hY_tight
  have hZ_mean : ∀ θ, ∫ ω, Z_tc θ ω ∂P θ = 0 := fun θ ↦ by
    have hYi : Integrable (Y_tc θ) (P θ) :=
      ((integrable_const (1 : ℝ)).fun_add (hY_int_rpow θ)).mono' (hY_aem θ).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ norm_le_one_add_rpow (Y_tc θ ω) (by linarith))
    rw [integral_sub hYi (integrable_const (∫ ω', Y_tc θ ω' ∂P θ)),
      integral_const, probReal_univ, one_smul, sub_self]
  let C_Z : ℝ := (2 : ℝ) ^ (1 + η / 2) * (K_clt + (1 + K_mom) ^ (1 + η / 2)) + 1
  have hCZ_pos : 0 < C_Z := by positivity
  have hZ_rpow : ∀ θ, Integrable (fun ω ↦ ‖Z_tc θ ω‖ ^ (1 + η / 2)) (P θ) ∧
      ∫ ω, ‖Z_tc θ ω‖ ^ (1 + η / 2) ∂P θ ≤ C_Z := fun θ ↦ by
    have hp_nn : 0 ≤ 1 + η / 2 := by linarith
    have hC_bd : ‖∫ ω', Y_tc θ ω' ∂P θ‖ ≤ 1 + K_mom := by
      rw [hY_mean θ, Φ_tc.norm_map]
      exact (norm_ghcmCenteredPopCov_le (hW_lp2 θ)).trans (hM2_bd θ)
    have hdom : ∀ ω, ‖Z_tc θ ω‖ ^ (1 + η / 2) ≤
        (2 : ℝ) ^ (1 + η / 2) * (‖Y_tc θ ω‖ ^ (1 + η / 2) + (1 + K_mom) ^ (1 + η / 2)) :=
      fun ω ↦ by
        have h1 : ‖Z_tc θ ω‖ ≤ ‖Y_tc θ ω‖ + (1 + K_mom) :=
          (norm_sub_le _ _).trans (by linarith)
        have h2 : (‖Y_tc θ ω‖ + (1 + K_mom)) ^ (1 + η / 2) ≤
            (2 * max ‖Y_tc θ ω‖ (1 + K_mom)) ^ (1 + η / 2) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [le_max_left ‖Y_tc θ ω‖ (1 + K_mom),
              le_max_right ‖Y_tc θ ω‖ (1 + K_mom)]) hp_nn
        have h3 : (max ‖Y_tc θ ω‖ (1 + K_mom)) ^ (1 + η / 2) ≤
            ‖Y_tc θ ω‖ ^ (1 + η / 2) + (1 + K_mom) ^ (1 + η / 2) := by
          rcases max_cases ‖Y_tc θ ω‖ (1 + K_mom) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
          · linarith [Real.rpow_nonneg (show 0 ≤ 1 + K_mom by positivity) (1 + η / 2)]
          · linarith [Real.rpow_nonneg (norm_nonneg (Y_tc θ ω)) (1 + η / 2)]
        calc ‖Z_tc θ ω‖ ^ (1 + η / 2)
            ≤ (2 * max ‖Y_tc θ ω‖ (1 + K_mom)) ^ (1 + η / 2) :=
              (Real.rpow_le_rpow (norm_nonneg _) h1 hp_nn).trans h2
          _ = (2 : ℝ) ^ (1 + η / 2) * (max ‖Y_tc θ ω‖ (1 + K_mom)) ^ (1 + η / 2) :=
              Real.mul_rpow zero_le_two (by positivity)
          _ ≤ (2 : ℝ) ^ (1 + η / 2) * (‖Y_tc θ ω‖ ^ (1 + η / 2) + (1 + K_mom) ^ (1 + η / 2)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
    have hint_dom : Integrable (fun ω ↦ (2 : ℝ) ^ (1 + η / 2) *
        (‖Y_tc θ ω‖ ^ (1 + η / 2) + (1 + K_mom) ^ (1 + η / 2))) (P θ) :=
      ((hY_int_rpow θ).fun_add (integrable_const ((1 + K_mom) ^ (1 + η / 2)))).const_mul _
    have hasm : AEStronglyMeasurable (fun ω ↦ ‖Z_tc θ ω‖ ^ (1 + η / 2)) (P θ) :=
      ((Real.continuous_rpow_const hp_nn).comp continuous_norm).comp_aestronglyMeasurable
        ((hY_aem θ).sub aemeasurable_const).aestronglyMeasurable
    have hint_Z : Integrable (fun ω ↦ ‖Z_tc θ ω‖ ^ (1 + η / 2)) (P θ) :=
      hint_dom.mono' hasm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hdom ω)
    refine ⟨hint_Z, (integral_mono hint_Z hint_dom hdom).trans ?_⟩
    rw [integral_const_mul,
      integral_add (hY_int_rpow θ) (integrable_const ((1 + K_mom) ^ (1 + η / 2))),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [C_Z]
    have hmul : (2 : ℝ) ^ (1 + η / 2) * ((∫ ω, ‖Y_tc θ ω‖ ^ (1 + η / 2) ∂P θ) +
        (1 + K_mom) ^ (1 + η / 2)) ≤
        (2 : ℝ) ^ (1 + η / 2) * (K_clt + (1 + K_mom) ^ (1 + η / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [hY_mom_rpow θ]) (by positivity)
    linarith
  have hZ_map_m : ∀ θ, Measurable (fun p : H_X × H_Y ↦
      tcOuter (Φ (hsOuter p.1 p.2 - K_op θ)) (Φ (hsOuter p.1 p.2 - K_op θ)) -
        ∫ ω', Y_tc θ ω' ∂P θ) := fun θ ↦
    ((continuous_tcOuter_self.comp
      (Φ.continuous.comp (continuous_hsOuter.sub continuous_const))).sub
      continuous_const).measurable
  have hZ_indep : ∀ θ, iIndepFun (fun i ↦ Z_seq i θ) (P θ) := fun θ ↦
    (hindep_εξ θ).comp _ (fun _ ↦ hZ_map_m θ)
  have hZ_ident : ∀ i θ, IdentDistrib (Z_seq i θ) (Z_tc θ) (P θ) (P θ) := fun i θ ↦
    (hident_εξ i θ).comp (hZ_map_m θ)
  have hlln := prop17_uniform_banach_schauder_lln (traceClassSchauderBasis seqHSBasis) P
    hZ_mean (half_pos hη) hCZ_pos (fun θ ↦ (hZ_rpow θ).1) (fun θ ↦ (hZ_rpow θ).2)
    hZ_tight hZ_indep hZ_ident
  refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_)
    (B := fun n θ ω ↦ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z_seq i θ ω‖)
    ?_
  · have hiso : Φ_tc (((n : ℝ)⁻¹) •
        ∑ i : Fin n, (tcOuter (Wc_seq i θ ω) (Wc_seq i θ ω) - C_cent θ)) =
        ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z_seq i θ ω := by
      rw [map_smul, map_sum,
        Fin.sum_univ_eq_sum_range
          (fun i ↦ Φ_tc (tcOuter (Wc_seq i θ ω) (Wc_seq i θ ω) - C_cent θ))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub, tcConjByIsometry_tcOuter]
      dsimp only [Z_seq]; rw [hY_mean θ]
    rw [← Φ_tc.norm_map, hiso]
  · intro ε hε
    refine (hlln ε hε).congr fun n ↦ ?_
    congr 1; congr 1; funext θ
    congr 1; ext ω
    simp [sub_zero]

private theorem ghcm_empCov_termA_zero {Θ Ω H_X H_Y : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_seq : ℕ → Θ → Ω → H_X} {ξ_seq : ℕ → Θ → Ω → H_Y}
    {Δf : (n : ℕ) → Θ → Fin n → Ω → H_X} {Δg : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    {K_mom : ℝ} (hK_mom : 0 < K_mom)
    (hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ))
    (hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom)
    (hD_sq_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)‖ ^ 2)
      (fun _ _ ↦ 0)) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ ε_seq i θ ω + Δf n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ ξ_seq i θ ω + Δg n θ i ω
    let W_seq : ℕ → Θ → Ω → HSOp H_X H_Y := fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω)
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (tcOuter (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i)
          (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i) -
          tcOuter (W_seq i θ ω) (W_seq i θ ω)))
      (fun _ _ ↦ 0) := by
  intro ε_hat ξ_hat W_seq
  let D_seq : (n : ℕ) → Θ → Fin n → Ω → HSOp H_X H_Y := fun n θ i ω ↦
    hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
      hsOuter (ε_seq i θ ω) (Δg n θ i ω)
  let W_sq : ℕ → Θ → Ω → ℝ := fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W_seq i θ ω‖ ^ 2
  let D_sq : ℕ → Θ → Ω → ℝ := fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖D_seq n θ i ω‖ ^ 2
  have hWi_sq_int : ∀ i θ, Integrable (fun ω ↦ ‖W_seq i θ ω‖ ^ 2) (P θ) ∧
      ∫ ω, ‖W_seq i θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun i θ ↦ by
    have hid : IdentDistrib (W_seq i θ) (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) (P θ) (P θ) :=
      (hident_εξ i θ).comp continuous_hsOuter.measurable
    have hid_sq := hid.comp ((continuous_pow 2).comp continuous_norm).measurable
    have hi_base : Integrable (fun ω ↦ ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2) (P θ) :=
      (hW_lp2 θ).integrable_norm_pow (by norm_num)
    refine ⟨hid_sq.integrable_iff.2 hi_base, hid_sq.integral_eq.trans_le ?_⟩
    exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
  have hWsq_int : ∀ n θ, Integrable (W_sq n θ) (P θ) := fun n θ ↦
    (integrable_finsetSum Finset.univ fun (i : Fin n) _ ↦ (hWi_sq_int i.1 θ).1).const_mul
      ((n : ℝ)⁻¹)
  have hWsq_exp : ∀ n θ, ∫ ω, W_sq n θ ω ∂P θ ≤ 1 + K_mom := fun n θ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only [W_sq]
      simp only [Nat.cast_zero, inv_zero, zero_mul, integral_zero]
      positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      dsimp only [W_sq]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun (i : Fin n) _ ↦ (hWi_sq_int i.1 θ).1]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖W_seq i θ ω‖ ^ 2 ∂P θ
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 + K_mom) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hWi_sq_int i θ).2)
              (inv_nonneg.2 hn_pos.le)
        _ = 1 + K_mom := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
  have hsqrt_zero := uniform_prob_zero_sqrt_mul_bounded_l1 P (by positivity : 0 < 1 + K_mom)
    (fun _ _ _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun _ _ _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hWsq_int hWsq_exp hD_sq_zero
  have hbound_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ D_sq n θ ω + 2 * Real.sqrt (D_sq n θ ω * W_sq n θ ω))
      (fun _ _ ↦ 0) := by
    refine uniform_prob_zero_add P hD_sq_zero ?_
    refine uniform_prob_zero_of_norm_le P
      (B := fun n θ ω ↦ 2 * Real.sqrt (D_sq n θ ω * W_sq n θ ω))
      (fun _ _ _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) ?_
    have h2 := uniform_prob_zero_add P hsqrt_zero hsqrt_zero
    refine uniform_prob_zero_of_norm_le P
      (B := fun n θ ω ↦ Real.sqrt (D_sq n θ ω * W_sq n θ ω) +
        Real.sqrt (D_sq n θ ω * W_sq n θ ω))
      (fun _ _ _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl)
      h2
  refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_) hbound_zero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D_sq, W_sq]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hR_eq : ∀ i : Fin n, ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i =
        W_seq i θ ω + D_seq n θ i ω := fun i ↦ by
      dsimp only [ghcmResidualOuter, ε_hat, ξ_hat, W_seq, D_seq]
      rw [hsOuter_add_left, hsOuter_add_right, hsOuter_add_right,
        add_assoc (hsOuter (ε_seq i θ ω) (ξ_seq i θ ω)),
        add_comm (hsOuter (Δf n θ i ω) (ξ_seq i θ ω)) (hsOuter (Δf n θ i ω) (Δg n θ i ω)),
        add_comm (hsOuter (ε_seq i θ ω) (Δg n θ i ω))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn_pos)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
            (tcOuter (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i)
              (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i) -
              tcOuter (W_seq i θ ω) (W_seq i θ ω))‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (‖D_seq n θ i ω‖ ^ 2 +
            2 * (‖D_seq n θ i ω‖ * ‖W_seq i θ ω‖)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.2 hn_pos.le)
          rw [hR_eq i]
          exact norm_tcOuter_add_sub_self_le _ _
      _ ≤ D_sq n θ ω + 2 * Real.sqrt (D_sq n θ ω * W_sq n θ ω) := by
          rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          have hcs := finset_sum_mul_le_sqrt_sum_sq Finset.univ
            (fun i : Fin n ↦ ‖D_seq n θ i ω‖) (fun i : Fin n ↦ ‖W_seq i θ ω‖)
            (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
          have hmul_sq : (n : ℝ)⁻¹ * (2 * ∑ i : Fin n, ‖D_seq n θ i ω‖ * ‖W_seq i θ ω‖) ≤
              2 * Real.sqrt (D_sq n θ ω * W_sq n θ ω) := by
            have h1 : (n : ℝ)⁻¹ * Real.sqrt ((∑ i : Fin n, ‖D_seq n θ i ω‖ ^ 2) *
                (∑ i : Fin n, ‖W_seq i θ ω‖ ^ 2)) =
                Real.sqrt (D_sq n θ ω * W_sq n θ ω) := by
              rw [← Real.sqrt_sq (inv_nonneg.2 hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
              congr 1; dsimp only [D_sq, W_sq]; ring
            calc (n : ℝ)⁻¹ * (2 * ∑ i : Fin n, ‖D_seq n θ i ω‖ * ‖W_seq i θ ω‖)
                = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖D_seq n θ i ω‖ * ‖W_seq i θ ω‖) := by ring
              _ ≤ 2 * ((n : ℝ)⁻¹ * Real.sqrt ((∑ i : Fin n, ‖D_seq n θ i ω‖ ^ 2) *
                    (∑ i : Fin n, ‖W_seq i θ ω‖ ^ 2))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hn_pos.le)) zero_le_two
              _ = 2 * Real.sqrt (D_sq n θ ω * W_sq n θ ω) := by rw [h1]
          dsimp only [D_sq] at hmul_sq ⊢
          linarith

private lemma uniform_prob_zero_of_const_mul_abs_le {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (c : ℝ) {A : ℕ → Θ → Ω → ℝ} (hA : UniformlyConvergesInProb P A (fun _ _ ↦ 0))
    {F : ℕ → Θ → Ω → E} (hF : ∀ n θ ω, ‖F n θ ω‖ ≤ c * |A n θ ω|) :
    UniformlyConvergesInProb P F (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hA ⊢
  intro θ_seq ε hε
  let c' : ℝ := max c 1
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hA θ_seq (ε / c') (div_pos hε hc'_pos))
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  rw [div_le_iff₀ hc'_pos]
  calc ε ≤ ‖F n (θ_seq n) ω‖ := hω
    _ ≤ c * |A n (θ_seq n) ω| := hF n (θ_seq n) ω
    _ ≤ |A n (θ_seq n) ω| * c' := by
        nlinarith [abs_nonneg (A n (θ_seq n) ω), le_max_left c 1]

private theorem ghcm_empCov_wc_bar_zero {Θ Ω H_X H_Y : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_seq : ℕ → Θ → Ω → H_X} {ξ_seq : ℕ → Θ → Ω → H_Y}
    (hindep_εξ : ∀ θ, iIndepFun (fun i ω ↦ (ε_seq i θ ω, ξ_seq i θ ω)) (P θ))
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    {K_mom : ℝ} (hK_mom : 0 < K_mom)
    (hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ))
    (hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom)
    (hK_norm_le : ∀ θ, ‖ghcmExpCondCov (P θ) (ε θ) (ξ θ)‖ ≤ Real.sqrt (1 + K_mom)) :
    let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
    let Wc_seq : ℕ → Θ → Ω → HSOp H_X H_Y :=
      fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω) - K_op θ
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω)
      (fun _ _ ↦ 0) := by
  intro K_op Wc_seq
  let Wc : Θ → Ω → HSOp H_X H_Y := fun θ ω ↦ hsOuter (ε θ ω) (ξ θ ω) - K_op θ
  have hWc_mean : ∀ θ, ∫ ω, Wc θ ω ∂P θ = 0 := fun θ ↦ by
    have hWi := (hW_lp2 θ).integrable one_le_two
    rw [integral_sub hWi (integrable_const (K_op θ)), integral_const, probReal_univ, one_smul]
    simp [K_op, ghcmExpCondCov]
  let C_wc : ℝ := 2 * (1 + K_mom + (1 + K_mom)) + 1
  have hpow2 : ∀ x : ℝ, x ^ (1 + (1 : ℝ)) = x ^ 2 := fun x ↦ by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hWc_mom2 : ∀ θ, Integrable (fun ω ↦ ‖Wc θ ω‖ ^ (1 + (1 : ℝ))) (P θ) ∧
      ∫ ω, ‖Wc θ ω‖ ^ (1 + (1 : ℝ)) ∂P θ ≤ C_wc := fun θ ↦ by
    have hlp : MemLp (Wc θ) 2 (P θ) := (hW_lp2 θ).sub (memLp_const (K_op θ))
    have hi : Integrable (fun ω ↦ ‖Wc θ ω‖ ^ 2) (P θ) := hlp.integrable_norm_pow (by norm_num)
    have hi_r : Integrable (fun ω ↦ ‖Wc θ ω‖ ^ (1 + (1 : ℝ))) (P θ) :=
      hi.congr (Eventually.of_forall fun ω ↦ (hpow2 ‖Wc θ ω‖).symm)
    refine ⟨hi_r, ?_⟩
    have hle_pt : ∀ ω, ‖Wc θ ω‖ ^ (1 + (1 : ℝ)) ≤
        2 * (‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 + (1 + K_mom)) := fun ω ↦ by
      rw [hpow2 ‖Wc θ ω‖]
      have h1 : ‖Wc θ ω‖ ≤ ‖hsOuter (ε θ ω) (ξ θ ω)‖ + Real.sqrt (1 + K_mom) :=
        (norm_sub_le _ _).trans (by linarith [hK_norm_le θ])
      have h2 : (‖hsOuter (ε θ ω) (ξ θ ω)‖ + Real.sqrt (1 + K_mom)) ^ 2 ≤
          2 * (‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 + (Real.sqrt (1 + K_mom)) ^ 2) := by
        nlinarith [sq_nonneg (‖hsOuter (ε θ ω) (ξ θ ω)‖ - Real.sqrt (1 + K_mom))]
      rw [Real.sq_sqrt (by positivity)] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hdom_i : Integrable (fun ω ↦ 2 * (‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 + (1 + K_mom)))
        (P θ) :=
      (((hW_lp2 θ).integrable_norm_pow (by norm_num)).fun_add
        (integrable_const (1 + K_mom))).const_mul 2
    refine (integral_mono hi_r hdom_i hle_pt).trans ?_
    rw [integral_const_mul,
      integral_add ((hW_lp2 θ).integrable_norm_pow (by norm_num)) (integrable_const (1 + K_mom)),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hW2 : ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom :=
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
    dsimp only [C_wc]; linarith
  have hWc_ind : ∀ θ, iIndepFun (fun i ↦ Wc_seq i θ) (P θ) := fun θ ↦
    (hindep_εξ θ).comp (fun _ p ↦ hsOuter p.1 p.2 - K_op θ)
      (fun _ ↦ (continuous_hsOuter.sub continuous_const).measurable)
  have hWc_id : ∀ i θ, IdentDistrib (Wc_seq i θ) (Wc θ) (P θ) (P θ) := fun i θ ↦
    (hident_εξ i θ).comp (continuous_hsOuter.sub continuous_const).measurable
  have h16 := prop16_uniform_hilbert_lln P hWc_mean zero_lt_one (by positivity : 0 < C_wc)
    (fun θ ↦ (hWc_mom2 θ).1) (fun θ ↦ (hWc_mom2 θ).2) hWc_ind hWc_id
  intro ε hε
  refine (h16 ε hε).congr fun n ↦ ?_
  congr 1; congr 1; funext θ
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, sub_zero, Fin.sum_univ_eq_sum_range (fun i ↦ Wc_seq i θ x)]

private lemma ghcmMeanResidualOuter_eq_add {H_X H_Y : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    {n : ℕ} (hn_pos : (0 : ℝ) < n)
    (e : Fin n → H_X) (x : Fin n → H_Y) (df : Fin n → H_X) (dg : Fin n → H_Y)
    (K : HSOp H_X H_Y) :
    ghcmMeanResidualOuter (fun i ↦ e i + df i) (fun i ↦ x i + dg i) =
      K + (((n : ℝ)⁻¹) • ∑ i : Fin n, (hsOuter (e i) (x i) - K) +
        ((n : ℝ)⁻¹) • ∑ i : Fin n,
          (hsOuter (df i) (dg i) + hsOuter (df i) (x i) + hsOuter (e i) (dg i))) := by
  dsimp only [ghcmMeanResidualOuter, ghcmResidualOuter]
  have hconst : ∑ _i : Fin n, K = (n : ℝ) • K := sum_fin_const_smul n K
  rw [← smul_add, ← Finset.sum_add_distrib]
  have hsum : (∑ i : Fin n, hsOuter (e i + df i) (x i + dg i)) =
      (n : ℝ) • K + ∑ i : Fin n, ((hsOuter (e i) (x i) - K) +
        (hsOuter (df i) (dg i) + hsOuter (df i) (x i) + hsOuter (e i) (dg i))) := by
    rw [← hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsOuter_add_left, hsOuter_add_right, hsOuter_add_right]
    exact add_group_res_decomp (G := HSOp H_X H_Y) _ _ _ _ _
  rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]

private theorem uniform_prob_zero_norm {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Z : ℕ → Θ → Ω → E} (hZ : UniformlyConvergesInProb P Z (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P (fun n θ ω ↦ ‖Z n θ ω‖) (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hZ ⊢
  intro θ_seq ε hε
  refine (hZ θ_seq ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg (Z n (θ_seq n) ω))]

private theorem uniform_prob_zero_norm_sq {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Z : ℕ → Θ → Ω → E} (hZ : UniformlyConvergesInProb P Z (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P (fun n θ ω ↦ ‖Z n θ ω‖ ^ 2) (fun _ _ ↦ 0) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hZ ⊢
  intro θ_seq ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hZ θ_seq (Real.sqrt ε) (Real.sqrt_pos.2 hε))
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖Z n (θ_seq n) ω‖)] at hω ⊢
  exact (Real.sqrt_le_left (norm_nonneg (Z n (θ_seq n) ω))).2 hω

private theorem ghcm_empCov_termC_and_lin_zero {Θ Ω H_X H_Y : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {ε_seq : ℕ → Θ → Ω → H_X} {ξ_seq : ℕ → Θ → Ω → H_Y}
    {Δf : (n : ℕ) → Θ → Fin n → Ω → H_X} {Δg : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    {K_op : Θ → HSOp H_X H_Y}
    {K_mom : ℝ} (hK_mom : 0 < K_mom)
    (hK_norm_le : ∀ θ, ‖K_op θ‖ ≤ Real.sqrt (1 + K_mom))
    (hWc_bar_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, (hsOuter (ε_seq i θ ω) (ξ_seq i θ ω) - K_op θ))
      (fun _ _ ↦ 0))
    (hD_bar_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)))
      (fun _ _ ↦ 0)) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ ε_seq i θ ω + Δf n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ ξ_seq i θ ω + Δg n θ i ω
    let Wc_seq : ℕ → Θ → Ω → HSOp H_X H_Y :=
      fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω) - K_op θ
    UniformlyConvergesInProb P
      (fun n θ ω ↦ tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ) +
        tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω))
      (fun _ _ ↦ 0) ∧
    UniformlyConvergesInProb P
      (fun n θ ω ↦ tcOuter (K_op θ) (K_op θ) -
        tcOuter (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))
          (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω)))
      (fun _ _ ↦ 0) := by
  intro ε_hat ξ_hat Wc_seq
  let D_seq : (n : ℕ) → Θ → Fin n → Ω → HSOp H_X H_Y := fun n θ i ω ↦
    hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
      hsOuter (ε_seq i θ ω) (Δg n θ i ω)
  have hWc_norm_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω‖) (fun _ _ ↦ 0) :=
    uniform_prob_zero_norm P hWc_bar_zero
  have hTermB_lin : UniformlyConvergesInProb P
      (fun n θ ω ↦ tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ) +
        tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω))
      (fun _ _ ↦ 0) :=
    uniform_prob_zero_of_const_mul_abs_le P (2 * Real.sqrt (1 + K_mom)) hWc_norm_zero fun n θ ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      calc ‖tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ) +
              tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω)‖
          ≤ ‖tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ)‖ +
              ‖tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω)‖ := norm_add_le _ _
        _ = 2 * ‖K_op θ‖ * ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω‖ := by
            rw [norm_tcOuter, norm_tcOuter]; ring
        _ ≤ 2 * Real.sqrt (1 + K_mom) * ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hK_norm_le θ]) (norm_nonneg _)
  have hΔR_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω +
        ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω)
      (fun _ _ ↦ 0) :=
    uniform_prob_zero_add P hWc_bar_zero hD_bar_zero
  have hΔR_norm_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω +
        ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω‖)
      (fun _ _ ↦ 0) :=
    uniform_prob_zero_norm P hΔR_zero
  have hΔR_sq_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω +
        ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω‖ ^ 2)
      (fun _ _ ↦ 0) :=
    uniform_prob_zero_norm_sq P hΔR_zero
  refine ⟨hTermB_lin, ?_⟩
  let B_C : ℕ → Θ → Ω → ℝ := fun n θ ω ↦
    ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω + ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω‖ ^ 2 +
      (2 * Real.sqrt (1 + K_mom)) *
        ‖((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω + ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω‖
  have hBC_zero : UniformlyConvergesInProb P B_C (fun _ _ ↦ 0) :=
    uniform_prob_zero_add P hΔR_sq_zero
      (uniform_prob_zero_of_const_mul_abs_le P (2 * Real.sqrt (1 + K_mom)) hΔR_norm_zero
        fun _ _ _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)])
  rw [prop8_uniform_conv_prob_seq_iff] at hBC_zero ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η_p hη_p
  filter_upwards [eventually_ge_atTop 1,
    (Metric.tendsto_nhds.1 (hBC_zero θ_seq ε hε)) η_p hη_p] with n hn1 hnBC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnBC ⊢
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hnBC
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let θ := θ_seq n
  let ΔR := ((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω + ((n : ℝ)⁻¹) • ∑ i : Fin n, D_seq n θ i ω
  have hRbar_eq : ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) = K_op θ + ΔR :=
    ghcmMeanResidualOuter_eq_add hn_pos (fun i ↦ ε_seq i θ ω) (fun i ↦ ξ_seq i θ ω)
      (fun i ↦ Δf n θ i ω) (fun i ↦ Δg n θ i ω) (K_op θ)
  have h_alg : ∀ u k m : ℝ, 0 ≤ u → k ≤ m → u ^ 2 + 2 * (u * k) ≤ u ^ 2 + 2 * m * u :=
    fun u k m hu hkm ↦ by nlinarith
  have hle : ‖tcOuter (K_op θ) (K_op θ) -
      tcOuter (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))
        (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))‖ ≤ B_C n θ ω := by
    rw [hRbar_eq, norm_sub_rev]
    exact (norm_tcOuter_add_sub_self_le (K_op θ) ΔR).trans
      (h_alg ‖ΔR‖ ‖K_op θ‖ (Real.sqrt (1 + K_mom)) (norm_nonneg ΔR) (hK_norm_le θ))
  exact (hω.trans hle).trans (le_abs_self _)

/-- Trace-class empirical covariance consistency engine: if the residual perturbation averages
$\frac{1}{n} \sum_{i=1}^n D_{n, i}$ and $\frac{1}{n} \sum_{i=1}^n \lVert D_{n, i} \rVert^2$
converge uniformly in probability to $0$, then $\lVert \hat{\mathscr{C}} -
\mathscr{C}_\theta^{\mathrm{cent}} \rVert_{\mathrm{TR}} \overset{P}{\rightrightarrows} 0$. -/
theorem ghcm_empCov_trace_consistency {Θ Ω ι_X ι_Y H_X H_Y : Type*}
    [MeasurableSpace Ω]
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
    (hε_meas : ∀ θ, StronglyMeasurable (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable (ξ θ))
    (hindep_εξ : ∀ θ, iIndepFun (fun i ω ↦ (ε_seq i θ ω, ξ_seq i θ ω)) (P θ))
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    (hD_bar_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)))
      (fun _ _ ↦ 0))
    (hD_sq_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)‖ ^ 2)
      (fun _ _ ↦ 0))
    {η K_mom : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ ε_seq i θ ω + Δf n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ ξ_seq i θ ω + Δg n θ i ω
    let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) :=
      fun θ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ C_cent θ) := by
  intro ε_hat ξ_hat C_cent
  let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
  let W_seq : ℕ → Θ → Ω → HSOp H_X H_Y := fun i θ ω ↦ hsOuter (ε_seq i θ ω) (ξ_seq i θ ω)
  let Wc_seq : ℕ → Θ → Ω → HSOp H_X H_Y := fun i θ ω ↦ W_seq i θ ω - K_op θ
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
      (hint_mom θ)
  have hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
      ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
    have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
      (integrable_const (1 : ℝ)).fun_add (hint_mom θ)
    calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
        ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
          integral_mono h1 h2 fun ω ↦ by
            have hr := norm_sq_le_one_add_rpow (hsOuter (ε θ ω) (ξ θ ω)) (p := 2 + η) (by linarith)
            rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
      _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
          rw [integral_add (integrable_const (1 : ℝ)) (hint_mom θ), integral_const, probReal_univ,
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
      have h2 : ∫ ω, ‖hsOuter (ε θ ω) (ξ θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom :=
        (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
      dsimp only [m] at hnn h1; nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (K_op θ))]; exact Real.sqrt_le_sqrt hsq
  have hTermA := ghcm_empCov_termA_zero (Δf := Δf) (Δg := Δg) P hident_εξ hK_mom hW_lp2 hM2_bd
    hD_sq_zero
  have hTermB_cent := ghcm_empCov_termB_centered_zero P emb_X b_X emb_Y b_Y
    hε_meas hξ_meas hindep_εξ hident_εξ hη hK_mom hint_mom hmom_high hcond_iv
  have hWc_bar_zero := ghcm_empCov_wc_bar_zero P hindep_εξ hident_εξ hK_mom hW_lp2 hM2_bd
    hK_norm_le
  have ⟨hTermB_lin, hTermC_pos⟩ := ghcm_empCov_termC_and_lin_zero (Δf := Δf) (Δg := Δg) P
    hK_mom hK_norm_le hWc_bar_zero hD_bar_zero
  -- 4. Assemble `Ctilde - C_cent -> 0` and apply `ghcmEmpCov_decomp` for `n ≥ 2`
  let Ctilde : (n : ℕ) → Θ → Ω → TraceClassOp (HSOp H_X H_Y) := fun n θ ω ↦
    ((n : ℝ)⁻¹) • (∑ i : Fin n,
      tcOuter (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i)
        (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i)) -
      tcOuter (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))
        (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))
  have hCtilde_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ Ctilde n θ ω - C_cent θ) (fun _ _ ↦ 0) := by
    have hsum4 := uniform_prob_zero_add P
      (uniform_prob_zero_add P hTermA (uniform_prob_zero_add P hTermB_cent hTermB_lin))
      hTermC_pos
    rw [prop8_uniform_conv_prob_seq_iff] at hsum4 ⊢
    intro θ_seq ε hε
    rw [Metric.tendsto_nhds]
    intro η_p hη_p
    filter_upwards [eventually_ge_atTop 1,
      (Metric.tendsto_nhds.1 (hsum4 θ_seq ε hε)) η_p hη_p] with n hn1 hn4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn4 ⊢
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    let θ := θ_seq n
    have hid_pt : ∀ ω, Ctilde n θ ω - C_cent θ =
        ((((n : ℝ)⁻¹) • ∑ i : Fin n,
          (tcOuter (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i)
            (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i) -
            tcOuter (W_seq i θ ω) (W_seq i θ ω))) +
        ((((n : ℝ)⁻¹) • ∑ i : Fin n, (tcOuter (Wc_seq i θ ω) (Wc_seq i θ ω) - C_cent θ)) +
          (tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ) +
            tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω)))) +
        (tcOuter (K_op θ) (K_op θ) -
          tcOuter (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))
            (ghcmMeanResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω))) := fun ω ↦ by
      have hWi_exp : ∀ i : Fin n, tcOuter (W_seq i θ ω) (W_seq i θ ω) =
          tcOuter (Wc_seq i θ ω) (Wc_seq i θ ω) + tcOuter (Wc_seq i θ ω) (K_op θ) +
            tcOuter (K_op θ) (Wc_seq i θ ω) + tcOuter (K_op θ) (K_op θ) := fun i ↦ by
        have hw : W_seq i θ ω = Wc_seq i θ ω + K_op θ := by simp [Wc_seq]
        conv_lhs => rw [hw]
        rw [tcOuter_add_left, tcOuter_add_right, tcOuter_add_right, ← add_assoc]
      have hL : tcOuter (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) (K_op θ) =
          ((n : ℝ)⁻¹) • ∑ i : Fin n, tcOuter (Wc_seq i θ ω) (K_op θ) := by
        let φ : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM.flip (K_op θ)
        have h1 : φ (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) =
            ((n : ℝ)⁻¹) • ∑ i : Fin n, φ (Wc_seq i θ ω) := by
          rw [map_smul, map_sum]
        simpa only [φ, ContinuousLinearMap.flip_apply, tcOuterCLM_apply] using h1
      have hR : tcOuter (K_op θ) (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) =
          ((n : ℝ)⁻¹) • ∑ i : Fin n, tcOuter (K_op θ) (Wc_seq i θ ω) := by
        let ψ : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM (K_op θ)
        have h1 : ψ (((n : ℝ)⁻¹) • ∑ i : Fin n, Wc_seq i θ ω) =
            ((n : ℝ)⁻¹) • ∑ i : Fin n, ψ (Wc_seq i θ ω) := by
          rw [map_smul, map_sum]
        simpa only [ψ, tcOuterCLM_apply] using h1
      have hC_const : ((n : ℝ)⁻¹) • (∑ _i : Fin n, C_cent θ) = C_cent θ := by
        rw [sum_fin_const_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      have hK_const : ((n : ℝ)⁻¹) • (∑ _i : Fin n, tcOuter (K_op θ) (K_op θ)) =
          tcOuter (K_op θ) (K_op θ) := by
        rw [sum_fin_const_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      dsimp only [Ctilde]
      rw [hL, hR, Finset.sum_sub_distrib, Finset.sum_sub_distrib, smul_sub, smul_sub, hC_const]
      refine add_group_ctilde_decomp (G := TraceClassOp (HSOp H_X H_Y)) _ _ _ _ _ _ _ _ ?_
      simp_rw [hWi_exp, Finset.sum_add_distrib, smul_add, hK_const]
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn4
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢
    rwa [← hid_pt ω]
  rw [prop8_uniform_conv_prob_seq_iff] at hCtilde_zero ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η_p hη_p
  let N_det : ℕ := Nat.ceil (2 * (1 + K_mom) / ε) + 2
  filter_upwards [eventually_ge_atTop N_det,
    (Metric.tendsto_nhds.1 (hCtilde_zero θ_seq (ε / 4) (by positivity))) η_p hη_p] with n hnN hnCt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnCt ⊢
  have hn2 : 2 ≤ n := by omega
  let θ := θ_seq n
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hrat_le : ((n : ℝ) - 1)⁻¹ * (n : ℝ) ≤ 2 := by
    rw [inv_mul_le_iff₀ hn1_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hdet_lt : ‖(((n : ℝ) - 1)⁻¹) • C_cent θ‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn1_pos)]
    have hC_bd : ‖C_cent θ‖ ≤ 1 + K_mom :=
      (norm_ghcmCenteredPopCov_le (hW_lp2 θ)).trans (hM2_bd θ)
    have hn_gt : 2 * (1 + K_mom) / ε < (n : ℝ) - 1 := by
      have h1 : 2 * (1 + K_mom) / ε ≤ (Nat.ceil (2 * (1 + K_mom) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (N_det : ℝ) ≤ n := by exact_mod_cast hnN
      dsimp only [N_det] at h2; push_cast at h2; linarith
    have hdiv : (1 + K_mom) / ((n : ℝ) - 1) < ε / 2 := by
      rw [div_lt_iff₀ hn1_pos]
      have hmul := (div_lt_iff₀ hε).1 hn_gt
      linarith
    calc ((n : ℝ) - 1)⁻¹ * ‖C_cent θ‖
        ≤ (1 + K_mom) / ((n : ℝ) - 1) := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hC_bd (inv_nonneg.2 hn1_pos.le)
      _ < ε / 2 := hdiv
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hnCt
  simp only [mem_ofPred_eq, sub_zero] at hω ⊢
  by_contra hlt; push Not at hlt
  have hdec := ghcmEmpCov_decomp hn2 (ε_hat n θ · ω) (ξ_hat n θ · ω) (C_cent θ)
  have htri : ‖ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω) - C_cent θ‖ ≤
      (((n : ℝ) - 1)⁻¹ * (n : ℝ)) * ‖Ctilde n θ ω - C_cent θ‖ +
        ‖(((n : ℝ) - 1)⁻¹) • C_cent θ‖ := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (((n : ℝ) - 1)⁻¹ * (n : ℝ)) * ‖Ctilde n θ ω - C_cent θ‖ < 2 * (ε / 4) := by
    nlinarith [norm_nonneg (Ctilde n θ ω - C_cent θ)]
  linarith

/-- **Unified Master Conditioning Theorem for GHCM (`article.tex:3056–3171, 3253–3270`)**:
given i.i.d. outer-product residuals $(\varepsilon_{i, \theta}, \xi_{i, \theta})_{i \in \mathbb{N}}$
and $\sigma$-algebras $\mathcal{F}_{n, \theta}^f, \mathcal{F}_{n, \theta}^g$ under which
$\Delta_{n, i}^f = f_\theta(Z_i) - \hat{f}^{(n)}(Z_i)$ is $\mathcal{F}_{n, \theta}^f$-measurable
with conditional orthogonality/variance for $\xi$ and $\Delta_{n, i}^g = g_\theta(Z_i) -
\hat{g}^{(n)}(Z_i)$ is $\mathcal{F}_{n, \theta}^g$-measurable with conditional
orthogonality/variance for $\varepsilon$, the rate conditions $n M_n^f M_n^g
\overset{P}{\rightrightarrows} 0$ and $\tilde{M}_n^f, \tilde{M}_n^g \overset{P}{\rightrightarrows}
0$ together with Conditions (iii)–(iv) yield:
1. $\frac{1}{\sqrt{n}} \sum_{i=1}^n (\mathscr{R}_i - \mathscr{K}_\theta)
   \overset{\mathcal{D}}{\rightrightarrows} \mathcal{N}(0, \mathscr{C}_\theta^{\mathrm{cent}})$, and
2. $\lVert \hat{\mathscr{C}} - \mathscr{C}_\theta^{\mathrm{cent}} \rVert_{\mathrm{TR}}
   \overset{P}{\rightrightarrows} 0$. -/
theorem ghcm_general_asymptotic_normality_and_cov {Θ Ω ι_X ι_Y H_X H_Y : Type*}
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
    {wf wg : (n : ℕ) → Θ → Fin n → Ω → ℝ}
    {mFf mFg : ℕ → Θ → MeasurableSpace Ω}
    (hmFf : ∀ n θ, mFf n θ ≤ m₀) (hmFg : ∀ n θ, mFg n θ ≤ m₀)
    (hε_meas : ∀ θ, StronglyMeasurable[m₀] (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable[m₀] (ξ θ))
    (hε_seq_meas : ∀ i θ, StronglyMeasurable[m₀] (ε_seq i θ))
    (hξ_seq_meas : ∀ i θ, StronglyMeasurable[m₀] (ξ_seq i θ))
    (hε_lp2 : ∀ θ, MemLp (ε θ) 2 (P θ))
    (hξ_lp2 : ∀ θ, MemLp (ξ θ) 2 (P θ))
    (hindep_εξ : ∀ θ, iIndepFun (fun i ω ↦ (ε_seq i θ ω, ξ_seq i θ ω)) (P θ))
    (hident_εξ : ∀ i θ, IdentDistrib (fun ω ↦ (ε_seq i θ ω, ξ_seq i θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ))
    (hΔf_meas : ∀ n θ i, StronglyMeasurable[mFf n θ] (Δf n θ i))
    (hΔg_meas : ∀ n θ i, StronglyMeasurable[mFg n θ] (Δg n θ i))
    (hwf_meas : ∀ n θ i, StronglyMeasurable[mFf n θ] (wf n θ i))
    (hwg_meas : ∀ n θ i, StronglyMeasurable[mFg n θ] (wg n θ i))
    (hξ_orth : ∀ n θ (i j : Fin n), i ≠ j →
      (P θ)[fun ω ↦ ⟪ξ_seq i θ ω, ξ_seq j θ ω⟫_ℝ | mFf n θ] =ᵐ[P θ] 0)
    (hξ_var : ∀ n θ (i : Fin n),
      (P θ)[fun ω ↦ ‖ξ_seq i θ ω‖ ^ 2 | mFf n θ] =ᵐ[P θ] wf n θ i)
    (hε_orth : ∀ n θ (i j : Fin n), i ≠ j →
      (P θ)[fun ω ↦ ⟪ε_seq i θ ω, ε_seq j θ ω⟫_ℝ | mFg n θ] =ᵐ[P θ] 0)
    (hε_var : ∀ n θ (i : Fin n),
      (P θ)[fun ω ↦ ‖ε_seq i θ ω‖ ^ 2 | mFg n θ] =ᵐ[P θ] wg n θ i)
    (hcond_i : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2))
      (fun _ _ ↦ 0))
    (hcond_ii_f : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2 * wf n θ i ω)
      (fun _ _ ↦ 0))
    (hcond_ii_g : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2 * wg n θ i ω)
      (fun _ _ ↦ 0))
    {η K_mom : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom)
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
        (hilbertGaussian 0 (C_cent θ).op))) atTop (𝓝 0) ∧
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ C_cent θ) := by
  intro ε_hat ξ_hat K_op C_cent
  have hε_seq_lp2 : ∀ (n : ℕ) θ (i : Fin n), MemLp (ε_seq i θ) 2 (P θ) := fun _ θ i ↦
    ((hident_εξ i θ).comp measurable_fst).memLp_iff.2 (hε_lp2 θ)
  have hξ_seq_lp2 : ∀ (n : ℕ) θ (i : Fin n), MemLp (ξ_seq i θ) 2 (P θ) := fun _ θ i ↦
    ((hident_εξ i θ).comp measurable_snd).memLp_iff.2 (hξ_lp2 θ)
  -- Cross-term `b_n` (`Δf ⊗ ξ`)
  have ⟨hb_op, hb_sq⟩ := ghcm_crossTerm_unif_prob_zero P hmFf hΔf_meas
    (fun _ θ i ↦ hξ_seq_meas i θ) hξ_seq_lp2 hwf_meas hξ_orth hξ_var hcond_ii_f
  -- Cross-term `c_n` (`ε ⊗ Δg`) via transpose isometry `(x ⊗ y) ↦ (y ⊗ x)`
  have ⟨hc_op_flip, hc_sq⟩ := ghcm_crossTerm_unif_prob_zero P hmFg hΔg_meas
    (fun _ θ i ↦ hε_seq_meas i θ) hε_seq_lp2 hwg_meas hε_orth hε_var hcond_ii_g
  have hc_op : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (ε_seq i θ ω) (Δg n θ i ω))
      (fun _ _ ↦ 0) := by
    refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_)
      (B := fun n θ ω ↦ ‖((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, hsOuter (Δg n θ i ω) (ε_seq i θ ω)‖) ?_
    · have hsq : ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (ε_seq i θ ω) (Δg n θ i ω)‖ ^ 2 =
          ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δg n θ i ω) (ε_seq i θ ω)‖ ^ 2 := by
        simp only [norm_smul, mul_pow, lemma9_hilbert_sum_norm_sq, inner_hsOuter]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      nlinarith [norm_nonneg (((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, hsOuter (ε_seq i θ ω) (Δg n θ i ω)),
        norm_nonneg (((Real.sqrt (n : ℝ))⁻¹) •
          ∑ i : Fin n, hsOuter (Δg n θ i ω) (ε_seq i θ ω))]
    · intro ε_p hε_p
      refine (hc_op_flip ε_p hε_p).congr fun n ↦ ?_
      congr 1; congr 1; funext θ
      congr 1; ext ω; simp [sub_zero]
  -- Product-rate term `a_n` (`Δf ⊗ Δg`)
  have ha_op : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δf n θ i ω) (Δg n θ i ω))
      (fun _ _ ↦ 0) := by
    have hsqrt_i : UniformlyConvergesInProb P
        (fun n θ ω ↦ Real.sqrt ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2)))
        (fun _ _ ↦ 0) := by
      rw [prop8_uniform_conv_prob_seq_iff] at hcond_i ⊢
      intro θ_seq ε_p hε_p
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        (hcond_i θ_seq (ε_p ^ 2) (sq_pos_of_pos hε_p))
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        at hω ⊢
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n (θ_seq n) i ω‖ ^ 2) := by
        positivity
      rw [abs_of_nonneg hnn]
      have h1 := pow_le_pow_left₀ hε_p.le hω 2
      rwa [Real.sq_sqrt hnn] at h1
    refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_) hsqrt_i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hn_pos))]
      have h1 : ‖∑ i : Fin n, hsOuter (Δf n θ i ω) (Δg n θ i ω)‖ ≤
          Real.sqrt ((∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) * (∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2)) := by
        refine (norm_sum_le _ _).trans ?_
        simp_rw [norm_hsOuter]
        exact finset_sum_mul_le_sqrt_sum_sq Finset.univ _ _
          (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      calc (Real.sqrt (n : ℝ))⁻¹ * ‖∑ i : Fin n, hsOuter (Δf n θ i ω) (Δg n θ i ω)‖
          ≤ (Real.sqrt (n : ℝ))⁻¹ *
              Real.sqrt ((∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) * (∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.sqrt ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2)) := by
            rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hn_pos.le)]
            congr 1; field_simp [hn_pos.ne']
  have ha_sq : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2 * ‖Δg n θ i ω‖ ^ 2)
      (fun _ _ ↦ 0) := by
    refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_) hcond_i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hprod : (∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2 * ‖Δg n θ i ω‖ ^ 2) ≤
          (∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) * (∑ j : Fin n, ‖Δg n θ j ω‖ ^ 2) := by
        rw [Finset.sum_mul_sum]
        have hdiag : (∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2 * ‖Δg n θ i ω‖ ^ 2) =
            ∑ p ∈ Finset.univ.image (fun i : Fin n ↦ (i, i)),
              ‖Δf n θ p.1 ω‖ ^ 2 * ‖Δg n θ p.2 ω‖ ^ 2 :=
          (Finset.sum_image
            (f := fun p : Fin n × Fin n ↦ ‖Δf n θ p.1 ω‖ ^ 2 * ‖Δg n θ p.2 ω‖ ^ 2)
            fun _ _ _ _ h ↦ (Prod.mk.inj h).1).symm
        rw [hdiag, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2 * ‖Δg n θ i ω‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) * (∑ j : Fin n, ‖Δg n θ j ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hn_pos.le)
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n θ i ω‖ ^ 2) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n θ i ω‖ ^ 2) := by
            field_simp [hn_pos.ne']
  have hrem_op_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)))
      (fun _ _ ↦ 0) := by
    have h1 := uniform_prob_zero_add P (uniform_prob_zero_add P ha_op hb_op) hc_op
    refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_)
      (B := fun n θ ω ↦ ‖(((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δf n θ i ω) (Δg n θ i ω) +
        ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (Δf n θ i ω) (ξ_seq i θ ω)) +
        ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, hsOuter (ε_seq i θ ω) (Δg n θ i ω)‖) ?_
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, smul_add, smul_add]
    · intro ε_p hε_p
      refine (h1 ε_p hε_p).congr fun n ↦ ?_
      congr 1; congr 1; funext θ
      congr 1; ext ω; simp [sub_zero]
  have hD_bar_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)))
      (fun _ _ ↦ 0) := by
    refine uniform_prob_zero_of_norm_le P (fun n θ ω ↦ ?_)
      (B := fun n θ ω ↦ ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n,
        (hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω))‖) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    · intro ε_p hε_p
      refine (hrem_op_zero ε_p hε_p).congr fun n ↦ ?_
      congr 1; congr 1; funext θ
      congr 1; ext ω; simp [sub_zero]
  have hD_sq_zero : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖hsOuter (Δf n θ i ω) (Δg n θ i ω) + hsOuter (Δf n θ i ω) (ξ_seq i θ ω) +
          hsOuter (ε_seq i θ ω) (Δg n θ i ω)‖ ^ 2)
      (fun _ _ ↦ 0) := by
    have hsum3 := uniform_prob_zero_add P (uniform_prob_zero_add P ha_sq hb_sq) hc_sq
    rw [prop8_uniform_conv_prob_seq_iff] at hsum3 ⊢
    intro θ_seq ε_p hε_p
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hsum3 θ_seq (ε_p / 3) (by positivity))
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have hle : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖hsOuter (Δf n (θ_seq n) i ω) (Δg n (θ_seq n) i ω) +
          hsOuter (Δf n (θ_seq n) i ω) (ξ_seq i (θ_seq n) ω) +
          hsOuter (ε_seq i (θ_seq n) ω) (Δg n (θ_seq n) i ω)‖ ^ 2 ≤
        3 * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2) := by
      have hsum_le : (∑ i : Fin n,
          ‖hsOuter (Δf n (θ_seq n) i ω) (Δg n (θ_seq n) i ω) +
            hsOuter (Δf n (θ_seq n) i ω) (ξ_seq i (θ_seq n) ω) +
            hsOuter (ε_seq i (θ_seq n) ω) (Δg n (θ_seq n) i ω)‖ ^ 2) ≤
          ∑ i : Fin n, 3 * (‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
            ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2 +
            ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htri : ‖hsOuter (Δf n (θ_seq n) i ω) (Δg n (θ_seq n) i ω) +
            hsOuter (Δf n (θ_seq n) i ω) (ξ_seq i (θ_seq n) ω) +
            hsOuter (ε_seq i (θ_seq n) ω) (Δg n (θ_seq n) i ω)‖ ≤
            ‖Δf n (θ_seq n) i ω‖ * ‖Δg n (θ_seq n) i ω‖ +
              ‖Δf n (θ_seq n) i ω‖ * ‖ξ_seq i (θ_seq n) ω‖ +
              ‖ε_seq i (θ_seq n) ω‖ * ‖Δg n (θ_seq n) i ω‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · simp only [norm_hsOuter]; exact le_rfl
          · simp only [norm_hsOuter]; exact le_rfl
        have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
        calc ‖hsOuter (Δf n (θ_seq n) i ω) (Δg n (θ_seq n) i ω) +
                hsOuter (Δf n (θ_seq n) i ω) (ξ_seq i (θ_seq n) ω) +
                hsOuter (ε_seq i (θ_seq n) ω) (Δg n (θ_seq n) i ω)‖ ^ 2
            ≤ (‖Δf n (θ_seq n) i ω‖ * ‖Δg n (θ_seq n) i ω‖ +
                ‖Δf n (θ_seq n) i ω‖ * ‖ξ_seq i (θ_seq n) ω‖ +
                ‖ε_seq i (θ_seq n) ω‖ * ‖Δg n (θ_seq n) i ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 3 * ((‖Δf n (θ_seq n) i ω‖ * ‖Δg n (θ_seq n) i ω‖) ^ 2 +
                (‖Δf n (θ_seq n) i ω‖ * ‖ξ_seq i (θ_seq n) ω‖) ^ 2 +
                (‖ε_seq i (θ_seq n) ω‖ * ‖Δg n (θ_seq n) i ω‖) ^ 2) := h3sq _ _ _
          _ = 3 * (‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
                ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2 +
                ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2) := by ring
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖hsOuter (Δf n (θ_seq n) i ω) (Δg n (θ_seq n) i ω) +
                hsOuter (Δf n (θ_seq n) i ω) (ξ_seq i (θ_seq n) ω) +
                hsOuter (ε_seq i (θ_seq n) ω) (Δg n (θ_seq n) i ω)‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 3 *
              (‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
                ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2 +
                ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg n))
        _ = 3 * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
              (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2) +
              (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    rw [abs_of_nonneg (by positivity)] at hω
    have hsum_nn : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖Δg n (θ_seq n) i ω‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δf n (θ_seq n) i ω‖ ^ 2 * ‖ξ_seq i (θ_seq n) ω‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg n (θ_seq n) i ω‖ ^ 2 * ‖ε_seq i (θ_seq n) ω‖ ^ 2 := by
      positivity
    rw [abs_of_nonneg hsum_nn]
    linarith
  exact ⟨ghcm_opStat_asymptotic_normality P emb_X b_X emb_Y b_Y hmFf hmFg hε_meas hξ_meas
      hε_seq_meas hξ_seq_meas hindep_εξ hident_εξ hΔf_meas hΔg_meas hrem_op_zero hη hK_mom
      hint_mom hmom_high hcond_iv,
    ghcm_empCov_trace_consistency P emb_X b_X emb_Y b_Y hε_meas hξ_meas hindep_εξ hident_εξ
      hD_bar_zero hD_sq_zero hη hK_mom hint_mom hmom_high hcond_iv⟩

end Papers.arxiv_2101_07108
