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

public import Papers.arxiv_2101_07108.GHCMAsymptoticNormality
public import Papers.arxiv_2101_07108.GHCMQuantileContinuity

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.NormSqCdf
import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# GHCM Uniform Asymptotic Level (§4.1, §C.2.4: Equations 14–15, Theorem 3)

Formalization of **Equations (14)–(15)** (`eq:degen`, `eq:level`) and **Theorem 3
(`thm:level of test`, `article.tex:769–777, 3173–3248`)**, establishing uniform asymptotic Type I
error control of the GHCM test over non-degenerate null classes $\tilde{\mathcal{P}}_0 \subseteq
\mathcal{P}_0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Eigenvalue Lower Bound, Gaussian Norm-Squared Tail Identity, and Uniform Absolute
    Continuity (`article.tex:771–773, 3221–3226`) -/

section GaussianNormUniformAbsCont

private lemma exists_eigenvector_ge_half_opNorm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive)
    {c_op : ℝ} (hc_pos : 0 < c_op) (hc : c_op ≤ ‖C.op‖) :
    ∃ (e : H) (lam : ℝ), ‖e‖ = 1 ∧ c_op / 2 ≤ lam ∧ C.op e = lam • e := by
  have hC_comp : IsCompactOperator C.op :=
    C.op.isCompactOperator_of_nuclearENorm_ne_top C.nuclearENorm_lt_top.ne
  obtain ⟨s, b, lam, hb_coe, hb_eig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hC_comp hC_pos.isSymmetric
  have hC_apply : ∀ i : s, C.op (b i) = lam i • b i :=
    fun i ↦ congrFun hb_coe i ▸ (hb_eig i).apply_eq_smul
  have hlam_nn : ∀ i : s, 0 ≤ lam i := fun i ↦ by
    have h1 := hC_pos.inner_nonneg_left (b i)
    rw [hC_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  have hex : ∃ i : s, c_op / 2 ≤ lam i := by
    by_contra hno
    push Not at hno
    have hbound : ‖C.op‖ ≤ c_op / 2 := by
      refine opNorm_le_bound C.op (by positivity) fun x ↦ ?_
      have hCx_sum : HasSum (fun i : s ↦ ⟪b i, C.op x⟫_ℝ ^ 2) (‖C.op x‖ ^ 2) := by
        simpa only [real_inner_comm (C.op x) (b _), ← sq, real_inner_self_eq_norm_sq] using
          b.hasSum_inner_mul_inner (C.op x) (C.op x)
      have hx_sum : HasSum (fun i : s ↦ (c_op / 2) ^ 2 * ⟪b i, x⟫_ℝ ^ 2)
          ((c_op / 2) ^ 2 * ‖x‖ ^ 2) := by
        have h0 : HasSum (fun i : s ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
          simpa only [real_inner_comm x (b _), ← sq, real_inner_self_eq_norm_sq] using
            b.hasSum_inner_mul_inner x x
        exact h0.mul_left ((c_op / 2) ^ 2)
      have hsq_le : ‖C.op x‖ ^ 2 ≤ ((c_op / 2) * ‖x‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun i ↦ ?_) hCx_sum hx_sum
        have hsym : ⟪b i, C.op x⟫_ℝ = lam i * ⟪b i, x⟫_ℝ := by
          have hs : ⟪C.op (b i), x⟫_ℝ = ⟪b i, C.op x⟫_ℝ := hC_pos.isSymmetric (b i) x
          rw [← hs, hC_apply i, inner_smul_left, RCLike.conj_to_real]
        rw [hsym, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (hlam_nn i) (hno i).le 2
      have hrhs_nn : 0 ≤ (c_op / 2) * ‖x‖ := by positivity
      rw [← Real.sqrt_sq (norm_nonneg (C.op x)), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact ⟨b i₀, lam i₀, b.orthonormal.1 i₀, hi₀, hC_apply i₀⟩

private lemma exists_gaussian_split_ge_half_opNorm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive)
    {c_op : ℝ} (hc_pos : 0 < c_op) (hc : c_op ≤ ‖C.op‖) :
    ∃ (lam : ℝ) (L₀ : H →L[ℝ] ℝ) (R : H →L[ℝ] H), c_op / 2 ≤ lam ∧
      IndepFun L₀ R (hilbertGaussian (0 : H) C.op) ∧
      (hilbertGaussian (0 : H) C.op).map (fun z : H ↦ (L₀ z) ^ 2) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ lam * x ^ 2) ∧
      ∀ z : H, ‖z‖ ^ 2 = (L₀ z) ^ 2 + ‖R z‖ ^ 2 := by
  obtain ⟨e, lam, he, hlam, heig⟩ := exists_eigenvector_ge_half_opNorm hC_pos hc_pos hc
  have hlam_pos : 0 < lam := lt_of_lt_of_le (half_pos hc_pos) hlam
  let v : ℝ≥0 := ⟨lam, hlam_pos.le⟩
  let μ : Measure H := hilbertGaussian (0 : H) C.op
  let L₀ : H →L[ℝ] ℝ := innerSL ℝ e
  let R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - L₀.smulRight e
  have hpair : HasGaussianLaw (fun z : H ↦ (L₀ z, R z)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (L₀.prod R)
  have hindep : IndepFun L₀ R μ := by
    refine hpair.indepFun_of_covariance_inner fun u y ↦ ?_
    let w : H := y - ⟪y, e⟫_ℝ • e
    have hew : ⟪e, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
      rw [real_inner_comm y e, sub_self]
    have hyR (z : H) : ⟪y, R z⟫_ℝ = ⟪w, z⟫_ℝ := by
      simp only [R, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        L₀, innerSL_apply_apply, w, inner_sub_right, inner_sub_left, real_inner_smul_right,
        real_inner_smul_left]
      rw [real_inner_comm z e]; ring
    have huL (z : H) : ⟪u, L₀ z⟫_ℝ = u * ⟪e, z⟫_ℝ := by simp [L₀, mul_comm]
    simp_rw [huL, hyR]
    rw [covariance_const_mul_left,
      ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ)),
      ← inner_centeredCovarianceOperator,
      centeredCovarianceOperator_hilbertGaussian 0 hC_pos C.mem_traceClass, heig,
      real_inner_smul_left, hew, mul_zero, mul_zero]
  have hL₀_law : μ.map L₀ = gaussianReal 0 v := by
    have hmean : μ[L₀] = 0 := by
      rw [L₀.integral_comp_id_comm IsGaussian.integrable_id, integral_hilbertGaussian, map_zero]
    have hvar : (Var[L₀; μ]).toNNReal = v := by
      apply NNReal.coe_injective
      have hcov_eq : Var[L₀; μ] = lam := by
        have hmem_e : MemLp (fun z : H ↦ ⟪e, z⟫_ℝ) 2 μ := by
          simpa using (innerSL ℝ e).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
        change Var[fun z : H ↦ ⟪e, z⟫_ℝ; μ] = lam
        rw [← covariance_self hmem_e.aemeasurable,
          ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ)),
          ← inner_centeredCovarianceOperator,
          centeredCovarianceOperator_hilbertGaussian 0 hC_pos C.mem_traceClass, heig,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      change (Var[L₀; μ]).toNNReal = (v : ℝ)
      rw [hcov_eq, Real.coe_toNNReal lam hlam_pos.le]; rfl
    rw [IsGaussian.map_eq_gaussianReal L₀, hmean, hvar]
  have hsq_law : μ.map (fun z : H ↦ (L₀ z) ^ 2) =
      (gaussianReal 0 1).map (fun x : ℝ ↦ lam * x ^ 2) := by
    have hscale : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt lam * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul (Real.sqrt lam), mul_zero]
      congr 1
      apply NNReal.coe_injective
      change Real.sqrt lam ^ 2 * (1 : ℝ) = lam
      rw [mul_one, Real.sq_sqrt hlam_pos.le]
    have h1 : μ.map (fun z : H ↦ (L₀ z) ^ 2) = (μ.map L₀).map (fun u : ℝ ↦ u ^ 2) :=
      (Measure.map_map (continuous_pow 2).measurable L₀.measurable).symm
    have hm_mul : Measurable (fun x : ℝ ↦ Real.sqrt lam * x) :=
      measurable_const.mul measurable_id
    rw [h1, hL₀_law, ← hscale, Measure.map_map (continuous_pow 2).measurable hm_mul]
    congr 1; ext x
    change (Real.sqrt lam * x) ^ 2 = lam * x ^ 2
    rw [mul_pow, Real.sq_sqrt hlam_pos.le]
  have hnorm (z : H) : ‖z‖ ^ 2 = (L₀ z) ^ 2 + ‖R z‖ ^ 2 := by
    have he_R : ⟪e, R z⟫_ℝ = 0 := by
      simp only [R, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        L₀, innerSL_apply_apply, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
    have horth : ⟪L₀ z • e, R z⟫_ℝ = 0 := by rw [real_inner_smul_left, he_R, mul_zero]
    have hpyth := @norm_add_sq_real H _ _ (L₀ z • e) (R z)
    rw [show L₀ z • e + R z = z by simp [L₀, R], horth, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs] at hpyth
    linarith
  exact ⟨lam, L₀, R, hlam, hindep, hsq_law, hnorm⟩

theorem integral_norm_sq_hilbertGaussian_le_trace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive) :
    ∫ z : H, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : H) C.op) ≤ ‖C‖ := by
  obtain ⟨ι, emb, ⟨b⟩⟩ := exists_hilbertBasis_embedding_nat H
  let Φ : H →ₗᵢ[ℝ] SeqL2 := embedToSeqL2 emb b
  let C' : TraceClassOp SeqL2 := tcConjByIsometry Φ C
  have hC'_pos : C'.op.IsPositive := by
    rw [tcConjByIsometry_op]
    exact hC_pos.conj_adjoint Φ.toContinuousLinearMap
  have hlaw_eq : hilbertGaussianNormSqLaw C.op = hilbertGaussianNormSqLaw C'.op :=
    (hilbertGaussianNormSqLaw_tcConjByIsometry Φ hC_pos).symm
  have hid_eq : ∫ z : H, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : H) C.op) =
      ∫ z : SeqL2, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : SeqL2) C'.op) := by
    have h1 : ∫ z : H, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : H) C.op) =
        ∫ u : ℝ, u ∂(hilbertGaussianNormSqLaw C.op) :=
      (integral_map (((continuous_pow 2).comp continuous_norm).aemeasurable)
        continuous_id.aestronglyMeasurable).symm
    have h2 : ∫ z : SeqL2, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : SeqL2) C'.op) =
        ∫ u : ℝ, u ∂(hilbertGaussianNormSqLaw C'.op) :=
      (integral_map (((continuous_pow 2).comp continuous_norm).aemeasurable)
        continuous_id.aestronglyMeasurable).symm
    rw [h1, h2, hlaw_eq]
  rw [hid_eq]
  let μ' := hilbertGaussian (0 : SeqL2) C'.op
  have hμ'_lp : MemLp (id : SeqL2 → SeqL2) 2 μ' := IsGaussian.memLp_two_id (μ := μ')
  have hrem0 := integral_norm_sub_headProj_sq_eq hμ'_lp
    (integral_hilbertGaussian (0 : SeqL2) C'.op) seqL2Basis 0
  have hP0 : ∀ x : SeqL2,
      basisHeadIncl seqL2Basis 0 (basisHeadProj seqL2Basis 0 x) = 0 := fun x ↦ by
    simp [basisHeadIncl_apply]
  have hcov_μ' : covOp μ' (id : SeqL2 → SeqL2) = C'.op := by
    rw [covOp_eq_centeredCovarianceOperator hμ'_lp, Measure.map_id,
      centeredCovarianceOperator_hilbertGaussian 0 hC'_pos C'.mem_traceClass]
  simp_rw [hP0, sub_zero, id_eq] at hrem0
  rw [hrem0, hcov_μ']
  simp_rw [zero_add]
  have hsum_norm := summable_norm_inner_apply_of_mem_traceClass C'.mem_traceClass seqL2Basis
  have hsum_diag : Summable (fun k : ℕ ↦ ⟪C'.op (seqL2Basis k), seqL2Basis k⟫_ℝ) :=
    Summable.of_nonneg_of_le
      (fun k ↦ hC'_pos.inner_nonneg_left (seqL2Basis k))
      (fun k ↦ by rw [real_inner_comm]; exact le_abs_self _) hsum_norm
  calc (∑' k : ℕ, ⟪C'.op (seqL2Basis k), seqL2Basis k⟫_ℝ)
      ≤ ∑' k : ℕ, ‖⟪seqL2Basis k, C'.op (seqL2Basis k)⟫_ℝ‖ :=
        hsum_diag.tsum_le_tsum
          (fun k ↦ by rw [real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _) hsum_norm
    _ ≤ C'.op.nuclearENorm.toReal :=
        tsum_norm_inner_apply_le_nuclearENorm C'.mem_traceClass seqL2Basis
    _ = ‖C'‖ := C'.norm_eq_nuclearENorm.symm
    _ = ‖C‖ := (tcConjByIsometry Φ).norm_map C

private lemma hilbertGaussian_norm_sq_and_norm_uac {Θ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (C : Θ → TraceClassOp H) (hC_pos : ∀ θ, (C θ).op.IsPositive)
    {c_op M : ℝ} (hc_pos : 0 < c_op) (hc_op : ∀ θ, c_op ≤ ‖(C θ).op‖)
    (hM_pos : 0 < M) (hC_bd : ∀ θ, ‖C θ‖ ≤ M) :
    let P_G : Θ → Measure H := fun θ ↦ hilbertGaussian (0 : H) (C θ).op
    IsUniformlyAbsCont P_G (fun _ z ↦ ‖z‖ ^ 2) (volume : Measure ℝ) ∧
    IsUniformlyTight P_G (fun _ z ↦ ‖z‖) ∧
    IsUniformlyAbsCont P_G (fun _ z ↦ ‖z‖) (gaussianReal 0 1) := by
  intro P_G
  have hsplit := fun θ ↦ exists_gaussian_split_ge_half_opNorm (hC_pos θ) hc_pos (hc_op θ)
  let lam : Θ → ℝ := fun θ ↦ (hsplit θ).choose
  let L₀ : Θ → H →L[ℝ] ℝ := fun θ ↦ (hsplit θ).choose_spec.choose
  let R_op : Θ → H →L[ℝ] H := fun θ ↦ (hsplit θ).choose_spec.choose_spec.choose
  have hspec : ∀ θ, c_op / 2 ≤ lam θ ∧
      IndepFun (L₀ θ) (R_op θ) (P_G θ) ∧
      (P_G θ).map (fun z : H ↦ (L₀ θ z) ^ 2) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ lam θ * x ^ 2) ∧
      ∀ z : H, ‖z‖ ^ 2 = (L₀ θ z) ^ 2 + ‖R_op θ z‖ ^ 2 :=
    fun θ ↦ (hsplit θ).choose_spec.choose_spec.choose_spec
  let U : Θ → H → ℝ := fun θ z ↦ (L₀ θ z) ^ 2
  let V : Θ → H → ℝ := fun θ z ↦ ‖R_op θ z‖ ^ 2
  have hU_meas : ∀ θ, Measurable (U θ) :=
    fun θ ↦ ((continuous_pow 2).comp (L₀ θ).continuous).measurable
  have hV_meas : ∀ θ, Measurable (V θ) :=
    fun θ ↦ ((continuous_pow 2).comp (continuous_norm.comp (R_op θ).continuous)).measurable
  have hU_uac : IsUniformlyAbsCont P_G U (volume : Measure ℝ) :=
    lemma13_scaled_chisq_uniform_abs_cont P_G (half_pos hc_pos) (fun θ ↦ (hspec θ).1)
      (fun θ ↦ (hspec θ).2.2.1)
  have hUV_indep : ∀ θ, IndepFun (U θ) (V θ) (P_G θ) := fun θ ↦
    (hspec θ).2.1.comp (continuous_pow 2).measurable
      ((continuous_pow 2).comp continuous_norm).measurable
  have hsq_uac : IsUniformlyAbsCont P_G (fun _ z ↦ ‖z‖ ^ 2) (volume : Measure ℝ) := by
    have hadd := thm9_indep_add_preserves_uniform_abs_cont_lebesgue P_G
      (fun θ ↦ (hU_meas θ).aemeasurable) (fun θ ↦ (hV_meas θ).aemeasurable) hUV_indep hU_uac
    have hfun : (fun θ (z : H) ↦ U θ z + V θ z) = fun _ (z : H) ↦ ‖z‖ ^ 2 := by
      funext θ z; exact ((hspec θ).2.2.2 z).symm
    rwa [hfun] at hadd
  have hsq_meas : Measurable (fun z : H ↦ ‖z‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable
  have hsq_tight : IsUniformlyTight P_G (fun _ z ↦ ‖z‖ ^ 2) := by
    intro ε hε
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      let B_rad : ℝ := 2 * M / ε
      have hB_pos : 0 < B_rad := by positivity
      refine ⟨Set.Icc 0 B_rad, isCompact_Icc, ?_⟩
      have hpt : ∀ θ : Θ, ((P_G θ).map (fun z : H ↦ ‖z‖ ^ 2)).real (Set.Icc 0 B_rad)ᶜ ≤ ε / 2 :=
        fun θ ↦ by
          rw [Measure.real_def,
            Measure.map_apply hsq_meas isCompact_Icc.isClosed.measurableSet.compl,
            ← Measure.real_def]
          have hsub : ((fun z : H ↦ ‖z‖ ^ 2) ⁻¹' (Set.Icc 0 B_rad)ᶜ) ⊆ {z : H | B_rad < ‖z‖ ^ 2} :=
            fun z hz ↦ by
              simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, sq_nonneg, true_and,
                not_le] at hz
              exact hz
          have hm_set : MeasurableSet {z : H | B_rad < ‖z‖ ^ 2} :=
            measurableSet_lt measurable_const hsq_meas
          have hint_sq : Integrable (fun z : H ↦ ‖z‖ ^ 2) (P_G θ) :=
            (IsGaussian.memLp_two_id (μ := P_G θ)).integrable_norm_pow (by norm_num)
          have hmarkov : B_rad * (P_G θ).real {z : H | B_rad < ‖z‖ ^ 2} ≤ M := by
            calc B_rad * (P_G θ).real {z : H | B_rad < ‖z‖ ^ 2}
                = ∫ z, B_rad * ({z' : H | B_rad < ‖z'‖ ^ 2}.indicator (1 : H → ℝ) z) ∂P_G θ := by
                    rw [integral_const_mul, integral_indicator_one hm_set]
              _ ≤ ∫ z, ‖z‖ ^ 2 ∂P_G θ := by
                    refine integral_mono
                      (((integrable_const (1 : ℝ)).indicator hm_set).const_mul B_rad) hint_sq
                      fun z ↦ ?_
                    by_cases hz : B_rad < ‖z‖ ^ 2
                    · simp only [mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply, mul_one]
                      exact hz.le
                    · simp only [mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem,
                        mul_zero]
                      exact sq_nonneg _
              _ ≤ ‖C θ‖ := integral_norm_sq_hilbertGaussian_le_trace (hC_pos θ)
              _ ≤ M := hC_bd θ
          have h1 : (P_G θ).real {z : H | B_rad < ‖z‖ ^ 2} ≤ M / B_rad :=
            (le_div_iff₀' hB_pos).2 hmarkov
          have hMB : M / B_rad = ε / 2 := by
            dsimp only [B_rad]; field_simp [hM_pos.ne', hε.ne']
          exact (measureReal_mono hsub).trans (h1.trans_eq hMB)
      exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt θ)).trans_lt
        (half_lt_self hε)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      refine ⟨∅, isCompact_empty, ?_⟩
      rw [Set.range_eq_empty _, Real.sSup_empty]; exact hε
  have hsqrt_norm :
      (fun (_ : Θ) (z : H) ↦ Real.sqrt (‖z‖ ^ 2)) = fun (_ : Θ) (z : H) ↦ ‖z‖ := by
    funext _ z; exact Real.sqrt_sq (norm_nonneg z)
  have hnorm_tight : IsUniformlyTight P_G (fun _ z ↦ ‖z‖) := by
    rw [← hsqrt_norm]
    exact isUniformlyTight_continuous_comp P_G (fun _ ↦ hsq_meas.aemeasurable) hsq_tight
      Real.continuous_sqrt
  have hnorm_uac_leb : IsUniformlyAbsCont P_G (fun _ z ↦ ‖z‖) (volume : Measure ℝ) := by
    rw [← hsqrt_norm]
    exact lemma14_sqrt_preserves_uniform_abs_cont P_G (fun _ ↦ hsq_meas.aemeasurable)
      (fun _ ↦ Eventually.of_forall fun z ↦ sq_nonneg ‖z‖) hsq_tight hsq_uac
  have hnorm_uac_gauss : IsUniformlyAbsCont P_G (fun _ z ↦ ‖z‖) (gaussianReal 0 1) :=
    (cor1_uniform_abs_cont_lebesgue_iff_gaussian P_G
      (fun _ ↦ continuous_norm.measurable.aemeasurable) hnorm_tight).mp hnorm_uac_leb
  exact ⟨hsq_uac, hnorm_tight, hnorm_uac_gauss⟩

theorem hilbertGaussianNormSqQuantile_tail_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive) (hC_ne : C.op ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (hilbertGaussianNormSqLaw C.op).real
      (Set.Ioi (hilbertGaussianNormSqQuantile α C.op)) = α := by
  let ν := hilbertGaussianNormSqLaw C.op
  let q := hilbertGaussianNormSqQuantile α C.op
  have hcdf_eq : ProbabilityTheory.cdf ν q = ν.real (Set.Iic q) := by
    rw [← ProbabilityTheory.sublevelCdf_id ν q, ProbabilityTheory.sublevelCdf_apply]; rfl
  have hcompl : (Set.Iic q)ᶜ = Set.Ioi q := Set.compl_Iic
  have htail : ν.real (Set.Ioi q) = 1 - ProbabilityTheory.cdf ν q := by
    rw [hcdf_eq, ← hcompl, measureReal_compl measurableSet_Iic, probReal_univ]
  have hcont : Continuous (ProbabilityTheory.cdf ν) :=
    continuous_cdf_map_norm_sq_hilbertGaussian hC_pos C.mem_traceClass hC_ne
  have hFq : ProbabilityTheory.cdf ν q = 1 - α :=
    (ProbabilityTheory.isCdf_cdf ν).apply_genInvCdf hcont (sub_pos.2 hα1) (sub_lt_self 1 hα0)
  change ν.real (Set.Ioi q) = α
  rw [htail, hFq]; ring

theorem hilbertGaussianNormSqQuantile_le_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive)
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 < M) (hC_bd : ‖C‖ ≤ M) :
    hilbertGaussianNormSqQuantile α C.op ≤ M / α := by
  let μ := hilbertGaussian (0 : H) C.op
  let ν := hilbertGaussianNormSqLaw C.op
  let B := M / α
  have hB_pos : 0 < B := div_pos hM hα0
  have hF : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf ν) := ProbabilityTheory.isCdf_cdf ν
  rw [hilbertGaussianNormSqQuantile, hF.genInvCdf_le_iff (sub_pos.2 hα1) (sub_lt_self 1 hα0)]
  have hmeas_sq : Measurable (fun z : H ↦ ‖z‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable
  have hcdf_compl : 1 - ProbabilityTheory.cdf ν B = μ.real {z : H | B < ‖z‖ ^ 2} := by
    have hcdf_eq : ProbabilityTheory.cdf ν B = ν.real (Set.Iic B) := by
      rw [← ProbabilityTheory.sublevelCdf_id ν B, ProbabilityTheory.sublevelCdf_apply]; rfl
    have h1 : ν.real (Set.Ioi B) = 1 - ProbabilityTheory.cdf ν B := by
      rw [hcdf_eq, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    rw [← h1, Measure.real_def, Measure.real_def]
    change (((hilbertGaussian (0 : H) C.op).map (fun z : H ↦ ‖z‖ ^ 2)) (Set.Ioi B)).toReal = _
    rw [Measure.map_apply hmeas_sq measurableSet_Ioi]; rfl
  have hm_set : MeasurableSet {z : H | B < ‖z‖ ^ 2} :=
    measurableSet_lt measurable_const hmeas_sq
  have hint_sq : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ :=
    (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)
  have hmarkov : B * μ.real {z : H | B < ‖z‖ ^ 2} ≤ M := by
    calc B * μ.real {z : H | B < ‖z‖ ^ 2}
        = ∫ z, B * ({z' : H | B < ‖z'‖ ^ 2}.indicator (1 : H → ℝ) z) ∂μ := by
            rw [integral_const_mul, integral_indicator_one hm_set]
      _ ≤ ∫ z, ‖z‖ ^ 2 ∂μ := by
            refine integral_mono
              (((integrable_const (1 : ℝ)).indicator hm_set).const_mul B) hint_sq fun z ↦ ?_
            by_cases hz : B < ‖z‖ ^ 2
            · simp only [mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply, mul_one]; exact hz.le
            · simp only [mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem, mul_zero]
              exact sq_nonneg _
      _ ≤ ‖C‖ := integral_norm_sq_hilbertGaussian_le_trace hC_pos
      _ ≤ M := hC_bd
  have hM_eq : M = α * B := by dsimp only [B]; field_simp [hα0.ne']
  rw [← hcdf_compl, hM_eq] at hmarkov
  have hle : 1 - ProbabilityTheory.cdf ν B ≤ α := by nlinarith
  linarith

end GaussianNormUniformAbsCont

/-! ## 2. Uniform Quantile Convergence and Uniform Norm-Squared Tail Approximation
    (`article.tex:3197–3248`) -/

section UniformQuantileAndKolmogorov

private lemma compact_uniform_neighborhood_modulus {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ y : X, dist y x < η → |f y - f x| < δ := by
  have hpt : ∀ x : X, ∃ r : ℝ, 0 < r ∧ ∀ y : X, dist y x < r → |f y - f x| < δ / 2 := fun x ↦ by
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x))
      (δ / 2) (half_pos hδ)
    exact ⟨r, hr_pos, fun y hy ↦ by simpa only [Real.dist_eq] using hr hy⟩
  let r : X → ℝ := fun x ↦ (hpt x).choose
  have hr_pos : ∀ x, 0 < r x := fun x ↦ (hpt x).choose_spec.1
  have hr_bd : ∀ x y, dist y x < r x → |f y - f x| < δ / 2 := fun x ↦ (hpt x).choose_spec.2
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos (hr_pos x))⟩)
  by_cases ht_ne : t.Nonempty
  · let η : ℝ := t.inf' ht_ne (fun x ↦ r x / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff ht_ne).2 fun x _ ↦ half_pos (hr_pos x)
    refine ⟨η, hη_pos, fun x hxK y hyx ↦ ?_⟩
    have hx_cov := ht_cov hxK
    rw [Set.mem_iUnion₂] at hx_cov
    obtain ⟨x₀, hx₀_t, hx_ball⟩ := hx_cov
    rw [Metric.mem_ball] at hx_ball
    have hη_le : η ≤ r x₀ / 2 := Finset.inf'_le (fun z ↦ r z / 2) hx₀_t
    have hdx : dist x x₀ < r x₀ := hx_ball.trans (half_lt_self (hr_pos x₀))
    have hdy : dist y x₀ < r x₀ := by
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ < η + r x₀ / 2 := add_lt_add hyx hx_ball
        _ ≤ r x₀ / 2 + r x₀ / 2 := add_le_add hη_le le_rfl
        _ = r x₀ := add_halves (r x₀)
    have hfx := hr_bd x₀ x hdx
    have hfy := hr_bd x₀ y hdy
    calc |f y - f x| = |(f y - f x₀) - (f x - f x₀)| := by ring_nf
      _ ≤ |f y - f x₀| + |f x - f x₀| := abs_sub _ _
      _ < δ / 2 + δ / 2 := add_lt_add hfy hfx
      _ = δ := add_halves δ
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
    subst ht_ne
    refine ⟨1, zero_lt_one, fun x hxK _ _ ↦ ?_⟩
    have hx_cov := ht_cov hxK
    simp at hx_cov

private lemma isClosed_posTraceClassCone_hs {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsClosed {C : TraceClassOp H | C.op.IsPositive} := by
  have heq : {C : TraceClassOp H | C.op.IsPositive} =
      (⋂ (x : H) (y : H), {C : TraceClassOp H | ⟪C.op x, y⟫_ℝ = ⟪x, C.op y⟫_ℝ}) ∩
        (⋂ x : H, {C : TraceClassOp H | 0 ≤ ⟪C.op x, x⟫_ℝ}) := by
    ext C
    simp [ContinuousLinearMap.isPositive_iff, LinearMap.IsSymmetric]
  rw [heq]
  have hcont_app : ∀ z : H, Continuous (fun C : TraceClassOp H ↦ C.op z) :=
    fun z ↦ ((ContinuousLinearMap.apply ℝ H z).comp TraceClassOp.toCLM).continuous
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (Continuous.inner (hcont_app x) continuous_const)
        (Continuous.inner continuous_const (hcont_app y))
  · exact isClosed_iInter fun x ↦
      isClosed_le continuous_const (Continuous.inner (hcont_app x) continuous_const)

theorem ghcm_quantile_uniform_prob_conv {Θ Ω ι_X ι_Y H_X H_Y : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hε_meas : ∀ θ, StronglyMeasurable (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable (ξ θ))
    {η K_mom : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    (hcov_cons : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)).op)
      (fun θ _ ↦ hilbertGaussianNormSqQuantile α (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)).op) := by
  let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) := fun θ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)
  let Φ : HSOp H_X H_Y →ₗᵢ[ℝ] HSOp SeqL2 SeqL2 := hsConjIsometry emb_X b_X emb_Y b_Y
  let Φ_tc := tcConjByIsometry Φ
  let W : Θ → Ω → HSOp H_X H_Y := fun θ ω ↦ hsOuter (ε θ ω) (ξ θ ω)
  let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
  let Wc : Θ → Ω → HSOp H_X H_Y := fun θ ω ↦ W θ ω - K_op θ
  have hW_lp2 : ∀ θ, MemLp (W θ) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
      (hint_mom θ)
  have hWc_lp2 : ∀ θ, MemLp (Wc θ) 2 (P θ) := fun θ ↦ (hW_lp2 θ).sub (memLp_const (K_op θ))
  have hM2_bd : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
      ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
        (Eventually.of_forall fun ω ↦ by dsimp only [W]; rw [norm_hsOuter, mul_pow])
    have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
      (integrable_const (1 : ℝ)).fun_add (hint_mom θ)
    calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
        ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
          integral_mono h1 h2 fun ω ↦ by
            have hr := norm_sq_le_one_add_rpow (W θ ω) (p := 2 + η) (by linarith)
            rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
      _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
          rw [integral_add (integrable_const (1 : ℝ)) (hint_mom θ), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ 1 + K_mom := by linarith [hmom_high θ]
  have hK_norm_le : ∀ θ, ‖K_op θ‖ ≤ Real.sqrt (1 + K_mom) := fun θ ↦ by
    have hsq : ‖K_op θ‖ ^ 2 ≤ 1 + K_mom := by
      let m := ∫ ω, ‖W θ ω‖ ∂P θ
      have hnn : 0 ≤ ∫ ω, (‖W θ ω‖ - m) ^ 2 ∂P θ :=
        integral_nonneg fun ω ↦ sq_nonneg (‖W θ ω‖ - m)
      have hexp : ∀ ω, (‖W θ ω‖ - m) ^ 2 = ‖W θ ω‖ ^ 2 - (2 * m) * ‖W θ ω‖ + m ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp] at hnn
      have hi2 := (hW_lp2 θ).integrable_norm_pow (by norm_num)
      have hi1 := ((hW_lp2 θ).integrable one_le_two).norm.const_mul (2 * m)
      have hsub_m : Integrable (fun ω ↦ ‖W θ ω‖ ^ 2 - 2 * m * ‖W θ ω‖) (P θ) := hi2.sub hi1
      rw [integral_add hsub_m (integrable_const (m ^ 2)), integral_sub hi2 hi1,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hnn
      have h1 : ‖K_op θ‖ ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      have h2 : ∫ ω, ‖W θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom :=
        (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only [W]; rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
      dsimp only [m] at hnn h1
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (K_op θ))]; exact Real.sqrt_le_sqrt hsq
  have htails := tendsto_seqHSBasis_tail_of_double_tail P emb_X b_X emb_Y b_Y
    (fun θ ↦ (hε_meas θ).aestronglyMeasurable) (fun θ ↦ (hξ_meas θ).aestronglyMeasurable)
    (by positivity : 0 ≤ 1 + K_mom) hW_lp2 hM2_bd hcond_iv
  have hWc_mean : ∀ θ, ∫ ω, Φ (Wc θ ω) ∂P θ = 0 := fun θ ↦ by
    have hW_int := (hW_lp2 θ).integrable one_le_two
    have hdiff_int : Integrable (Wc θ) (P θ) := hW_int.sub (integrable_const (K_op θ))
    change ∫ ω, Φ.toContinuousLinearMap (Wc θ ω) ∂P θ = 0
    rw [Φ.toContinuousLinearMap.integral_comp_comm hdiff_int,
      integral_sub hW_int (integrable_const (K_op θ)), integral_const, probReal_univ, one_smul]
    simp [K_op, W, ghcmExpCondCov]
  have hΦWc_lp2 : ∀ θ, MemLp (fun ω ↦ Φ (Wc θ ω)) 2 (P θ) := fun θ ↦
    Φ.toContinuousLinearMap.comp_memLp' (hWc_lp2 θ)
  have hΦWc_sq_le : ∀ θ, ∫ ω, ‖Φ (Wc θ ω)‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    have h1 : ∫ ω, ‖Wc θ ω‖ ^ 2 ∂P θ ≤ ∫ ω, ‖W θ ω‖ ^ 2 ∂P θ := by
      have hW_i : Integrable (W θ) (P θ) := (hW_lp2 θ).integrable one_le_two
      have hpt : ∀ ω, ‖W θ ω - K_op θ‖ ^ 2 =
          ‖W θ ω‖ ^ 2 - 2 * ⟪K_op θ, W θ ω⟫_ℝ + ‖K_op θ‖ ^ 2 := fun ω ↦ by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm (W θ ω) (K_op θ)]
        ring
      change ∫ ω, ‖W θ ω - K_op θ‖ ^ 2 ∂P θ ≤ ∫ ω, ‖W θ ω‖ ^ 2 ∂P θ
      simp_rw [hpt]
      have hi_sq : Integrable (fun ω ↦ ‖W θ ω‖ ^ 2) (P θ) :=
        (hW_lp2 θ).integrable_norm_pow (by norm_num)
      have hi_in : Integrable (fun ω ↦ 2 * ⟪K_op θ, W θ ω⟫_ℝ) (P θ) :=
        (((innerSL ℝ (K_op θ)).integrable_comp hW_i).const_mul 2)
      have hsub_k : Integrable (fun ω ↦ ‖W θ ω‖ ^ 2 - 2 * ⟪K_op θ, W θ ω⟫_ℝ) (P θ) :=
        hi_sq.sub hi_in
      rw [integral_add hsub_k (integrable_const (‖K_op θ‖ ^ 2)),
        integral_sub hi_sq hi_in, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul]
      have hin : (∫ ω, ⟪K_op θ, W θ ω⟫_ℝ ∂P θ) = ‖K_op θ‖ ^ 2 := by
        change (∫ ω, (innerSL ℝ (K_op θ)) (W θ ω) ∂P θ) = ‖K_op θ‖ ^ 2
        rw [(innerSL ℝ (K_op θ)).integral_comp_comm hW_i]
        exact real_inner_self_eq_norm_sq (K_op θ)
      rw [hin]; linarith [sq_nonneg ‖K_op θ‖]
    have h2 : ∫ ω, ‖W θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom :=
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [W]; rw [norm_hsOuter, mul_pow])).trans_le (hM2_bd θ)
    exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
      rw [Φ.norm_map])).trans_le (h1.trans h2)
  let K_clt : ℝ := (2 : ℝ) ^ (2 + η) * (K_mom + (Real.sqrt (1 + K_mom)) ^ (2 + η)) + 1
  have hKclt_pos : 0 < K_clt := by positivity
  have hWc_rpow : ∀ θ, Integrable (fun ω ↦ ‖Φ (Wc θ ω)‖ ^ (2 + η)) (P θ) ∧
      ∫ ω, ‖Φ (Wc θ ω)‖ ^ (2 + η) ∂P θ ≤ K_clt := fun θ ↦ by
    have hp_nn : 0 ≤ 2 + η := by linarith
    have hdom : ∀ ω, ‖Φ (Wc θ ω)‖ ^ (2 + η) ≤
        (2 : ℝ) ^ (2 + η) * (‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) +
          (Real.sqrt (1 + K_mom)) ^ (2 + η)) := fun ω ↦ by
      rw [Φ.norm_map]
      have h1 : ‖Wc θ ω‖ ≤ ‖W θ ω‖ + Real.sqrt (1 + K_mom) :=
        (norm_sub_le _ _).trans (by linarith [hK_norm_le θ])
      have h2 : (‖W θ ω‖ + Real.sqrt (1 + K_mom)) ^ (2 + η) ≤
          (2 * max ‖W θ ω‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left ‖W θ ω‖ (Real.sqrt (1 + K_mom)),
            le_max_right ‖W θ ω‖ (Real.sqrt (1 + K_mom))]) hp_nn
      have h3 : (max ‖W θ ω‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) ≤
          ‖W θ ω‖ ^ (2 + η) + (Real.sqrt (1 + K_mom)) ^ (2 + η) := by
        rcases max_cases ‖W θ ω‖ (Real.sqrt (1 + K_mom)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · linarith [Real.rpow_nonneg (Real.sqrt_nonneg (1 + K_mom)) (2 + η)]
        · linarith [Real.rpow_nonneg (norm_nonneg (W θ ω)) (2 + η)]
      calc ‖Wc θ ω‖ ^ (2 + η)
          ≤ (2 * max ‖W θ ω‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
            (Real.rpow_le_rpow (norm_nonneg _) h1 hp_nn).trans h2
        _ = (2 : ℝ) ^ (2 + η) * (max ‖W θ ω‖ (Real.sqrt (1 + K_mom))) ^ (2 + η) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ (2 : ℝ) ^ (2 + η) * (‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) +
              (Real.sqrt (1 + K_mom)) ^ (2 + η)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [W, norm_hsOuter, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] using h3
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
  -- Tightness-difference compactness of `closure (Set.range (Φ_tc ∘ C_cent))`
  let Y_tc : Θ → Ω → TraceClassOp (HSOp SeqL2 SeqL2) :=
    fun θ ω ↦ tcOuter (Φ (Wc θ ω)) (Φ (Wc θ ω))
  have hY_tight : IsUniformlyTight P Y_tc :=
    lemma15_outer_self_traceClass_tight P seqHSBasis (by positivity : 0 ≤ 1 + K_mom)
      hΦWc_lp2 hWc_mean hΦWc_sq_le htails.1
  have hY_int : ∀ θ, Integrable (Y_tc θ) (P θ) := fun θ ↦
    integrable_tcOuter_self_of_memLp (hΦWc_lp2 θ)
  have hY_aem : ∀ θ, AEMeasurable (Y_tc θ) (P θ) := fun θ ↦
    (hY_int θ).aestronglyMeasurable.aemeasurable
  have hY_rpow_eq : ∀ θ ω, ‖Y_tc θ ω‖ ^ (1 + η / 2) = ‖Φ (Wc θ ω)‖ ^ (2 + η) := fun θ ω ↦ by
    dsimp only [Y_tc]
    rw [norm_tcOuter, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hY_int_rpow : ∀ θ, Integrable (fun ω ↦ ‖Y_tc θ ω‖ ^ (1 + η / 2)) (P θ) := fun θ ↦ by
    simp_rw [hY_rpow_eq]; exact (hWc_rpow θ).1
  have hY_mom_rpow : ∀ θ, ∫ ω, ‖Y_tc θ ω‖ ^ (1 + η / 2) ∂P θ ≤ K_clt := fun θ ↦ by
    simp_rw [hY_rpow_eq]; exact (hWc_rpow θ).2
  have hY_exp : ∀ θ, ∫ ω, Y_tc θ ω ∂P θ = Φ_tc (C_cent θ) := fun θ ↦ by
    have hint_c : Integrable (fun ω ↦ tcOuter (Wc θ ω) (Wc θ ω)) (P θ) :=
      integrable_tcOuter_self_of_memLp (hWc_lp2 θ)
    have h1 : Y_tc θ = fun ω ↦ Φ_tc.toContinuousLinearMap (tcOuter (Wc θ ω) (Wc θ ω)) := by
      funext ω; exact (tcConjByIsometry_tcOuter Φ (Wc θ ω) (Wc θ ω)).symm
    rw [h1, Φ_tc.toContinuousLinearMap.integral_comp_comm hint_c]
    rfl
  let Z_tc : Θ → Ω → TraceClassOp (HSOp SeqL2 SeqL2) := fun θ ω ↦ Y_tc θ ω - Φ_tc (C_cent θ)
  have hZ_tight : IsUniformlyTight P Z_tc := by
    have h := isUniformlyTight_sub_expectation_of_schauder (traceClassSchauderBasis seqHSBasis)
      P hY_aem (half_pos hη) hKclt_pos hY_int_rpow hY_mom_rpow hY_tight
    simpa only [hY_exp] using h
  let 𝒞 : Set (TraceClassOp (HSOp SeqL2 SeqL2)) := Set.range fun θ : Θ ↦ Φ_tc (C_cent θ)
  have h𝒞_comp : IsCompact (closure 𝒞) := by
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      obtain ⟨K_Y, hKY_comp, hKY_lt⟩ := hY_tight (1 / 3) (by positivity)
      obtain ⟨K_Z, hKZ_comp, hKZ_lt⟩ := hZ_tight (1 / 3) (by positivity)
      let K_diff := (fun p : TraceClassOp (HSOp SeqL2 SeqL2) × TraceClassOp (HSOp SeqL2 SeqL2) ↦
        p.1 - p.2) '' (K_Y ×ˢ K_Z)
      have hKdiff_comp : IsCompact K_diff :=
        (hKY_comp.prod hKZ_comp).image (continuous_fst.sub continuous_snd)
      have hsub_𝒞 : 𝒞 ⊆ K_diff := by
        rintro _ ⟨θ, rfl⟩
        have hZ_aem : AEMeasurable (Z_tc θ) (P θ) :=
          ((hY_int θ).sub (integrable_const _)).aestronglyMeasurable.aemeasurable
        have hbY : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (Y_tc θ')).real K_Yᶜ) :=
          ⟨1, by
            rintro _ ⟨θ', rfl⟩; have := isProbabilityMeasure_map_any (P θ') (Y_tc θ')
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        have hbZ : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (Z_tc θ')).real K_Zᶜ) :=
          ⟨1, by
            rintro _ ⟨θ', rfl⟩; have := isProbabilityMeasure_map_any (P θ') (Z_tc θ')
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        have hpY : (P θ).real (Y_tc θ ⁻¹' K_Yᶜ) < 1 / 3 := by
          have h1 : ((P θ).map (Y_tc θ)).real K_Yᶜ < 1 / 3 :=
            (le_csSup hbY ⟨θ, rfl⟩).trans_lt hKY_lt
          rwa [Measure.real_def, Measure.map_apply_of_aemeasurable (hY_aem θ)
            hKY_comp.isClosed.measurableSet.compl, ← Measure.real_def] at h1
        have hpZ : (P θ).real (Z_tc θ ⁻¹' K_Zᶜ) < 1 / 3 := by
          have h1 : ((P θ).map (Z_tc θ)).real K_Zᶜ < 1 / 3 :=
            (le_csSup hbZ ⟨θ, rfl⟩).trans_lt hKZ_lt
          rwa [Measure.real_def, Measure.map_apply_of_aemeasurable hZ_aem
            hKZ_comp.isClosed.measurableSet.compl, ← Measure.real_def] at h1
        have hne_univ : (Y_tc θ ⁻¹' K_Yᶜ) ∪ (Z_tc θ ⁻¹' K_Zᶜ) ≠ Set.univ := by
          intro hu
          have h1 : (1 : ℝ) ≤ 1 / 3 + 1 / 3 := by
            calc (1 : ℝ) = (P θ).real Set.univ := probReal_univ.symm
              _ = (P θ).real ((Y_tc θ ⁻¹' K_Yᶜ) ∪ (Z_tc θ ⁻¹' K_Zᶜ)) := by rw [hu]
              _ ≤ (P θ).real (Y_tc θ ⁻¹' K_Yᶜ) + (P θ).real (Z_tc θ ⁻¹' K_Zᶜ) :=
                  measureReal_union_le _ _
              _ ≤ 1 / 3 + 1 / 3 := add_le_add hpY.le hpZ.le
          norm_num at h1
        obtain ⟨ω₀, hω₀⟩ := Set.nonempty_compl.2 hne_univ
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not] at hω₀
        refine ⟨(Y_tc θ ω₀, Z_tc θ ω₀), ⟨hω₀.1, hω₀.2⟩, ?_⟩
        dsimp only [Z_tc]; abel
      exact hKdiff_comp.of_isClosed_subset isClosed_closure
        (closure_minimal hsub_𝒞 hKdiff_comp.isClosed)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      have hemp : 𝒞 = ∅ := Set.range_eq_empty _
      rw [hemp, closure_empty]; exact isCompact_empty
  have h𝒞_pos : closure 𝒞 ⊆ {T : TraceClassOp (HSOp SeqL2 SeqL2) | T.op.IsPositive} :=
    closure_minimal (by
      rintro _ ⟨θ, rfl⟩
      change (Φ_tc (C_cent θ)).op.IsPositive
      rw [tcConjByIsometry_op]
      exact (isPositive_ghcmCenteredPopCov (hW_lp2 θ)).conj_adjoint Φ.toContinuousLinearMap)
      isClosed_posTraceClassCone_hs
  let PosTC := {T : TraceClassOp (HSOp SeqL2 SeqL2) // T.op.IsPositive}
  let K_sub : Set PosTC := Subtype.val ⁻¹' (closure 𝒞)
  have hKsub_comp : IsCompact K_sub :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' h𝒞_comp
      (fun T hT ↦ ⟨⟨T, h𝒞_pos hT⟩, rfl⟩)
  let q_sub : PosTC → ℝ := fun T ↦ hilbertGaussianNormSqQuantile α T.1.op
  have hq_cont : Continuous q_sub :=
    (lemma12_quantile_map_trace_continuous hα0 hα1).comp_continuous continuous_subtype_val
      fun T ↦ T.2
  rw [prop8_uniform_conv_prob_seq_iff] at hcov_cons ⊢
  intro θ_seq δ hδ
  obtain ⟨η_q, hη_q_pos, hmod⟩ := compact_uniform_neighborhood_modulus hKsub_comp hq_cont hδ
  rw [Metric.tendsto_nhds]
  intro ε_p hε_p
  filter_upwards [eventually_ge_atTop 2,
    (Metric.tendsto_nhds.1 (hcov_cons θ_seq η_q hη_q_pos)) ε_p hε_p] with n hn2 hn_cov
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_cov ⊢
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn_cov
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  let θ := θ_seq n
  let hatC := ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)
  have hhatC_pos : hatC.op.IsPositive := by
    dsimp only [hatC, ghcmEmpCov]
    have hn1_nn : 0 ≤ ((n : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      exact inv_nonneg.2 (by linarith)
    rw [TraceClassOp.op_smul, TraceClassOp.op_sum, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun S T ↦ ?_, fun S ↦ ?_⟩
    · change ⟪(((n : ℝ) - 1)⁻¹ • ∑ i : Fin n, (tcOuter _ _).op) S, T⟫_ℝ =
        ⟪S, (((n : ℝ) - 1)⁻¹ • ∑ i : Fin n, (tcOuter _ _).op) T⟫_ℝ
      simp only [smul_apply, sum_apply, tcOuter_op_apply,
        inner_smul_left, inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm _ S, mul_comm]
    · change 0 ≤ ⟪(((n : ℝ) - 1)⁻¹ • ∑ i : Fin n, (tcOuter _ _).op) S, S⟫_ℝ
      simp only [smul_apply, sum_apply, tcOuter_op_apply,
        inner_smul_left, sum_inner, RCLike.conj_to_real]
      exact mul_nonneg hn1_nn (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hC_pos : (C_cent θ).op.IsPositive := isPositive_ghcmCenteredPopCov (hW_lp2 θ)
  let x₀ : PosTC := ⟨Φ_tc (C_cent θ), by
    rw [tcConjByIsometry_op]; exact hC_pos.conj_adjoint Φ.toContinuousLinearMap⟩
  let y₀ : PosTC := ⟨Φ_tc hatC, by
    rw [tcConjByIsometry_op]; exact hhatC_pos.conj_adjoint Φ.toContinuousLinearMap⟩
  have hx₀_mem : x₀ ∈ K_sub := subset_closure ⟨θ, rfl⟩
  have hq_eq_hat : q_sub y₀ = hilbertGaussianNormSqQuantile α hatC.op := by
    dsimp only [q_sub, y₀, hilbertGaussianNormSqQuantile, Φ_tc]
    rw [hilbertGaussianNormSqLaw_tcConjByIsometry Φ hhatC_pos]
  have hq_eq_pop : q_sub x₀ = hilbertGaussianNormSqQuantile α (C_cent θ).op := by
    dsimp only [q_sub, x₀, hilbertGaussianNormSqQuantile, Φ_tc]
    rw [hilbertGaussianNormSqLaw_tcConjByIsometry Φ hC_pos]
  by_contra hlt; push Not at hlt
  have hdist_sub : dist y₀ x₀ < η_q := by
    change dist (Φ_tc hatC) (Φ_tc (C_cent θ)) < η_q
    rwa [dist_eq_norm, ← map_sub, Φ_tc.norm_map]
  have hq_lt := hmod x₀ hx₀_mem y₀ hdist_sub
  rw [hq_eq_hat, hq_eq_pop] at hq_lt
  linarith

theorem uniform_kolmogorov_norm_of_boundedLipDist {Θ Ω H : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {S_seq : ℕ → Θ → Ω → H} (hS_meas : ∀ n θ, Measurable (S_seq n θ))
    (C : Θ → TraceClassOp H) (hC_pos : ∀ θ, (C θ).op.IsPositive)
    {c_op M : ℝ} (hc_pos : 0 < c_op) (hc_op : ∀ θ, c_op ≤ ‖(C θ).op‖)
    (hM_pos : 0 < M) (hC_bd : ∀ θ, ‖C θ‖ ≤ M)
    (hconv : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist ((P θ).map (S_seq n θ))
        (hilbertGaussian (0 : H) (C θ).op))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦ sSup (Set.range fun θ : Θ ↦
      |(P θ).real {ω | ‖S_seq n θ ω‖ ≤ x} -
        (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x}|))) atTop (𝓝 0) := by
  let P_prod : Θ → Measure (Ω × H) := fun θ ↦ (P θ).prod (hilbertGaussian (0 : H) (C θ).op)
  have : ∀ θ, IsProbabilityMeasure (P_prod θ) := fun _ ↦ inferInstance
  let X_seq : ℕ → Θ → Ω × H → H := fun n θ p ↦ S_seq n θ p.1
  let X_lim : Θ → Ω × H → H := fun _ p ↦ p.2
  have hX_seq_m : ∀ n θ, Measurable (X_seq n θ) := fun n θ ↦ (hS_meas n θ).comp measurable_fst
  have hX_lim_m : ∀ θ, Measurable (X_lim θ) := fun _ ↦ measurable_snd
  have hmap_seq : ∀ n θ, (P_prod θ).map (X_seq n θ) = (P θ).map (S_seq n θ) := fun n θ ↦ by
    have h1 : (P_prod θ).map (X_seq n θ) = ((P_prod θ).map Prod.fst).map (S_seq n θ) :=
      (Measure.map_map (hS_meas n θ) measurable_fst).symm
    rw [h1]; dsimp only [P_prod]; rw [Measure.map_fst_prod]; simp
  have hmap_lim : ∀ θ, (P_prod θ).map (X_lim θ) = hilbertGaussian (0 : H) (C θ).op := fun θ ↦ by
    dsimp only [P_prod, X_lim]; rw [Measure.map_snd_prod]; simp
  have hdist_conv : UniformlyConvergesInDistrib P_prod X_seq X_lim := by
    unfold UniformlyConvergesInDistrib dBL
    simp_rw [hmap_seq, hmap_lim]
    exact hconv
  have hnorm_conv : UniformlyConvergesInDistrib P_prod
      (fun n θ p ↦ ‖X_seq n θ p‖) (fun θ p ↦ ‖X_lim θ p‖) :=
    prop9_uniform_continuous_mapping_distrib P_prod
      (fun n θ ↦ (hX_seq_m n θ).aemeasurable) (fun θ ↦ (hX_lim_m θ).aemeasurable)
      hdist_conv lipschitzWith_one_norm
  have huac_G := (hilbertGaussian_norm_sq_and_norm_uac C hC_pos hc_pos hc_op hM_pos hC_bd).2.2
  have huac_prod : IsUniformlyAbsCont P_prod (fun θ p ↦ ‖X_lim θ p‖) (gaussianReal 0 1) := by
    unfold IsUniformlyAbsCont at huac_G ⊢
    have hmap_norm : ∀ θ, (P_prod θ).map (fun p : Ω × H ↦ ‖X_lim θ p‖) =
        (hilbertGaussian (0 : H) (C θ).op).map (fun z : H ↦ ‖z‖) := fun θ ↦ by
      rw [← hmap_lim θ, Measure.map_map continuous_norm.measurable measurable_snd]; rfl
    simpa only [hmap_norm] using huac_G
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact withDensity_absolutelyContinuous volume (gaussianPDF 0 1)
        (measure_singleton (μ := (volume : Measure ℝ)) x)⟩
  have hX_seq_nm : ∀ n θ, AEMeasurable (fun p : Ω × H ↦ ‖X_seq n θ p‖) (P_prod θ) :=
    fun n θ ↦ (continuous_norm.measurable.comp (hX_seq_m n θ)).aemeasurable
  have hX_lim_nm : ∀ θ, AEMeasurable (fun p : Ω × H ↦ ‖X_lim θ p‖) (P_prod θ) :=
    fun θ ↦ (continuous_norm.measurable.comp (hX_lim_m θ)).aemeasurable
  have hcdf := (@prop13_uniform_conv_cdf _ _ _ P_prod _ _ _ hX_seq_nm hX_lim_nm
    (gaussianReal 0 1) inferInstance hnull huac_prod).mp hnorm_conv
  refine hcdf.congr fun n ↦ ?_
  have h1 : ∀ (x : ℝ) (θ : Θ), (P_prod θ).real {p : Ω × H | ‖X_seq n θ p‖ ≤ x} =
      (P θ).real {ω : Ω | ‖S_seq n θ ω‖ ≤ x} := fun x θ ↦ by
    have ha : (P_prod θ).real {p : Ω × H | ‖X_seq n θ p‖ ≤ x} =
        (((P_prod θ).map (X_seq n θ)).map (fun z : H ↦ ‖z‖)).real (Set.Iic x) := by
      rw [Measure.map_map continuous_norm.measurable (hX_seq_m n θ)]
      simp only [Measure.real_def]
      rw [Measure.map_apply (continuous_norm.measurable.comp (hX_seq_m n θ)) measurableSet_Iic]
      rfl
    have hb : (P θ).real {ω : Ω | ‖S_seq n θ ω‖ ≤ x} =
        (((P θ).map (S_seq n θ)).map (fun z : H ↦ ‖z‖)).real (Set.Iic x) := by
      rw [Measure.map_map continuous_norm.measurable (hS_meas n θ)]
      simp only [Measure.real_def]
      rw [Measure.map_apply (continuous_norm.measurable.comp (hS_meas n θ)) measurableSet_Iic]
      rfl
    rw [ha, hb, hmap_seq n θ]
  have h2 : ∀ (x : ℝ) (θ : Θ), (P_prod θ).real {p : Ω × H | ‖X_lim θ p‖ ≤ x} =
      (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x} := fun x θ ↦ by
    have ha : (P_prod θ).real {p : Ω × H | ‖X_lim θ p‖ ≤ x} =
        (((P_prod θ).map (X_lim θ)).map (fun z : H ↦ ‖z‖)).real (Set.Iic x) := by
      rw [Measure.map_map continuous_norm.measurable (hX_lim_m θ)]
      simp only [Measure.real_def]
      rw [Measure.map_apply (continuous_norm.measurable.comp (hX_lim_m θ)) measurableSet_Iic]
      rfl
    have hb : (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x} =
        ((hilbertGaussian (0 : H) (C θ).op).map (fun z : H ↦ ‖z‖)).real (Set.Iic x) := by
      simp only [Measure.real_def]
      rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
      rfl
    rw [ha, hb, hmap_lim θ]
  simp_rw [h1, h2]

private lemma abs_prob_norm_sq_gt_sub_le_kolmogorov {Θ Ω H : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {S : Θ → Ω → H} (hS : ∀ θ, Measurable (S θ))
    (C : Θ → TraceClassOp H) (θ : Θ) (t : ℝ) :
    |(P θ).real {ω | t < ‖S θ ω‖ ^ 2} - (hilbertGaussianNormSqLaw (C θ).op).real (Set.Ioi t)| ≤
      sSup (Set.range fun x : ℝ ↦ sSup (Set.range fun θ' : Θ ↦
        |(P θ').real {ω | ‖S θ' ω‖ ≤ x} -
          (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x}|)) := by
  have : Nonempty Θ := ⟨θ⟩
  have houter_bdd : BddAbove (Set.range fun x : ℝ ↦ sSup (Set.range fun θ' : Θ ↦
      |(P θ').real {ω | ‖S θ' ω‖ ≤ x} -
        (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x}|)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ', rfl⟩
    have h1 : 0 ≤ (P θ').real {ω | ‖S θ' ω‖ ≤ x} ∧ (P θ').real {ω | ‖S θ' ω‖ ≤ x} ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have h2 : 0 ≤ (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x} ∧
        (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x} ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hinner_bdd : ∀ x : ℝ, BddAbove (Set.range fun θ' : Θ ↦
      |(P θ').real {ω | ‖S θ' ω‖ ≤ x} -
        (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x}|) := fun x ↦
    ⟨1, by
      rintro _ ⟨θ', rfl⟩
      have h1 : 0 ≤ (P θ').real {ω | ‖S θ' ω‖ ≤ x} ∧ (P θ').real {ω | ‖S θ' ω‖ ≤ x} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have h2 : 0 ≤ (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x} ∧
          (hilbertGaussian (0 : H) (C θ').op).real {z : H | ‖z‖ ≤ x} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
  have hm_sq : Measurable (fun z : H ↦ ‖z‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable
  have hm_nS : Measurable (fun ω : Ω ↦ ‖S θ ω‖) := continuous_norm.measurable.comp (hS θ)
  rcases lt_or_ge t 0 with ht_neg | ht_nn
  · have h1 : {ω : Ω | t < ‖S θ ω‖ ^ 2} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ ht_neg.trans_le (sq_nonneg _)
    have h2 : (hilbertGaussianNormSqLaw (C θ).op).real (Set.Ioi t) = 1 := by
      rw [Measure.real_def, hilbertGaussianNormSqLaw,
        Measure.map_apply hm_sq measurableSet_Ioi, ← Measure.real_def]
      have hu : ((fun z : H ↦ ‖z‖ ^ 2) ⁻¹' Set.Ioi t) = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ ht_neg.trans_le (sq_nonneg _)
      rw [hu, probReal_univ]
    rw [h1, probReal_univ, h2, sub_self, abs_zero]
    exact Real.sSup_nonneg (by
      rintro _ ⟨x, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _))
  · let x := Real.sqrt t
    have hiff : ∀ u : ℝ, 0 ≤ u → (t < u ^ 2 ↔ x < u) := fun u hu ↦ by
      dsimp only [x]
      constructor
      · intro htu
        by_contra hle; push Not at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg u |> fun _ ↦ hu) hle 2
        rw [Real.sq_sqrt ht_nn] at hsq
        linarith
      · intro hxu
        have hsq : (Real.sqrt t) ^ 2 < u ^ 2 :=
          pow_lt_pow_left₀ hxu (Real.sqrt_nonneg t) (by decide)
        rwa [Real.sq_sqrt ht_nn] at hsq
    have hs1 : {ω : Ω | t < ‖S θ ω‖ ^ 2} = ({ω : Ω | ‖S θ ω‖ ≤ x})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      exact hiff ‖S θ ω‖ (norm_nonneg _)
    have hs2 : (hilbertGaussianNormSqLaw (C θ).op).real (Set.Ioi t) =
        1 - (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x} := by
      rw [Measure.real_def, hilbertGaussianNormSqLaw,
        Measure.map_apply hm_sq measurableSet_Ioi, ← Measure.real_def]
      have hpre : ((fun z : H ↦ ‖z‖ ^ 2) ⁻¹' Set.Ioi t) = ({z : H | ‖z‖ ≤ x})ᶜ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq,
          not_le]
        exact hiff ‖z‖ (norm_nonneg _)
      rw [hpre, measureReal_compl (measurableSet_le continuous_norm.measurable measurable_const),
        probReal_univ]
    rw [hs1, measureReal_compl (measurableSet_le hm_nS measurable_const), probReal_univ, hs2]
    have hsub : |(1 - (P θ).real {ω | ‖S θ ω‖ ≤ x}) -
          (1 - (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x})| =
        |(P θ).real {ω | ‖S θ ω‖ ≤ x} -
          (hilbertGaussian (0 : H) (C θ).op).real {z : H | ‖z‖ ≤ x}| := by
      rw [← abs_neg]; congr 1; ring
    rw [hsub]
    exact (le_csSup (hinner_bdd x) ⟨θ, rfl⟩).trans (le_csSup houter_bdd ⟨x, rfl⟩)

/-! ### General Uniform Level Engine (Used by Both Theorem 3 and Theorem 4(i)) -/

theorem ghcm_uniform_level_of_asymptotic_normality_and_cov
    {Θ Ω ι_X ι_Y H_X H_Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hε_meas : ∀ θ, StronglyMeasurable (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable (ξ θ))
    (hε_hat_meas : ∀ n θ i, Measurable (ε_hat n θ i))
    (hξ_hat_meas : ∀ n θ i, Measurable (ξ_hat n θ i))
    (hK_zero : ∀ θ, ghcmExpCondCov (P θ) (ε θ) (ξ θ) = 0)
    {η K_mom c_op : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom) (hc_op_pos : 0 < c_op)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    (hdegen : ∀ θ, c_op ≤ ‖(ghcmPopCov (P θ) (ε θ) (ξ θ)).op‖)
    (hop_norm : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)))
        (hilbertGaussian 0 (ghcmPopCov (P θ) (ε θ) (ξ θ)).op))) atTop (𝓝 0))
    (hcov_cons : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ ghcmPopCov (P θ) (ε θ) (ξ θ)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |(P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} - α|))
      atTop (𝓝 0) := by
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    let C_pop : Θ → TraceClassOp (HSOp H_X H_Y) := fun θ ↦ ghcmPopCov (P θ) (ε θ) (ξ θ)
    have hC_eq : ∀ θ, ghcmCenteredPopCov (P θ) (ε θ) (ξ θ) = C_pop θ := fun θ ↦
      ghcmCenteredPopCov_eq_popCov_of_expCondCov_zero (hK_zero θ)
    have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
      memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
        (hint_mom θ)
    have hC_pos : ∀ θ, (C_pop θ).op.IsPositive := fun θ ↦ isPositive_ghcmPopCov (hW_lp2 θ)
    have hC_ne : ∀ θ, (C_pop θ).op ≠ 0 := fun θ h0 ↦ by
      have := hdegen θ; rw [h0, norm_zero] at this; linarith
    have hC_bd : ∀ θ, ‖C_pop θ‖ ≤ 1 + K_mom := fun θ ↦ by
      rw [← hC_eq θ]
      refine (norm_ghcmCenteredPopCov_le (hW_lp2 θ)).trans ?_
      have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
        ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
          (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
      have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
        (integrable_const (1 : ℝ)).fun_add (hint_mom θ)
      calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
          ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
            integral_mono h1 h2 fun ω ↦ by
              have hr := norm_sq_le_one_add_rpow (hsOuter (ε θ ω) (ξ θ ω)) (p :=
                2 + η) (by linarith)
              rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
        _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
            rw [integral_add (integrable_const (1 : ℝ)) (hint_mom θ), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ ≤ 1 + K_mom := by linarith [hmom_high θ]
    have hS_meas : ∀ n θ, Measurable (fun ω ↦ ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)) :=
      fun n θ ↦ by
        dsimp only [ghcmOpStat, ghcmResidualOuter]
        have hm_sum : Measurable fun ω ↦ ∑ i : Fin n, hsOuter (ε_hat n θ i ω) (ξ_hat n θ i ω) :=
          Finset.measurable_sum Finset.univ fun i _ ↦ by
            have h0 := hsOuterCLM.isBoundedBilinearMap.continuous.measurable.comp
              ((hε_hat_meas n θ i).prodMk (hξ_hat_meas n θ i))
            simpa only [Function.comp_def, hsOuterCLM_apply] using h0
        have hsm : Measurable fun x : HSOp H_X H_Y ↦ ((Real.sqrt (n : ℝ))⁻¹) • x :=
          (continuous_const_smul ((Real.sqrt (n : ℝ))⁻¹)).measurable
        simpa only [Function.comp_def] using hsm.comp hm_sum
    have hkol := uniform_kolmogorov_norm_of_boundedLipDist P hS_meas C_pop hC_pos hc_op_pos hdegen
      (by positivity : 0 < 1 + K_mom) hC_bd hop_norm
    have hcov_cent : UniformlyConvergesInProb P
        (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
        (fun θ _ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)) := by
      simpa only [hC_eq] using hcov_cons
    have hq_conv : UniformlyConvergesInProb P
        (fun n θ ω ↦ hilbertGaussianNormSqQuantile α
          (ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)).op)
        (fun θ _ ↦ hilbertGaussianNormSqQuantile α (C_pop θ).op) := by
      simpa only [hC_eq] using
        ghcm_quantile_uniform_prob_conv P emb_X b_X emb_Y b_Y hε_meas hξ_meas hη hK_mom hint_mom
          hmom_high hcond_iv hcov_cent hα0 hα1
    have hW_uac := (hilbertGaussian_norm_sq_and_norm_uac C_pop hC_pos hc_op_pos hdegen
      (by positivity : 0 < 1 + K_mom) hC_bd).1
    rw [Metric.tendsto_nhds]
    intro ε_lvl hε_lvl
    obtain ⟨δ_vol, hδ_vol_pos, hδ_uac⟩ := hW_uac (ε_lvl / 4) (by positivity)
    let δ : ℝ := δ_vol / 2
    have hδ_pos : 0 < δ := half_pos hδ_vol_pos
    have hII_hi : ∀ θ : Θ,
        (hilbertGaussianNormSqLaw (C_pop θ).op).real
          (Set.Ioi (hilbertGaussianNormSqQuantile α (C_pop θ).op - δ)) - α ≤ ε_lvl / 4 := fun θ ↦ by
      let ν := hilbertGaussianNormSqLaw (C_pop θ).op
      let q := hilbertGaussianNormSqQuantile α (C_pop θ).op
      have hα_eq : ν.real (Set.Ioi q) = α :=
        hilbertGaussianNormSqQuantile_tail_eq (hC_pos θ) (hC_ne θ) hα0 hα1
      have hunion : Set.Ioi (q - δ) = Set.Ioc (q - δ) q ∪ Set.Ioi q :=
        (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      have hle : ν.real (Set.Ioi (q - δ)) ≤ ν.real (Set.Ioc (q - δ) q) + ν.real (Set.Ioi q) := by
        rw [hunion]; exact measureReal_union_le _ _
      have hvol : (volume : Measure ℝ) (Set.Ioc (q - δ) q) < ENNReal.ofReal δ_vol := by
        rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_lt_ofReal_iff hδ_vol_pos]
        dsimp only [δ]; linarith
      have hb : BddAbove (Set.range fun θ' : Θ ↦
          (hilbertGaussianNormSqLaw (C_pop θ').op).real (Set.Ioc (q - δ) q)) :=
        ⟨1, by
          rintro _ ⟨θ', rfl⟩
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have huac_θ : ν.real (Set.Ioc (q - δ) q) ≤ ε_lvl / 4 :=
        ((le_csSup hb ⟨θ, rfl⟩).trans_lt (hδ_uac _ measurableSet_Ioc hvol)).le
      linarith
    have hII_lo : ∀ θ : Θ,
        α - (hilbertGaussianNormSqLaw (C_pop θ).op).real
          (Set.Ioi (hilbertGaussianNormSqQuantile α (C_pop θ).op + δ)) ≤ ε_lvl / 4 := fun θ ↦ by
      let ν := hilbertGaussianNormSqLaw (C_pop θ).op
      let q := hilbertGaussianNormSqQuantile α (C_pop θ).op
      have hα_eq : ν.real (Set.Ioi q) = α :=
        hilbertGaussianNormSqQuantile_tail_eq (hC_pos θ) (hC_ne θ) hα0 hα1
      have hunion : Set.Ioi q = Set.Ioc q (q + δ) ∪ Set.Ioi (q + δ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      have hle : ν.real (Set.Ioi q) ≤ ν.real (Set.Ioc q (q + δ)) + ν.real (Set.Ioi (q + δ)) := by
        calc ν.real (Set.Ioi q) = ν.real (Set.Ioc q (q + δ) ∪ Set.Ioi (q + δ)) := by rw [← hunion]
          _ ≤ ν.real (Set.Ioc q (q + δ)) + ν.real (Set.Ioi (q + δ)) := measureReal_union_le _ _
      have hvol : (volume : Measure ℝ) (Set.Ioc q (q + δ)) < ENNReal.ofReal δ_vol := by
        rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_lt_ofReal_iff hδ_vol_pos]
        dsimp only [δ]; linarith
      have hb : BddAbove (Set.range fun θ' : Θ ↦
          (hilbertGaussianNormSqLaw (C_pop θ').op).real (Set.Ioc q (q + δ))) :=
        ⟨1, by
          rintro _ ⟨θ', rfl⟩
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have huac_θ : ν.real (Set.Ioc q (q + δ)) ≤ ε_lvl / 4 :=
        ((le_csSup hb ⟨θ, rfl⟩).trans_lt (hδ_uac _ measurableSet_Ioc hvol)).le
      linarith
    filter_upwards [(Metric.tendsto_nhds.1 hkol) (ε_lvl / 4) (by positivity),
      (Metric.tendsto_nhds.1 (hq_conv δ hδ_pos)) (ε_lvl / 4) (by positivity)]
      with n hn_kol hn_q
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by
        rintro _ ⟨_, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)))]
      at hn_kol
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))] at hn_q
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _))]
    refine (csSup_le (Set.range_nonempty _) ?_).trans_lt (show 3 * (ε_lvl / 4) < ε_lvl by linarith)
    rintro _ ⟨θ, rfl⟩
    let q_θ := hilbertGaussianNormSqQuantile α (C_pop θ).op
    let q_hat : Ω → ℝ := fun ω ↦
      hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)).op
    let T_n : Ω → ℝ := fun ω ↦ ghcmStat (ε_hat n θ · ω) (ξ_hat n θ · ω)
    have hTn_eq : ∀ ω, T_n ω = ‖ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)‖ ^ 2 :=
      fun _ ↦ rfl
    have hbdd_q : BddAbove (Set.range fun θ' : Θ ↦ (P θ').real {ω | δ ≤
        ‖hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ' · ω) (ξ_hat n θ' · ω)).op -
          hilbertGaussianNormSqQuantile α (C_pop θ').op‖}) :=
      ⟨1, by
        rintro _ ⟨θ', rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hIII : (P θ).real {ω | δ ≤ |q_hat ω - q_θ|} ≤ ε_lvl / 4 := by
      have h1 := ((le_csSup hbdd_q ⟨θ, rfl⟩).trans_lt hn_q).le
      simpa only [Real.norm_eq_abs, q_hat, q_θ] using h1
    have htest_iff : ∀ ω, ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1 ↔ q_hat ω ≤ T_n ω := by
      intro ω; dsimp only [ghcmTest, q_hat, T_n]
      by_cases h : hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)).op ≤
          ghcmStat (ε_hat n θ · ω) (ξ_hat n θ · ω) <;> simp [h]
    -- Upper bound: `P_θ(ψ_n = 1) - α ≤ 3 * (ε_lvl / 4)`
    have hub : (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} - α ≤
        3 * (ε_lvl / 4) := by
      have hsub : {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} ⊆
          {ω | q_θ - δ < T_n ω} ∪ {ω | δ ≤ |q_hat ω - q_θ|} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, htest_iff ω] at hω
        by_cases hq : |q_hat ω - q_θ| < δ
        · left; simp only [Set.mem_ofPred_eq]; linarith [(abs_lt.1 hq).1]
        · right; exact not_lt.1 hq
      have h1 : (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} ≤
          (P θ).real {ω | q_θ - δ < T_n ω} + (P θ).real {ω | δ ≤ |q_hat ω - q_θ|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hI := (abs_prob_norm_sq_gt_sub_le_kolmogorov P (hS_meas n) C_pop θ (q_θ - δ)).trans
        hn_kol.le
      simp_rw [← hTn_eq] at hI
      have hI' : (P θ).real {ω | q_θ - δ < T_n ω} -
          (hilbertGaussianNormSqLaw (C_pop θ).op).real (Set.Ioi (q_θ - δ)) ≤ ε_lvl / 4 :=
        (le_abs_self _).trans hI
      linarith [hII_hi θ]
    -- Lower bound: `α - P_θ(ψ_n = 1) ≤ 3 * (ε_lvl / 4)`
    have hlb : α - (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} ≤
        3 * (ε_lvl / 4) := by
      have hsub : {ω | q_θ + δ < T_n ω} ⊆
          {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} ∪ {ω | δ ≤ |q_hat ω - q_θ|} :=
        fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω
          by_cases hq : |q_hat ω - q_θ| < δ
          · left; rw [Set.mem_ofPred_eq, htest_iff ω]; linarith [(abs_lt.1 hq).2]
          · right; exact not_lt.1 hq
      have h1 : (P θ).real {ω | q_θ + δ < T_n ω} ≤
          (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} +
            (P θ).real {ω | δ ≤ |q_hat ω - q_θ|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hI := (abs_prob_norm_sq_gt_sub_le_kolmogorov P (hS_meas n) C_pop θ (q_θ + δ)).trans
        hn_kol.le
      simp_rw [← hTn_eq] at hI
      have hI' : (hilbertGaussianNormSqLaw (C_pop θ).op).real (Set.Ioi (q_θ + δ)) -
          (P θ).real {ω | q_θ + δ < T_n ω} ≤ ε_lvl / 4 := by
        rw [← neg_sub]; exact (neg_le_abs _).trans hI
      linarith [hII_lo θ]
    exact abs_sub_le_iff.2 ⟨hub, hlb⟩
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    simp [Set.range_eq_empty]

end UniformQuantileAndKolmogorov

/-! ## 3. Theorem 3: Uniform Asymptotic Level of the GHCM Test (`article.tex:769–777`) -/

/-- **Theorem 3 (`thm:level of test`, Equations (14)–(15), `article.tex:769–777, 3173–3248`)**:
under the assumptions of Theorem 2 together with **Equation (14)** (`eq:degen`:
$\inf_{P \in \tilde{\mathcal{P}}_0} \lVert \mathscr{C}_P \rVert_{\mathrm{op}} \ge c_{\mathrm{op}}
> 0$), for every $\alpha \in (0, 1)$, the $\alpha$-level GHCM test $\psi_n$ satisfies **Equation
(15)** (`eq:level`):
\[
  \lim_{n \to \infty} \sup_{P \in \tilde{\mathcal{P}}_0}
    |\mathbb{P}_P(\psi_n = 1) - \alpha| = 0.
\] -/
theorem thm3_ghcm_uniform_level {Θ Ω Z₀ ι_X ι_Y H_X H_Y : Type*}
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
    {u_P : Θ → Z₀ → ℝ} {v_P : Θ → Z₀ → ℝ}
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
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hξ_ce : ∀ k θ,
      (P θ)[(fun ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hu_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - f_P θ (Z_seq k θ ω)‖ ^ 2) | mZ.comap (Z_seq k θ)] =ᵐ[P θ]
        fun ω ↦ u_P θ (Z_seq k θ ω))
    (hv_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - g_P θ (Z_seq k θ ω)‖ ^ 2) | mZ.comap (Z_seq k θ)] =ᵐ[P θ]
        fun ω ↦ v_P θ (Z_seq k θ ω))
    (hf_hat_meas : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance] (f_hat n θ i))
    (hg_hat_meas : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance] (g_hat n θ i))
    (hcond_i : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) *
        ghcmMSPE (fun i ↦ f_P θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) *
        ghcmMSPE (fun i ↦ g_P θ (Z_seq i θ ω)) (fun i ↦ g_hat n θ i ω))
      (fun _ _ ↦ 0))
    (hcond_ii_f : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ f_P θ (Z_seq i θ ω))
        (fun i ↦ f_hat n θ i ω) (fun i ↦ v_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    (hcond_ii_g : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ g_P θ (Z_seq i θ ω))
        (fun i ↦ g_hat n θ i ω) (fun i ↦ u_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    {c_var η K_mom c_op : ℝ} (hc_var : 0 < c_var) (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hc_op_pos : 0 < c_op)
    (hmom_low : ∀ θ, c_var ≤ ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ 2 * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ 2 ∂P θ)
    (hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, X θ ω - f_P θ (Z θ ω)⟫_ℝ ^ 2 *
          ⟪b_Y p.1.2, Y θ ω - g_P θ (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    -- Equation (14) (`eq:degen`): uniform operator-norm non-degeneracy of `C_P`
    (heq14_degen : ∀ θ, c_op ≤
      ‖(ghcmPopCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω))
        (fun ω ↦ Y θ ω - g_P θ (Z θ ω))).op‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ X_seq i θ ω - f_hat n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ Y_seq i θ ω - g_hat n θ i ω
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |(P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} - α|))
      atTop (𝓝 0) := by
  intro ε_hat ξ_hat
  have ⟨hop_norm, hcov_cons⟩ := thm2_ghcm_asymptotic_normality_and_cov P emb_X b_X emb_Y b_Y
    hX_meas hY_meas hZ_meas hX_seq_meas hY_seq_meas hZ_seq_meas hfP_meas hgP_meas huP_meas
    hvP_meas hindep_sample hident_sample hCI hCI_seq hε_lp2 hξ_lp2 hε_ce hξ_ce hu_ce hv_ce
    hf_hat_meas hg_hat_meas hcond_i hcond_ii_f hcond_ii_g hc_var hη hK_mom hmom_low hint_mom
    hmom_high hcond_iv
  have hmFf : ∀ n θ,
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_seq k θ ω, Z_seq k θ ω)) inferInstance ≤ m₀ :=
    fun n θ ↦ (Measurable.of_eval fun k : Fin n ↦
      (hX_seq_meas k θ).prodMk (hZ_seq_meas k θ)).comap_le
  have hmFg : ∀ n θ,
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (Y_seq k θ ω, Z_seq k θ ω)) inferInstance ≤ m₀ :=
    fun n θ ↦ (Measurable.of_eval fun k : Fin n ↦
      (hY_seq_meas k θ).prodMk (hZ_seq_meas k θ)).comap_le
  have hε_hat_m : ∀ n θ i, Measurable (ε_hat n θ i) := fun n θ i ↦
    (hX_seq_meas i θ).sub (((hf_hat_meas n θ i).mono (hmFf n θ)).measurable)
  have hξ_hat_m : ∀ n θ i, Measurable (ξ_hat n θ i) := fun n θ i ↦
    (hY_seq_meas i θ).sub (((hg_hat_meas n θ i).mono (hmFg n θ)).measurable)
  let ε : Θ → Ω → H_X := fun θ ω ↦ X θ ω - f_P θ (Z θ ω)
  let ξ : Θ → Ω → H_Y := fun θ ω ↦ Y θ ω - g_P θ (Z θ ω)
  have hε_m : ∀ θ, Measurable (ε θ) := fun θ ↦ (hX_meas θ).sub ((hfP_meas θ).comp (hZ_meas θ))
  have hξ_m : ∀ θ, Measurable (ξ θ) := fun θ ↦ (hY_meas θ).sub ((hgP_meas θ).comp (hZ_meas θ))
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_m θ).aestronglyMeasurable (hξ_m θ).aestronglyMeasurable
      (hint_mom θ)
  have hK_zero : ∀ θ, ghcmExpCondCov (P θ) (ε θ) (ξ θ) = 0 := fun θ ↦ by
    have hξ0_ce : (P θ)[ξ θ | mZ.comap (Z θ)] =ᵐ[P θ] 0 := by
      have hid_YZ : IdentDistrib (fun ω ↦ (Y_seq 0 θ ω, Z_seq 0 θ ω))
          (fun ω ↦ (Y θ ω, Z θ ω)) (P θ) (P θ) :=
        (hident_sample 0 θ).comp measurable_snd
      have hξ0_lp2 : MemLp (fun ω ↦ Y_seq 0 θ ω - g_P θ (Z_seq 0 θ ω)) 2 (P θ) :=
        (hid_YZ.comp (measurable_fst.sub ((hgP_meas θ).comp measurable_snd))).memLp_iff.2
          (hξ_lp2 θ)
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq (hZ_meas θ).comap_le
        ((hξ_lp2 θ).integrable one_le_two) (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn)
        ?_ stronglyMeasurable_zero.aestronglyMeasurable
      intro s hs _
      rcases hs with ⟨B, hB, rfl⟩
      simp only [Pi.zero_apply, integral_zero]
      symm
      let φ_B : H_Y × Z₀ → H_Y := {p : H_Y × Z₀ | p.2 ∈ B}.indicator (fun p ↦ p.1 - g_P θ p.2)
      have hφ_m : Measurable φ_B :=
        (measurable_fst.sub ((hgP_meas θ).comp measurable_snd)).indicator (measurable_snd hB)
      have hid_eq : ∫ ω, φ_B (Y_seq 0 θ ω, Z_seq 0 θ ω) ∂P θ =
          ∫ ω, φ_B (Y θ ω, Z θ ω) ∂P θ := (hid_YZ.comp hφ_m).integral_eq
      have h1 : ∫ ω in Z θ ⁻¹' B, ξ θ ω ∂P θ = ∫ ω, φ_B (Y θ ω, Z θ ω) ∂P θ := by
        rw [← integral_indicator ((hZ_meas θ) hB)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hz : Z θ ω ∈ B <;> simp [Set.mem_preimage, φ_B, ξ, hz]
      have h2 : ∫ ω in Z_seq 0 θ ⁻¹' B, (Y_seq 0 θ ω - g_P θ (Z_seq 0 θ ω)) ∂P θ =
          ∫ ω, φ_B (Y_seq 0 θ ω, Z_seq 0 θ ω) ∂P θ := by
        rw [← integral_indicator ((hZ_seq_meas 0 θ) hB)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hz : Z_seq 0 θ ω ∈ B <;> simp [Set.mem_preimage, φ_B, hz]
      rw [h1, ← hid_eq, ← h2,
        ← setIntegral_condExp (hZ_seq_meas 0 θ).comap_le (hξ0_lp2.integrable one_le_two)
          ⟨B, hB, rfl⟩,
        setIntegral_congr_ae ((hZ_seq_meas 0 θ) hB) ((hξ_ce 0 θ).mono fun ω hω _ ↦ hω)]
      simp
    exact ghcmExpCondCov_eq_zero_of_condIndep (hX_meas θ) (hY_meas θ) (hZ_meas θ)
      (hfP_meas θ) (hgP_meas θ) (hCI θ) ((hξ_lp2 θ).integrable one_le_two) hξ0_ce
      ((hW_lp2 θ).integrable one_le_two)
  exact ghcm_uniform_level_of_asymptotic_normality_and_cov P emb_X b_X emb_Y b_Y
    (fun θ ↦ (hε_m θ).stronglyMeasurable) (fun θ ↦ (hξ_m θ).stronglyMeasurable)
    hε_hat_m hξ_hat_m hK_zero hη hK_mom hc_op_pos hint_mom hmom_high hcond_iv heq14_degen
    hop_norm hcov_cons hα0 hα1


end Papers.arxiv_2101_07108
