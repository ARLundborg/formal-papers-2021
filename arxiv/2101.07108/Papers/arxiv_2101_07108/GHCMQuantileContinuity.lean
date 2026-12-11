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

public import Papers.arxiv_2101_07108.GHCMStatisticAndGram
public import Papers.arxiv_2101_07108.UniformCdfAndSlutsky

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# GHCM Quantile Map Trace-Norm Continuity and Uniform Continuity (§C.2.1: Lemma 12)

Formalization of **Lemma 12 (`lem:uniform-convergence-of-quantile-map`, `article.tex:2954–2967`)**
of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with
Applications to Functional Data Analysis* (`arXiv:2101.07108v3`):

- `lemma12_quantile_map_trace_continuous`: trace-norm continuity of
  $\mathscr{C} \mapsto q_\alpha(\mathscr{C})$ on the positive trace-class cone.
- `lemma12_quantile_map_trace_uniformContinuousOn`: trace-norm uniform continuity of
  $\mathscr{C} \mapsto q_\alpha(\mathscr{C})$ on trace-norm bounded subsets with uniformly
  vanishing basis tail trace.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace lp

namespace Papers.arxiv_2101_07108

/-! ## 3. Lemma 12: Trace-Norm Continuity and Uniform Continuity of the Quantile Map
    (`article.tex:2954–2967`) -/

section Lemma12Helpers

private lemma quantileModulus_pos_of_zero_and_strictMonoOn_Ici {G : ℝ → ℝ}
    (hG : ProbabilityTheory.IsCdf G) (hG_cont : Continuous G)
    (hG_zero : ∀ t ≤ 0, G t = 0) (hG_strict : StrictMonoOn G (Set.Ici 0))
    {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    0 < ProbabilityTheory.quantileModulus G β ε := by
  rw [ProbabilityTheory.quantileModulus_apply]
  let q := ProbabilityTheory.genInvCdf G β
  have hGq : G q = β := hG.apply_genInvCdf hG_cont hβ0 hβ1
  have hq_pos : 0 < q := by
    by_contra hle
    have h0 := hG_zero q (not_lt.1 hle)
    linarith
  have hright : β < G (q + ε) := by
    rw [← hGq]
    exact hG_strict (Set.mem_Ici.2 hq_pos.le) (Set.mem_Ici.2 (by linarith)) (by linarith)
  have hleft : G (q - ε) < β := by
    by_cases hqε : 0 ≤ q - ε
    · rw [← hGq]
      exact hG_strict (Set.mem_Ici.2 hqε) (Set.mem_Ici.2 hq_pos.le) (by linarith)
    · rw [hG_zero (q - ε) (not_le.1 hqε).le]
      exact hβ0
  exact lt_min (sub_pos.2 hleft) (sub_pos.2 hright)

private lemma tendsto_kolmogorovCdfDist_of_boundedLipDist
    {ν_seq : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν_seq n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hconv : Tendsto (fun n : ℕ ↦ MeasureTheory.boundedLipDist (ν_seq n) ν) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf (ν_seq n))
        (ProbabilityTheory.cdf ν)) atTop (𝓝 0) := by
  let P : Unit → Measure ((ℕ → ℝ) × ℝ) :=
    fun _ ↦ (Measure.infinitePi ν_seq).prod ν
  have : ∀ u : Unit, IsProbabilityMeasure (P u) := fun _ ↦ inferInstance
  let X_seq : ℕ → Unit → (ℕ → ℝ) × ℝ → ℝ := fun n _ p ↦ p.1 n
  let X : Unit → (ℕ → ℝ) × ℝ → ℝ := fun _ p ↦ p.2
  have hXseq_meas : ∀ n u, Measurable (X_seq n u) :=
    fun n _ ↦ (measurable_pi_apply n).comp measurable_fst
  have hX_meas : ∀ u, Measurable (X u) := fun _ ↦ measurable_snd
  have hmap_seq : ∀ n : ℕ, (P ()).map (X_seq n ()) = ν_seq n := fun n ↦ by
    have h1 : (P ()).map (X_seq n ()) =
        ((P ()).map Prod.fst).map (fun f : ℕ → ℝ ↦ f n) :=
      (Measure.map_map (measurable_pi_apply n) measurable_fst).symm
    rw [h1, Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hmap_lim : (P ()).map (X ()) = ν := by
    change ((Measure.infinitePi ν_seq).prod ν).map Prod.snd = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have huac : IsUniformlyAbsCont P X ν := by
    intro ε hε
    refine ⟨ε, hε, fun B _ hB ↦ ?_⟩
    have hrange : (Set.range fun _ : Unit ↦ ((P ()).map (X ())).real B) = {ν.real B} := by
      ext r; simp [hmap_lim]
    rw [hrange, csSup_singleton, Measure.real_def]
    have hlt : (ν B).toReal < (ENNReal.ofReal ε).toReal :=
      (ENNReal.toReal_lt_toReal (measure_ne_top ν B) ENNReal.ofReal_ne_top).2 hB
    rwa [ENNReal.toReal_ofReal hε.le] at hlt
  have hdBL : UniformlyConvergesInDistrib P X_seq X := by
    unfold UniformlyConvergesInDistrib
    refine hconv.congr fun n ↦ ?_
    have hrange : (Set.range fun _ : Unit ↦ dBL (P ()) (X_seq n ()) (X ())) =
        {MeasureTheory.boundedLipDist (ν_seq n) ν} := by
      ext r; simp [dBL, hmap_seq n, hmap_lim]
    rw [hrange, csSup_singleton]
  have hcdf := (prop13_uniform_conv_cdf P (fun n u ↦ (hXseq_meas n u).aemeasurable)
    (fun u ↦ (hX_meas u).aemeasurable) huac).1 hdBL
  refine hcdf.congr fun n ↦ ?_
  have h1 : ∀ x : ℝ, (P ()).real {ω | X_seq n () ω ≤ x} = ProbabilityTheory.cdf (ν_seq n) x :=
    fun x ↦ by
      rw [← ProbabilityTheory.sublevelCdf_id (ν_seq n) x, ProbabilityTheory.sublevelCdf_apply,
        ← hmap_seq n, Measure.real_def, Measure.real_def]
      change ((P ()) (X_seq n () ⁻¹' Set.Iic x)).toReal =
        (((P ()).map (X_seq n ())) (Set.Iic x)).toReal
      rw [Measure.map_apply (hXseq_meas n ()) measurableSet_Iic]
  have h2 : ∀ x : ℝ, (P ()).real {ω | X () ω ≤ x} = ProbabilityTheory.cdf ν x :=
    fun x ↦ by
      rw [← ProbabilityTheory.sublevelCdf_id ν x, ProbabilityTheory.sublevelCdf_apply,
        ← hmap_lim, Measure.real_def, Measure.real_def]
      change ((P ()) (X () ⁻¹' Set.Iic x)).toReal = (((P ()).map (X ())) (Set.Iic x)).toReal
      rw [Measure.map_apply (hX_meas ()) measurableSet_Iic]
  have hrange : ∀ x : ℝ, (Set.range fun u : Unit ↦
      |(P u).real {ω | X_seq n u ω ≤ x} - (P u).real {ω | X u ω ≤ x}|) =
      {|ProbabilityTheory.cdf (ν_seq n) x - ProbabilityTheory.cdf ν x|} := fun x ↦ by
    ext y; simp [h1 x, h2 x]
  rw [ProbabilityTheory.kolmogorovCdfDist_def]
  congr 1; ext r; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    dsimp only
    rw [hrange x, csSup_singleton]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    dsimp only
    rw [hrange x, csSup_singleton]

private lemma hilbertGaussian_map_embedToSeqL2 {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H)
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive) :
    (hilbertGaussian (0 : H) C.op).map (embedToSeqL2 emb b).toContinuousLinearMap =
      hilbertGaussian (0 : SeqL2) (traceClassConjIsometry emb b C).op := by
  let J : H →L[ℝ] SeqL2 := (embedToSeqL2 emb b).toContinuousLinearMap
  have hC'_pos : (traceClassConjIsometry emb b C).op.IsPositive := by
    rw [traceClassConjIsometry_op]
    exact hC_pos.conj_adjoint J
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_hilbertGaussian 0 hC'_pos (traceClassConjIsometry emb b C).mem_traceClass t]
  have hcf_map : charFun ((hilbertGaussian (0 : H) C.op).map J) t =
      charFun (hilbertGaussian (0 : H) C.op) (ContinuousLinearMap.adjoint J t) := by
    rw [charFun_apply, charFun_apply, integral_map J.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← adjoint_inner_right J z t]
  rw [hcf_map, charFun_hilbertGaussian 0 hC_pos C.mem_traceClass]
  simp only [traceClassConjIsometry_op, ContinuousLinearMap.comp_apply, inner_zero_right]
  rw [← adjoint_inner_right J (C.op (ContinuousLinearMap.adjoint J t)) t]

private lemma hilbertGaussianNormSqLaw_conj {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H)
    {C : TraceClassOp H} (hC_pos : C.op.IsPositive) :
    hilbertGaussianNormSqLaw (traceClassConjIsometry emb b C).op =
      hilbertGaussianNormSqLaw C.op := by
  let J : H →L[ℝ] SeqL2 := (embedToSeqL2 emb b).toContinuousLinearMap
  have hmeas_sq : Measurable (fun z : SeqL2 ↦ ‖z‖ ^ 2) := by fun_prop
  rw [hilbertGaussianNormSqLaw, ← hilbertGaussian_map_embedToSeqL2 emb b hC_pos,
    Measure.map_map hmeas_sq J.measurable]
  rw [hilbertGaussianNormSqLaw]
  congr 1
  ext z
  simp [J, (embedToSeqL2 emb b).norm_map z]

private lemma hilbertGaussianNormSqQuantile_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    hilbertGaussianNormSqQuantile α (0 : H →L[ℝ] H) = 0 := by
  have hlaw : hilbertGaussianNormSqLaw (0 : H →L[ℝ] H) = Measure.dirac 0 := by
    have hmeas_sq : Measurable (fun z : H ↦ ‖z‖ ^ 2) := by fun_prop
    rw [hilbertGaussianNormSqLaw, hilbertGaussian_zero]
    ext s hs
    rw [Measure.map_apply hmeas_sq hs,
      Measure.dirac_apply' 0 (hmeas_sq hs),
      Measure.dirac_apply' 0 hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
  rw [hilbertGaussianNormSqQuantile, hlaw]
  let F := ProbabilityTheory.cdf (Measure.dirac (0 : ℝ))
  have hF : ProbabilityTheory.IsCdf F := ProbabilityTheory.isCdf_cdf _
  have h1α0 : 0 < 1 - α := sub_pos.2 hα1
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
  have hF_eval : ∀ x : ℝ, F x = if 0 ≤ x then 1 else 0 := fun x ↦ by
    change ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) x = _
    rw [← ProbabilityTheory.sublevelCdf_id (Measure.dirac (0 : ℝ)) x,
      ProbabilityTheory.sublevelCdf_apply, Measure.real_def]
    change ((Measure.dirac (0 : ℝ)) (Set.Iic x)).toReal = _
    rw [Measure.dirac_apply' 0 measurableSet_Iic]
    by_cases hx : 0 ≤ x <;> simp [hx]
  refine le_antisymm ?_ ?_
  · rw [hF.genInvCdf_le_iff h1α0 h1α1, hF_eval 0]
    simp [hα0.le]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hnot : ¬ (ProbabilityTheory.genInvCdf F (1 - α) ≤ -(ε / 2)) := by
      rw [hF.genInvCdf_le_iff h1α0 h1α1, hF_eval (-(ε / 2)),
        ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ -(ε / 2))]
      linarith
    linarith [not_le.1 hnot]

private lemma hilbertGaussianNormSqQuantile_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (C : H →L[ℝ] H) :
    0 ≤ hilbertGaussianNormSqQuantile α C := by
  let ν := hilbertGaussianNormSqLaw C
  have hF : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf ν) := ProbabilityTheory.isCdf_cdf ν
  have h1α0 : 0 < 1 - α := sub_pos.2 hα1
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hnot : ¬ (hilbertGaussianNormSqQuantile α C ≤ -(ε / 2)) := by
    rw [hilbertGaussianNormSqQuantile, hF.genInvCdf_le_iff h1α0 h1α1]
    have h0 : ProbabilityTheory.cdf ν (-(ε / 2)) = 0 := by
      have hmeas_sq : Measurable (fun z : H ↦ ‖z‖ ^ 2) := by fun_prop
      rw [← ProbabilityTheory.sublevelCdf_id ν (-(ε / 2)),
        ProbabilityTheory.sublevelCdf_apply, Measure.real_def]
      change (((hilbertGaussian (0 : H) C).map (fun z : H ↦ ‖z‖ ^ 2)) (Set.Iic (-(ε / 2)))).toReal =
        0
      rw [Measure.map_apply hmeas_sq measurableSet_Iic]
      have hemp : ((fun z : H ↦ ‖z‖ ^ 2) ⁻¹' Set.Iic (-(ε / 2))) = ∅ := by
        ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        linarith [sq_nonneg ‖z‖]
      simp [hemp]
    rw [h0]
    linarith
  linarith [not_le.1 hnot]

private lemma integral_norm_sq_hilbertGaussian_le_traceNorm
    {C : TraceClassOp SeqL2} (hC_pos : C.op.IsPositive) :
    ∫ z, ‖z‖ ^ 2 ∂(hilbertGaussian (0 : SeqL2) C.op) ≤ ‖C‖ := by
  let μ := hilbertGaussian (0 : SeqL2) C.op
  have hμ_lp : MemLp (id : SeqL2 → SeqL2) 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hrem0 := integral_norm_sub_headProj_sq_eq hμ_lp
    (integral_hilbertGaussian (0 : SeqL2) C.op) seqL2Basis 0
  have hP0 : ∀ x : SeqL2,
      basisHeadIncl seqL2Basis 0 (basisHeadProj seqL2Basis 0 x) = 0 := fun x ↦ by
    simp [basisHeadIncl_apply]
  have hcov_μ : covOp μ (id : SeqL2 → SeqL2) = C.op := by
    rw [covOp_eq_centeredCovarianceOperator hμ_lp, Measure.map_id,
      centeredCovarianceOperator_hilbertGaussian 0 hC_pos C.mem_traceClass]
  simp_rw [hP0, sub_zero, id_eq] at hrem0
  rw [hrem0, hcov_μ]
  simp_rw [zero_add]
  calc (∑' k : ℕ, ⟪C.op (seqL2Basis k), seqL2Basis k⟫_ℝ)
      ≤ ∑' k : ℕ, ‖⟪seqL2Basis k, C.op (seqL2Basis k)⟫_ℝ‖ := by
        have hsum_norm := summable_norm_inner_apply_of_mem_traceClass C.mem_traceClass seqL2Basis
        have hsum_diag : Summable (fun k : ℕ ↦ ⟪C.op (seqL2Basis k), seqL2Basis k⟫_ℝ) :=
          Summable.of_nonneg_of_le
            (fun k ↦ hC_pos.inner_nonneg_left (seqL2Basis k))
            (fun k ↦ by rw [real_inner_comm]; exact le_abs_self _) hsum_norm
        exact hsum_diag.tsum_le_tsum
          (fun k ↦ by rw [real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _) hsum_norm
    _ ≤ C.op.nuclearENorm.toReal :=
        tsum_norm_inner_apply_le_nuclearENorm C.mem_traceClass seqL2Basis
    _ = ‖C‖ := C.norm_eq_nuclearENorm.symm

private lemma hilbertGaussianNormSqQuantile_le_div_alpha
    {C : TraceClassOp SeqL2} (hC_pos : C.op.IsPositive)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε)
    (hnorm : ‖C‖ ≤ α * ε) :
    hilbertGaussianNormSqQuantile α C.op ≤ ε := by
  let μ := hilbertGaussian (0 : SeqL2) C.op
  let ν := hilbertGaussianNormSqLaw C.op
  have hF : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf ν) := ProbabilityTheory.isCdf_cdf ν
  have h1α0 : 0 < 1 - α := sub_pos.2 hα1
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
  rw [hilbertGaussianNormSqQuantile, hF.genInvCdf_le_iff h1α0 h1α1]
  have hμ_lp : MemLp (id : SeqL2 → SeqL2) 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hint_sq : Integrable (fun z : SeqL2 ↦ ‖z‖ ^ 2) μ :=
    hμ_lp.integrable_norm_pow (by norm_num)
  have hcdf_compl : 1 - ProbabilityTheory.cdf ν ε = μ.real {z : SeqL2 | ε < ‖z‖ ^ 2} := by
    have hcdf_eq : ProbabilityTheory.cdf ν ε = ν.real (Set.Iic ε) := by
      rw [← ProbabilityTheory.sublevelCdf_id ν ε, ProbabilityTheory.sublevelCdf_apply]; rfl
    have hcompl : (Set.Iic ε)ᶜ = Set.Ioi ε := Set.compl_Iic
    have h1 : ν.real (Set.Ioi ε) = 1 - ProbabilityTheory.cdf ν ε := by
      rw [hcdf_eq, ← hcompl, measureReal_compl measurableSet_Iic, probReal_univ]
    have hmeas_sq : Measurable (fun z : SeqL2 ↦ ‖z‖ ^ 2) := by fun_prop
    rw [← h1, Measure.real_def, Measure.real_def]
    change (((hilbertGaussian (0 : SeqL2) C.op).map (fun z : SeqL2 ↦ ‖z‖ ^ 2))
      (Set.Ioi ε)).toReal = _
    rw [Measure.map_apply hmeas_sq measurableSet_Ioi]
    rfl
  have htail_le : ε * μ.real {z : SeqL2 | ε < ‖z‖ ^ 2} ≤ ∫ z, ‖z‖ ^ 2 ∂μ := by
    have hmeas : MeasurableSet {z : SeqL2 | ε < ‖z‖ ^ 2} :=
      measurableSet_lt measurable_const ((continuous_pow 2).comp continuous_norm).measurable
    calc ε * μ.real {z : SeqL2 | ε < ‖z‖ ^ 2}
        = ∫ z, ε * ({z' : SeqL2 | ε < ‖z'‖ ^ 2}.indicator (1 : SeqL2 → ℝ) z) ∂μ := by
            rw [integral_const_mul, integral_indicator_one hmeas]
      _ ≤ ∫ z, ‖z‖ ^ 2 ∂μ := by
            refine integral_mono
              (((integrable_const (1 : ℝ)).indicator hmeas).const_mul ε) hint_sq fun z ↦ ?_
            by_cases hz : ε < ‖z‖ ^ 2
            · simp only [mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply, mul_one]; exact hz.le
            · simp only [mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem, mul_zero]
              exact sq_nonneg _
  have hchain : ε * (1 - ProbabilityTheory.cdf ν ε) ≤ α * ε := by
    rw [hcdf_compl]
    exact (htail_le.trans (integral_norm_sq_hilbertGaussian_le_traceNorm hC_pos)).trans hnorm
  have hle : 1 - ProbabilityTheory.cdf ν ε ≤ α := by
    nlinarith
  linarith

private lemma tendsto_hilbertGaussian_seqL2_of_traceNorm
    {u : ℕ → TraceClassOp SeqL2} {C : TraceClassOp SeqL2}
    (hu_pos : ∀ n, (u n).op.IsPositive) (hC_pos : C.op.IsPositive)
    (hu_lim : Tendsto u atTop (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ (hilbertGaussian (0 : SeqL2) (u n).op).toProbabilityMeasure)
      atTop (𝓝 (hilbertGaussian (0 : SeqL2) C.op).toProbabilityMeasure) := by
  let μ_fam : ℕ → Measure SeqL2 := fun n ↦ hilbertGaussian (0 : SeqL2) (u n).op
  let μ_lim : Measure SeqL2 := hilbertGaussian (0 : SeqL2) C.op
  obtain ⟨M, hM_pos, hM_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖u n‖ ≤ M := by
    have hbdd : Bornology.IsBounded (Set.range u) := hu_lim.cauchySeq.isBounded_range
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
    have h1 : dist (u n) 0 ≤ R := Metric.mem_closedBall.1 (hR ⟨n, rfl⟩)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  have hdiag_le : ∀ (T : TraceClassOp SeqL2) (K : ℕ),
      (∑' k : ℕ, |⟪T.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ|) ≤ ‖T‖ := fun T K ↦ by
    have hsum_all := summable_norm_inner_apply_of_mem_traceClass T.mem_traceClass seqL2Basis
    have hshift_le :
        (∑' k : ℕ, ‖⟪seqL2Basis (K + k), T.op (seqL2Basis (K + k))⟫_ℝ‖) ≤
          ∑' j : ℕ, ‖⟪seqL2Basis j, T.op (seqL2Basis j)⟫_ℝ‖ := by
      have h1 : (fun k : ℕ ↦ ‖⟪seqL2Basis (K + k), T.op (seqL2Basis (K + k))⟫_ℝ‖) =
          fun k : ℕ ↦ ‖⟪seqL2Basis (k + K), T.op (seqL2Basis (k + K))⟫_ℝ‖ := by
        ext k; rw [Nat.add_comm]
      rw [h1, ← hsum_all.sum_add_tsum_nat_add K]
      linarith [Finset.sum_nonneg (s := Finset.range K)
        (fun j _ ↦ norm_nonneg ⟪seqL2Basis j, T.op (seqL2Basis j)⟫_ℝ)]
    have heq : (fun k : ℕ ↦ |⟪T.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ|) =
        fun k : ℕ ↦ ‖⟪seqL2Basis (K + k), T.op (seqL2Basis (K + k))⟫_ℝ‖ := by
      ext k; rw [real_inner_comm, Real.norm_eq_abs]
    rw [heq]
    exact (hshift_le.trans
      (tsum_norm_inner_apply_le_nuclearENorm T.mem_traceClass seqL2Basis)).trans_eq
      T.norm_eq_nuclearENorm.symm
  let τ : ℕ → ℝ := fun K ↦
    sSup (Set.range fun n : ℕ ↦ ∑' k : ℕ, ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ)
  have hτ_bdd : ∀ K : ℕ, BddAbove
      (Set.range fun n : ℕ ↦ ∑' k : ℕ, ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) :=
    fun K ↦ ⟨M, by
      rintro _ ⟨n, rfl⟩
      have hsum_abs : Summable
          (fun k : ℕ ↦ |⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ|) := by
        have h1 := summable_norm_inner_apply_of_mem_traceClass (u n).mem_traceClass seqL2Basis
        have h2 := (summable_nat_add_iff K).2 h1
        exact h2.congr fun k ↦ by rw [Nat.add_comm, real_inner_comm, Real.norm_eq_abs]
      have hsum_nn : Summable
          (fun k : ℕ ↦ ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) :=
        Summable.of_nonneg_of_le (fun k ↦ (hu_pos n).inner_nonneg_left _)
          (fun _ ↦ le_abs_self _) hsum_abs
      exact ((hsum_nn.tsum_le_tsum (fun _ ↦ le_abs_self _) hsum_abs).trans
        (hdiag_le (u n) K)).trans (hM_bd n)⟩
  have hτ_nn : ∀ K : ℕ, 0 ≤ τ K := fun K ↦
    Real.sSup_nonneg (by
      rintro _ ⟨n, rfl⟩
      exact tsum_nonneg fun k ↦ (hu_pos n).inner_nonneg_left _)
  have hsingle_tail : ∀ (T : TraceClassOp SeqL2), T.op.IsPositive →
      Tendsto (fun K : ℕ ↦ ∑' k : ℕ, ⟪T.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ)
        atTop (𝓝 0) := fun T hT_pos ↦ by
    have hsum_norm := summable_norm_inner_apply_of_mem_traceClass T.mem_traceClass seqL2Basis
    have hsum : Summable (fun j : ℕ ↦ ⟪T.op (seqL2Basis j), seqL2Basis j⟫_ℝ) :=
      Summable.of_nonneg_of_le (fun j ↦ hT_pos.inner_nonneg_left _)
        (fun j ↦ by rw [real_inner_comm]; exact le_abs_self _) hsum_norm
    have h1 : ∀ K : ℕ, (∑' k : ℕ, ⟪T.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) =
        (∑' j : ℕ, ⟪T.op (seqL2Basis j), seqL2Basis j⟫_ℝ) -
          ∑ j ∈ Finset.range K, ⟪T.op (seqL2Basis j), seqL2Basis j⟫_ℝ := fun K ↦ by
      have heq := hsum.sum_add_tsum_nat_add K
      have hcomm : (∑' k : ℕ, ⟪T.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) =
          ∑' k : ℕ, ⟪T.op (seqL2Basis (k + K)), seqL2Basis (k + K)⟫_ℝ :=
        tsum_congr fun k ↦ by rw [Nat.add_comm]
      rw [hcomm]; linarith
    simp_rw [h1]
    have hsub := (tendsto_const_nhds
      (x := ∑' j : ℕ, ⟪T.op (seqL2Basis j), seqL2Basis j⟫_ℝ)).sub hsum.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_lim (ε / 3) (by positivity)
    have hC_ev := (Metric.tendsto_nhds.1 (hsingle_tail C hC_pos)) (ε / 3) (by positivity)
    have hfin_ev : ∀ᶠ K : ℕ in atTop, ∀ n ∈ Finset.range N,
        (∑' k : ℕ, ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) ≤ ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro n _
      filter_upwards [(Metric.tendsto_nhds.1 (hsingle_tail (u n) (hu_pos n)))
        (ε / 2) (half_pos hε)] with K hK
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun _ ↦ (hu_pos n).inner_nonneg_left _)] at hK
      exact hK.le
    filter_upwards [hC_ev, hfin_ev] with K hKC hKfin
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hτ_nn K)]
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun _ ↦ hC_pos.inner_nonneg_left _)] at hKC
    have hle : τ K ≤ 2 * (ε / 3) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      by_cases hnN : n < N
      · linarith [hKfin n (Finset.mem_range.2 hnN)]
      · have hdist : ‖u n - C‖ < ε / 3 := by
          simpa only [dist_eq_norm] using hN n (not_lt.1 hnN)
        have hsum_C : Summable (fun k : ℕ ↦ ⟪C.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) := by
          have h1 := summable_norm_inner_apply_of_mem_traceClass C.mem_traceClass seqL2Basis
          have h2 := (summable_nat_add_iff K).2 h1
          exact Summable.of_nonneg_of_le (fun _ ↦ hC_pos.inner_nonneg_left _)
            (fun _ ↦ le_abs_self _)
            (h2.congr fun k ↦ by rw [Nat.add_comm, real_inner_comm, Real.norm_eq_abs])
        have hsum_diff : Summable
            (fun k : ℕ ↦ |⟪((u n - C).op) (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ|) := by
          have h1 := summable_norm_inner_apply_of_mem_traceClass (u n - C).mem_traceClass seqL2Basis
          have h2 := (summable_nat_add_iff K).2 h1
          exact h2.congr fun k ↦ by rw [Nat.add_comm, real_inner_comm, Real.norm_eq_abs]
        have hsum_un : Summable
            (fun k : ℕ ↦ ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) := by
          have h1 := summable_norm_inner_apply_of_mem_traceClass (u n).mem_traceClass seqL2Basis
          have h2 := (summable_nat_add_iff K).2 h1
          exact Summable.of_nonneg_of_le (fun _ ↦ (hu_pos n).inner_nonneg_left _)
            (fun _ ↦ le_abs_self _)
            (h2.congr fun k ↦ by rw [Nat.add_comm, real_inner_comm, Real.norm_eq_abs])
        calc (∑' k : ℕ, ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ)
            ≤ ∑' k : ℕ, (|⟪((u n - C).op) (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ| +
                ⟪C.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) := by
              refine hsum_un.tsum_le_tsum (fun k ↦ ?_) (hsum_diff.add hsum_C)
              have hpt : ⟪(u n).op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ =
                  ⟪((u n - C).op) (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ +
                    ⟪C.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ := by
                rw [TraceClassOp.op_sub, sub_apply, inner_sub_left]; ring
              linarith [le_abs_self ⟪((u n - C).op) (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ]
          _ = (∑' k : ℕ, |⟪((u n - C).op) (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ|) +
                (∑' k : ℕ, ⟪C.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) :=
              hsum_diff.tsum_add hsum_C
          _ ≤ ‖u n - C‖ + (∑' k : ℕ, ⟪C.op (seqL2Basis (K + k)), seqL2Basis (K + k)⟫_ℝ) :=
              add_le_add (hdiag_le (u n - C) K) le_rfl
          _ ≤ 2 * (ε / 3) := by linarith
    linarith
  have htight : IsTightMeasureFamily μ_fam := by
    refine isTightMeasureFamily_of_trace_and_tail seqL2Basis μ_fam hM_pos hτ_nn hτ_lim
      (fun n ↦ (IsGaussian.memLp_two_id (μ := μ_fam n)).integrable_norm_pow (by norm_num))
      (fun n ↦ (integral_norm_sq_hilbertGaussian_le_traceNorm (hu_pos n)).trans (hM_bd n))
      (fun n K ↦ ?_)
    have hμ_lp : MemLp (id : SeqL2 → SeqL2) 2 (μ_fam n) := IsGaussian.memLp_two_id (μ := μ_fam n)
    have hremK := integral_norm_sub_headProj_sq_eq hμ_lp
      (integral_hilbertGaussian (0 : SeqL2) (u n).op) seqL2Basis K
    have hcov_μ : covOp (μ_fam n) (id : SeqL2 → SeqL2) = (u n).op := by
      rw [covOp_eq_centeredCovarianceOperator hμ_lp, Measure.map_id,
        centeredCovarianceOperator_hilbertGaussian 0 (hu_pos n) (u n).mem_traceClass]
    simp only [id_eq] at hremK
    rw [hremK, hcov_μ]
    exact le_csSup (hτ_bdd K) ⟨n, rfl⟩
  rw [MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist]
  simp only [Measure.coe_toProbabilityMeasure]
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n : ℕ in atTop, ε ≤ MeasureTheory.boundedLipDist (μ_fam n) μ_lim :=
    hfreq.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)] at hn
  obtain ⟨m, hm_mono, hm_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hrc := (isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily μ_fam).1 htight
  obtain ⟨φ, ν, hφ_mono, hweak⟩ := hrc m
  have hν_eq : (ν : Measure SeqL2) = μ_lim := by
    apply Measure.ext_of_charFun
    ext t
    have hcf_weak : Tendsto (fun j : ℕ ↦ charFun (μ_fam (m (φ j))) t) atTop
        (𝓝 (charFun (ν : Measure SeqL2) t)) := by
      let cos_bcf : BoundedContinuousFunction SeqL2 ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun z : SeqL2 ↦ Real.cos ⟪z, t⟫_ℝ,
            Real.continuous_cos.comp (Continuous.inner continuous_id continuous_const)⟩
          2 (fun x y ↦ by
            calc dist (Real.cos ⟪x, t⟫_ℝ) (Real.cos ⟪y, t⟫_ℝ)
                ≤ |Real.cos ⟪x, t⟫_ℝ| + |Real.cos ⟪y, t⟫_ℝ| := by
                  rw [Real.dist_eq]; exact abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              _ = 2 := by ring)
      let sin_bcf : BoundedContinuousFunction SeqL2 ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun z : SeqL2 ↦ Real.sin ⟪z, t⟫_ℝ,
            Real.continuous_sin.comp (Continuous.inner continuous_id continuous_const)⟩
          2 (fun x y ↦ by
            calc dist (Real.sin ⟪x, t⟫_ℝ) (Real.sin ⟪y, t⟫_ℝ)
                ≤ |Real.sin ⟪x, t⟫_ℝ| + |Real.sin ⟪y, t⟫_ℝ| := by
                  rw [Real.dist_eq]; exact abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              _ = 2 := by ring)
      have hcos_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) cos_bcf
      have hsin_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) sin_bcf
      simp only [Measure.coe_toProbabilityMeasure] at hcos_lim hsin_lim
      have hexp_eq : ∀ (ρ : Measure SeqL2) [IsProbabilityMeasure ρ],
          charFun ρ t =
            Complex.ofReal (∫ z, cos_bcf z ∂ρ) +
              Complex.ofReal (∫ z, sin_bcf z ∂ρ) * Complex.I := by
        intro ρ _
        rw [charFun_apply]
        have hpt : ∀ z : SeqL2,
            Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I) =
              (cos_bcf z : ℂ) + (sin_bcf z : ℂ) * Complex.I :=
          fun z ↦ Complex.exp_mul_I (⟪z, t⟫_ℝ : ℂ) |>.trans (by simp [cos_bcf, sin_bcf])
        simp_rw [hpt]
        have hcos_int : Integrable (fun z : SeqL2 ↦ (cos_bcf z : ℂ)) ρ :=
          (cos_bcf.integrable (μ := ρ)).ofReal
        have hsin_int : Integrable (fun z : SeqL2 ↦ (sin_bcf z : ℂ) * Complex.I) ρ :=
          (sin_bcf.integrable (μ := ρ)).ofReal.mul_const Complex.I
        rw [integral_add hcos_int hsin_int, integral_mul_const,
          integral_complex_ofReal, integral_complex_ofReal]
      simp_rw [hexp_eq]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hcos_lim).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsin_lim).mul_const Complex.I)
    have hcf_op : Tendsto (fun j : ℕ ↦ charFun (μ_fam (m (φ j))) t) atTop
        (𝓝 (charFun μ_lim t)) := by
      have hsub_lim : Tendsto (fun j : ℕ ↦ u (m (φ j))) atTop (𝓝 C) :=
        hu_lim.comp (hm_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
      have hquad : Tendsto (fun j : ℕ ↦ ⟪(u (m (φ j))).op t, t⟫_ℝ) atTop
          (𝓝 ⟪C.op t, t⟫_ℝ) := by
        have hclm := (((ContinuousLinearMap.apply ℝ SeqL2 t).comp
          TraceClassOp.toCLM).continuous.tendsto C).comp hsub_lim
        exact (Continuous.inner continuous_id (continuous_const (y := t))).continuousAt.tendsto.comp
          hclm
      have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hquad).div_const (2 : ℂ)).neg))
      refine hexp.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
      · dsimp only [Function.comp_apply, μ_fam]
        rw [charFun_hilbertGaussian 0 (hu_pos _) (u _).mem_traceClass t]
        simp [sub_eq_add_neg]
      · rw [charFun_hilbertGaussian 0 hC_pos C.mem_traceClass t]
        simp [sub_eq_add_neg]
    exact tendsto_nhds_unique hcf_weak hcf_op
  have hdBL_lim : Tendsto (fun j : ℕ ↦ MeasureTheory.boundedLipDist (μ_fam (m (φ j))) μ_lim)
      atTop (𝓝 0) := by
    have h1 := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.1 hweak
    simpa only [hν_eq, Measure.coe_toProbabilityMeasure] using h1
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_nhds.1 hdBL_lim ε hε).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)] at hJ₀
  linarith [hm_ge (φ J₀)]

end Lemma12Helpers

/-- **Lemma 12, Part 1 (`lem:uniform-convergence-of-quantile-map`, `article.tex:2954–2965`)**: for
every $\alpha \in (0, 1)$, the $(1 - \alpha)$-quantile map
$\mathscr{C} \mapsto q_\alpha(\mathscr{C})$ of the $\lVert \mathcal{N}(0, \mathscr{C}) \rVert^2$
distribution is continuous in trace norm on the positive trace-class cone
$\{\mathscr{C} \in \mathrm{TC}(\mathcal{H}) : \mathscr{C} \ge 0\}$. -/
theorem lemma12_quantile_map_trace_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (fun C : TraceClassOp H ↦ hilbertGaussianNormSqQuantile α C.op)
      {C : TraceClassOp H | C.op.IsPositive} := by
  obtain ⟨κ, emb, ⟨b⟩⟩ := exists_hilbertBasis_embedding_nat H
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u_sub C_sub hu_lim
  let u : ℕ → TraceClassOp SeqL2 := fun n ↦ traceClassConjIsometry emb b (u_sub n).1
  let C : TraceClassOp SeqL2 := traceClassConjIsometry emb b C_sub.1
  have hu_pos : ∀ n : ℕ, (u n).op.IsPositive := fun n ↦ by
    rw [traceClassConjIsometry_op]
    exact (u_sub n).2.conj_adjoint _
  have hC_pos : C.op.IsPositive := by
    rw [traceClassConjIsometry_op]
    exact C_sub.2.conj_adjoint _
  have hu_conv : Tendsto u atTop (𝓝 C) :=
    (traceClassConjIsometry emb b).continuous.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu_lim)
  have hq_u : ∀ n : ℕ,
      hilbertGaussianNormSqQuantile α (u_sub n).1.op =
        hilbertGaussianNormSqQuantile α (u n).op := fun n ↦ by
    dsimp only [u, hilbertGaussianNormSqQuantile]
    rw [hilbertGaussianNormSqLaw_conj emb b (u_sub n).2]
  have hq_C :
      hilbertGaussianNormSqQuantile α C_sub.1.op =
        hilbertGaussianNormSqQuantile α C.op := by
    dsimp only [C, hilbertGaussianNormSqQuantile]
    rw [hilbertGaussianNormSqLaw_conj emb b C_sub.2]
  change Tendsto (fun n : ℕ ↦ hilbertGaussianNormSqQuantile α (u_sub n).1.op) atTop
    (𝓝 (hilbertGaussianNormSqQuantile α C_sub.1.op))
  simp_rw [hq_u, hq_C]
  by_cases hC0 : C = 0
  · rw [hC0]
    rw [TraceClassOp.op_zero, hilbertGaussianNormSqQuantile_zero hα0 hα1, Metric.tendsto_nhds]
    intro ε hε
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) := by
      simpa [hC0] using hu_conv.norm
    filter_upwards [(Metric.tendsto_nhds.1 hnorm_lim) (α * (ε / 2)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (hilbertGaussianNormSqQuantile_nonneg hα0 hα1 (u n).op)]
    exact (hilbertGaussianNormSqQuantile_le_div_alpha (hu_pos n) hα0 hα1 (half_pos hε) hn.le)
      |>.trans_lt (half_lt_self hε)
  · have hCop_ne : C.op ≠ 0 := fun h ↦ hC0 (TraceClassOp.ext_op h)
    have hweak := tendsto_hilbertGaussian_seqL2_of_traceNorm hu_pos hC_pos hu_conv
    have hcont_sq : Continuous (fun z : SeqL2 ↦ ‖z‖ ^ 2) := by fun_prop
    have hnorm_weak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hcont_sq
    have hdBL : Tendsto (fun n : ℕ ↦
        MeasureTheory.boundedLipDist (hilbertGaussianNormSqLaw (u n).op)
          (hilbertGaussianNormSqLaw C.op)) atTop (𝓝 0) := by
      have h1 := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.1 hnorm_weak
      simpa [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        hilbertGaussianNormSqLaw] using h1
    have : NullSingletonClass (hilbertGaussianNormSqLaw C.op) :=
      ProbabilityTheory.nullSingletonClass_map_norm_sq_hilbertGaussian hC_pos C.mem_traceClass
        hCop_ne
    have hkol := tendsto_kolmogorovCdfDist_of_boundedLipDist hdBL
    let G := ProbabilityTheory.cdf (hilbertGaussianNormSqLaw C.op)
    have hG : ProbabilityTheory.IsCdf G := ProbabilityTheory.isCdf_cdf _
    have hG_cont : Continuous G :=
      ProbabilityTheory.continuous_cdf_map_norm_sq_hilbertGaussian hC_pos C.mem_traceClass hCop_ne
    have hG_zero : ∀ t ≤ 0, G t = 0 := fun t ht ↦
      ProbabilityTheory.cdf_map_norm_sq_hilbertGaussian_of_le_zero hC_pos C.mem_traceClass hCop_ne
        ht
    have hG_strict : StrictMonoOn G (Set.Ici 0) :=
      ProbabilityTheory.strictMonoOn_cdf_map_norm_sq_hilbertGaussian hC_pos C.mem_traceClass hCop_ne
    have h1α0 : 0 < 1 - α := sub_pos.2 hα1
    have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmod_pos : 0 < ProbabilityTheory.quantileModulus G (1 - α) (ε / 2) :=
      quantileModulus_pos_of_zero_and_strictMonoOn_Ici hG hG_cont hG_zero hG_strict h1α0 h1α1
        (half_pos hε)
    filter_upwards [hkol.eventually (gt_mem_nhds hmod_pos)] with n hn
    rw [Real.dist_eq]
    exact ((ProbabilityTheory.isCdf_cdf (hilbertGaussianNormSqLaw (u n).op))
      |>.abs_genInvCdf_sub_le_of_kolmogorovCdfDist_lt hG h1α0 hn).trans_lt (half_lt_self hε)

section Lemma12Compactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isClosed_posTraceClassCone :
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

private lemma exists_positive_sqrt_hilbertSchmidt {C : TraceClassOp H} (hC : C.op.IsPositive) :
    ∃ S : H →L[ℝ] H, S.IsHilbertSchmidt ∧ IsSelfAdjoint S ∧ S ∘L S = C.op ∧
      ∀ x : H, ‖S x‖ ^ 2 = ⟪C.op x, x⟫_ℝ := by
  obtain ⟨s, b, lam, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (C.op.isCompactOperator_of_nuclearENorm_ne_top C.nuclearENorm_lt_top.ne) hC.isSymmetric
  have hC_apply : ∀ i : s, C.op (b i) = lam i • b i :=
    fun i ↦ congrFun hb_coe i ▸ (hev i).apply_eq_smul
  have hlam_nn : ∀ i : s, 0 ≤ lam i := fun i ↦ by
    have hi := hC.inner_nonneg_left (b i)
    rw [hC_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    linarith
  have hlam_sum : Summable lam := by
    refine (summable_norm_inner_apply_of_mem_traceClass C.mem_traceClass b).congr fun i ↦ ?_
    rw [hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (hlam_nn i)]
  have hmem : Memℓp (fun i : s ↦ Real.sqrt (lam i) • b i) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hlam_sum.congr fun i ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), b.orthonormal.1 i, mul_one,
      Real.sq_sqrt (hlam_nn i)]
  let fcol : ℓ^2(s, H) := ⟨fun i : s ↦ Real.sqrt (lam i) • b i, hmem⟩
  let S : H →L[ℝ] H := b.columnOperator fcol
  have hS_basis : ∀ i : s, S (b i) = Real.sqrt (lam i) • b i :=
    fun i ↦ b.columnOperator_apply_self fcol i
  have hS_hs : S.IsHilbertSchmidt := by
    rw [S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]
    exact (S.hilbertSchmidtEnergy_ne_top_iff_memℓp b).2 (by simpa [S, fcol] using hmem)
  have hS_sa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hx := ((b.hasSum_columnOperator_apply fcol x).mapL (innerSL ℝ y))
    have hy := ((b.hasSum_columnOperator_apply fcol y).mapL (innerSL ℝ x))
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    rw [real_inner_comm y (S x)]
    refine hx.unique (hy.congr_fun fun i ↦ ?_)
    dsimp only [fcol, Function.comp_apply, innerSL_apply_apply]
    rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm y (b i), real_inner_comm x (b i)]
    ring
  have hS_sq_op : S ∘L S = C.op := by
    have hSC_basis : ∀ i : s, (S ∘L S) (b i) = C.op (b i) := fun i ↦ by
      rw [ContinuousLinearMap.comp_apply, hS_basis i, map_smul, hS_basis i,
        smul_smul, Real.mul_self_sqrt (hlam_nn i), hC_apply i]
    ext x
    have h1 := (b.hasSum_repr x).mapL (S ∘L S)
    have h2 := (b.hasSum_repr x).mapL C.op
    have hpt : ∀ i : s, (S ∘L S) ((b.repr x i) • b i) = C.op ((b.repr x i) • b i) := fun i ↦ by
      rw [map_smul, map_smul, hSC_basis i]
    exact h1.unique (h2.congr_fun hpt)
  refine ⟨S, hS_hs, hS_sa, hS_sq_op, fun x ↦ ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left S, hS_sa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, hS_sq_op]

end Lemma12Compactness

/-- **Lemma 12, Part 2 (`lem:uniform-convergence-of-quantile-map`, `article.tex:2956–2967`)**: for
every $\alpha \in (0, 1)$, if $\mathcal{C} \subseteq \{\mathscr{C} \in \mathrm{TC}(\mathcal{H}) :
\mathscr{C} \ge 0\}$ is trace-norm bounded and satisfies
$\lim_{K \to \infty} \sup_{\mathscr{C} \in \mathcal{C}} \sum_{k \ge K}
\langle \mathscr{C} e_k, e_k \rangle = 0$ for an orthonormal basis $(e_k)_{k \in \mathbb{N}}$ of
$\mathcal{H}$, then $\mathscr{C} \mapsto q_\alpha(\mathscr{C})$ is uniformly continuous in trace
norm on $\mathcal{C}$. -/
theorem lemma12_quantile_map_trace_uniformContinuousOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (e : HilbertBasis ℕ ℝ H)
    {𝒞 : Set (TraceClassOp H)}
    (h𝒞_pos : ∀ C ∈ 𝒞, C.op.IsPositive)
    (h𝒞_bdd : Bornology.IsBounded 𝒞)
    (htail : Tendsto (fun K : ℕ ↦
      sSup (Set.range fun C : 𝒞 ↦ ∑' k : ℕ, ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ)) atTop (𝓝 0)) :
    UniformContinuousOn (fun C : TraceClassOp H ↦ hilbertGaussianNormSqQuantile α C.op) 𝒞 := by
  obtain ⟨M, hM_pos, hM_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ C ∈ 𝒞, ‖C‖ ≤ M := by
    obtain ⟨R, hR⟩ := h𝒞_bdd.subset_closedBall 0
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun C hC ↦ ?_⟩
    have h1 : dist C 0 ≤ R := Metric.mem_closedBall.1 (hR hC)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 1)
  have htot : TotallyBounded 𝒞 := by
    by_cases h𝒞_ne : 𝒞.Nonempty
    · have : Nonempty 𝒞 := h𝒞_ne.to_subtype
      rw [Metric.totallyBounded_iff]
      intro ε hε
      let P_proj : ℕ → H →L[ℝ] H := fun K ↦ basisHeadIncl e K ∘L basisHeadProj e K
      have hP_apply : ∀ K x, P_proj K x = ∑ i ∈ Finset.range K, ⟪x, e i⟫_ℝ • e i := fun K x ↦ by
        simp only [P_proj, ContinuousLinearMap.comp_apply, basisHeadIncl_apply,
          ← Fin.sum_univ_eq_sum_range, basisHeadProj_apply_ofLp]
      have hP_sa : ∀ K, IsSelfAdjoint (P_proj K) := fun K ↦ by
        rw [isSelfAdjoint_iff_isSymmetric]; intro x y
        simp only [coe_coe, hP_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (e i) y]; ring
      have hP_basis : ∀ K k, P_proj K (e k) = if k < K then e k else 0 := fun K k ↦ by
        rw [hP_apply]
        by_cases hk : k < K
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k
            (fun i _ hik ↦ by rw [orthonormal_iff_ite.1 e.orthonormal]; simp [Ne.symm hik])
            (fun hnot ↦ (hnot (Finset.mem_range.2 hk)).elim)]
          have h1 : ⟪e k, e k⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
          rw [h1, one_smul]
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : k ≠ i := by have := Finset.mem_range.1 hi; omega
          rw [orthonormal_iff_ite.1 e.orthonormal]; simp [hne]
      have hP_norm : ∀ K, ‖P_proj K‖ ≤ 1 := fun K ↦ by
        refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul]
        have hsq : ‖P_proj K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have ha : ‖P_proj K x‖ ^ 2 = ∑ k ∈ Finset.range K, ⟪x, e k⟫_ℝ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            nth_rw 1 [hP_apply]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [inner_smul_left, RCLike.conj_to_real, ← adjoint_inner_left (P_proj K),
              (hP_sa K).adjoint_eq, hP_basis, ite_eq_left (Finset.mem_range.1 hi),
              real_inner_comm (e i) x, sq]
          have hb : HasSum (fun k : ℕ ↦ ⟪x, e k⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
            simpa only [real_inner_comm x (e _), ← sq, real_inner_self_eq_norm_sq] using
              e.hasSum_inner_mul_inner x x
          rw [ha]
          exact (Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _) hb.summable)
            |>.trans_eq hb.tsum_eq
        nlinarith [norm_nonneg (P_proj K x), norm_nonneg x]
      let η : ℝ := (ε / (8 * Real.sqrt M)) ^ 2
      have hη_pos : 0 < η := by positivity
      obtain ⟨K, hK_tail⟩ := ((Metric.tendsto_nhds.1 htail) η hη_pos).exists
      have hτ_bdd : BddAbove
          (Set.range fun C : 𝒞 ↦ ∑' k : ℕ, ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨C, rfl⟩
        have hsum_all := summable_norm_inner_apply_of_mem_traceClass C.1.mem_traceClass e
        have hsum_shift : Summable (fun k : ℕ ↦ ‖⟪e (K + k), C.1.op (e (K + k))⟫_ℝ‖) :=
          ((summable_nat_add_iff K).2 hsum_all).congr fun k ↦ by rw [Nat.add_comm]
        have hsum_nn : Summable (fun k : ℕ ↦ ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ) :=
          Summable.of_nonneg_of_le (fun _ ↦ (h𝒞_pos C.1 C.2).inner_nonneg_left _)
            (fun k ↦ by rw [real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _) hsum_shift
        have h1 : (∑' k : ℕ, ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ) ≤
            ∑' j : ℕ, ‖⟪e j, C.1.op (e j)⟫_ℝ‖ := by
          calc (∑' k : ℕ, ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ)
              ≤ ∑' k : ℕ, ‖⟪e (k + K), C.1.op (e (k + K))⟫_ℝ‖ := by
                refine hsum_nn.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff K).2 hsum_all)
                rw [Nat.add_comm, real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _
            _ ≤ ∑' j : ℕ, ‖⟪e j, C.1.op (e j)⟫_ℝ‖ := by
                rw [← hsum_all.sum_add_tsum_nat_add K]
                linarith [Finset.sum_nonneg (s := Finset.range K)
                  (fun j _ ↦ norm_nonneg ⟪e j, C.1.op (e j)⟫_ℝ)]
        exact (h1.trans (tsum_norm_inner_apply_le_nuclearENorm C.1.mem_traceClass e)).trans
          (C.1.norm_eq_nuclearENorm.symm.trans_le (hM_bd C.1 C.2))
      have hτ_nn : 0 ≤ sSup
          (Set.range fun C : 𝒞 ↦ ∑' k : ℕ, ⟪C.1.op (e (K + k)), e (K + k)⟫_ℝ) :=
        Real.sSup_nonneg (by
          rintro _ ⟨C, rfl⟩
          exact tsum_nonneg fun _ ↦ (h𝒞_pos C.1 C.2).inner_nonneg_left _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_nn] at hK_tail
      let Φ : (Fin K × Fin K → ℝ) →L[ℝ] TraceClassOp H :=
        ∑ p : Fin K × Fin K,
          (ContinuousLinearMap.proj p).smulRight (tcOuter (e p.2.1) (e p.1.1))
      let B_fin : Set (Fin K × Fin K → ℝ) := Metric.closedBall 0 M
      have hB_tot : TotallyBounded (Φ '' B_fin) :=
        (isCompact_closedBall (0 : Fin K × Fin K → ℝ) M).totallyBounded.image Φ.uniformContinuous
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hB_tot (ε / 2) (half_pos hε)
      refine ⟨t, ht_fin, fun C hC ↦ ?_⟩
      let a : Fin K × Fin K → ℝ := fun p ↦ ⟪e p.1.1, C.op (e p.2.1)⟫_ℝ
      have ha_mem : a ∈ B_fin := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine pi_norm_le_iff_of_nonneg hM_pos.le |>.2 fun p ↦ ?_
        rw [Real.norm_eq_abs]
        calc |⟪e p.1.1, C.op (e p.2.1)⟫_ℝ|
            ≤ ‖e p.1.1‖ * ‖C.op (e p.2.1)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖C.op‖ * ‖e p.2.1‖) := by
              rw [e.orthonormal.1]
              exact mul_le_mul_of_nonneg_left (C.op.le_opNorm _) zero_le_one
          _ ≤ ‖C‖ := by rw [e.orthonormal.1, mul_one, one_mul]; exact C.norm_op_le
          _ ≤ M := hM_bd C hC
      have hΦa_op : (Φ a).op = P_proj K ∘L C.op ∘L P_proj K := by
        ext x
        have hL : (Φ a).op x =
            ∑ i : Fin K, ∑ j : Fin K, (⟪e i.1, C.op (e j.1)⟫_ℝ * ⟪e j.1, x⟫_ℝ) • e i.1 := by
          simp only [Φ, sum_apply, smulRight_apply, proj_apply, TraceClassOp.op_sum,
            TraceClassOp.op_smul, tcOuter_op_apply, smul_apply, smul_smul, a]
          rw [Fintype.sum_prod_type]
        have hR : (P_proj K ∘L C.op ∘L P_proj K) x =
            ∑ j : Fin K, ∑ i : Fin K, (⟪e i.1, C.op (e j.1)⟫_ℝ * ⟪e j.1, x⟫_ℝ) • e i.1 := by
          simp only [ContinuousLinearMap.comp_apply]
          rw [hP_apply K x, ← Fin.sum_univ_eq_sum_range, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, map_smul, hP_apply K (C.op (e j.1)), ← Fin.sum_univ_eq_sum_range,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, real_inner_comm x (e j.1), real_inner_comm (C.op (e j.1)) (e i.1),
            mul_comm]
        rw [hL, hR, Finset.sum_comm]
      obtain ⟨S, hS_hs, hS_sa, hS_sq_op, hS_norm_sq⟩ :=
        exists_positive_sqrt_hilbertSchmidt (h𝒞_pos C hC)
      have hS_norm_le : S.hilbertSchmidtNorm ≤ Real.sqrt M := by
        have hsq : S.hilbertSchmidtNorm ^ 2 ≤ M := by
          rw [← hS_hs.tsum_norm_sq_apply e]
          simp_rw [hS_norm_sq]
          have hsum_all := summable_norm_inner_apply_of_mem_traceClass C.mem_traceClass e
          have hsum_nn : Summable (fun k : ℕ ↦ ⟪C.op (e k), e k⟫_ℝ) :=
            Summable.of_nonneg_of_le (fun _ ↦ (h𝒞_pos C hC).inner_nonneg_left _)
              (fun k ↦ by rw [real_inner_comm]; exact le_abs_self _) hsum_all
          exact ((hsum_nn.tsum_le_tsum
            (fun k ↦ by rw [real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _) hsum_all).trans
            (tsum_norm_inner_apply_le_nuclearENorm C.mem_traceClass e)).trans
            (C.norm_eq_nuclearENorm.symm.trans_le (hM_bd C hC))
        rw [← Real.sqrt_sq S.hilbertSchmidtNorm_nonneg]
        exact Real.sqrt_le_sqrt hsq
      let Q_K : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P_proj K
      have hQ_sa : IsSelfAdjoint Q_K := by
        rw [isSelfAdjoint_iff_isSymmetric]; intro x y
        simp only [Q_K, coe_coe, sub_apply, id_apply, inner_sub_left, inner_sub_right]
        rw [← adjoint_inner_left (P_proj K), (hP_sa K).adjoint_eq]
      have hSQ_le : (S ∘L Q_K).hilbertSchmidtNorm ≤ ε / (8 * Real.sqrt M) := by
        have hcomp_hs : (S ∘L Q_K).IsHilbertSchmidt := hS_hs.comp_right Q_K
        have hsq : (S ∘L Q_K).hilbertSchmidtNorm ^ 2 =
            ∑' k : ℕ, ⟪C.op (e (K + k)), e (K + k)⟫_ℝ := by
          rw [← hcomp_hs.tsum_norm_sq_apply e]
          have hterm : ∀ j : ℕ, ‖(S ∘L Q_K) (e j)‖ ^ 2 =
              if K ≤ j then ⟪C.op (e j), e j⟫_ℝ else 0 := fun j ↦ by
            rw [ContinuousLinearMap.comp_apply, sub_apply, id_apply, hP_basis]
            by_cases hj : j < K
            · have hnot : ¬ K ≤ j := not_le.2 hj
              simp [hj, hnot]
            · have hge : K ≤ j := not_lt.1 hj
              simp [hj, hge, hS_norm_sq]
          simp_rw [hterm]
          have hsum_all := summable_norm_inner_apply_of_mem_traceClass C.mem_traceClass e
          have hsum_ite : Summable (fun j : ℕ ↦ if K ≤ j then ⟪C.op (e j), e j⟫_ℝ else 0) :=
            Summable.of_nonneg_of_le
              (fun j ↦ by split_ifs <;> [exact (h𝒞_pos C hC).inner_nonneg_left _; exact le_rfl])
              (fun j ↦ by
                split_ifs
                · rw [real_inner_comm, Real.norm_eq_abs]; exact le_abs_self _
                · exact norm_nonneg _)
              hsum_all
          have h1 := hsum_ite.sum_add_tsum_nat_add K
          have hhead : ∑ j ∈ Finset.range K, (if K ≤ j then ⟪C.op (e j), e j⟫_ℝ else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [not_le.2 (Finset.mem_range.1 hj)]
          rw [hhead, zero_add] at h1
          rw [← h1]
          refine tsum_congr fun k ↦ ?_
          simp [Nat.add_comm]
        have hsq_le : (S ∘L Q_K).hilbertSchmidtNorm ^ 2 ≤ (ε / (8 * Real.sqrt M)) ^ 2 := by
          rw [hsq]
          exact (le_csSup hτ_bdd ⟨⟨C, hC⟩, rfl⟩).trans hK_tail.le
        have hrhs_nn : 0 ≤ ε / (8 * Real.sqrt M) := by positivity
        rw [← Real.sqrt_sq (S ∘L Q_K).hilbertSchmidtNorm_nonneg, ← Real.sqrt_sq hrhs_nn]
        exact Real.sqrt_le_sqrt hsq_le
      have hPS_le : (P_proj K ∘L S).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm := by
        let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
        rw [(P_proj K ∘L S).hilbertSchmidtNorm_eq_sqrt b₀, S.hilbertSchmidtNorm_eq_sqrt b₀]
        refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (isHilbertSchmidt_iff _ |>.1 hS_hs) ?_)
        calc (P_proj K ∘L S).hilbertSchmidtEnergy b₀
            ≤ ‖P_proj K‖ₑ ^ 2 * S.hilbertSchmidtEnergy b₀ :=
              hilbertSchmidtEnergy_comp_le_left _ _ _
          _ ≤ 1 ^ 2 * S.hilbertSchmidtEnergy b₀ := by
              gcongr
              rw [← ENNReal.ofReal_one, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hP_norm K)
          _ = S.hilbertSchmidtEnergy b₀ := by simp
      have hdist_le : dist C (Φ a) < ε / 2 := by
        rw [dist_eq_norm]
        have hdecomp : (C - Φ a).op =
            (Q_K ∘L S) ∘L S + (P_proj K ∘L S) ∘L (S ∘L Q_K) := by
          rw [TraceClassOp.op_sub, hΦa_op, ← hS_sq_op]
          ext x
          simp only [Q_K, sub_apply, add_apply, ContinuousLinearMap.comp_apply, id_apply, map_sub]
          abel
        have hQS_eq : Q_K ∘L S = ContinuousLinearMap.adjoint (S ∘L Q_K) := by
          rw [adjoint_comp, hQ_sa.adjoint_eq, hS_sa.adjoint_eq]
        have hnorm_bd : ‖C - Φ a‖ ≤ ε / 4 := by
          refine TraceClassOp.norm_le_of_nuclearENorm_le (by positivity) ?_
          rw [hdecomp]
          calc ((Q_K ∘L S) ∘L S + (P_proj K ∘L S) ∘L (S ∘L Q_K)).nuclearENorm
              ≤ ((Q_K ∘L S) ∘L S).nuclearENorm +
                  ((P_proj K ∘L S) ∘L (S ∘L Q_K)).nuclearENorm := nuclearENorm_add_le _ _
            _ ≤ ENNReal.ofReal ((Q_K ∘L S).hilbertSchmidtNorm * S.hilbertSchmidtNorm) +
                  ENNReal.ofReal
                    ((P_proj K ∘L S).hilbertSchmidtNorm * (S ∘L Q_K).hilbertSchmidtNorm) :=
                add_le_add ((hS_hs.comp_left Q_K).nuclearENorm_comp_le_ofReal hS_hs)
                  ((hS_hs.comp_left (P_proj K)).nuclearENorm_comp_le_ofReal (hS_hs.comp_right Q_K))
            _ ≤ ENNReal.ofReal (ε / 4) := by
                rw [← ENNReal.ofReal_add
                  (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
                  (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [hQS_eq, hilbertSchmidtNorm_adjoint]
                have hrtM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
                have hprod : (S ∘L Q_K).hilbertSchmidtNorm * S.hilbertSchmidtNorm ≤ ε / 8 := by
                  calc (S ∘L Q_K).hilbertSchmidtNorm * S.hilbertSchmidtNorm
                      ≤ (ε / (8 * Real.sqrt M)) * Real.sqrt M :=
                        mul_le_mul hSQ_le hS_norm_le S.hilbertSchmidtNorm_nonneg (by positivity)
                    _ = ε / 8 := by field_simp [hrtM_ne]
                have hprod2 : (P_proj K ∘L S).hilbertSchmidtNorm *
                    (S ∘L Q_K).hilbertSchmidtNorm ≤ ε / 8 := by
                  calc (P_proj K ∘L S).hilbertSchmidtNorm * (S ∘L Q_K).hilbertSchmidtNorm
                      ≤ S.hilbertSchmidtNorm * (S ∘L Q_K).hilbertSchmidtNorm :=
                        mul_le_mul_of_nonneg_right hPS_le (hilbertSchmidtNorm_nonneg _)
                    _ = (S ∘L Q_K).hilbertSchmidtNorm * S.hilbertSchmidtNorm := mul_comm _ _
                    _ ≤ ε / 8 := hprod
                linarith
        linarith
      have hcov_a := ht_cov ⟨a, ha_mem, rfl⟩
      rw [Set.mem_iUnion₂] at hcov_a
      obtain ⟨y, hyt, hay⟩ := hcov_a
      rw [Metric.mem_ball] at hay
      refine Set.mem_iUnion₂.2 ⟨y, hyt, Metric.mem_ball.2 ?_⟩
      calc dist C y ≤ dist C (Φ a) + dist (Φ a) y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdist_le hay
        _ = ε := add_halves ε
    · simp [Set.not_nonempty_iff_eq_empty.1 h𝒞_ne]
  have hcomp : IsCompact (closure 𝒞) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htot.closure, isClosed_closure.isComplete⟩
  have hsub : closure 𝒞 ⊆ {C : TraceClassOp H | C.op.IsPositive} :=
    closure_minimal (fun C hC ↦ h𝒞_pos C hC) isClosed_posTraceClassCone
  exact (hcomp.uniformContinuousOn_of_continuous
    ((lemma12_quantile_map_trace_continuous hα0 hα1).mono hsub)).mono subset_closure

end Papers.arxiv_2101_07108
