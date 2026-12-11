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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2101_07108.UniformCdfAndSlutsky

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Probability.Independence.Integration

/-!
# Uniform Laws of Large Numbers on Hilbert and Banach Spaces (Appendix B, Part 3a)

Formalization of **Appendix B (`app:uniform-convergence`, `article.tex:2623–2724`)** of Lundborg,
Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications
to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Lemma 8 (`lem:hilbertian-expected-squared-norm`, `article.tex:2625–2643`)**:
  `lemma8_hilbert_expected_sq_norm_sum_finset`, `lemma8_hilbert_expected_sq_norm_sum`,
  `lemma8_hilbert_expected_sq_norm_sum_range`.
- **Proposition 16 (`prop:uniform-hilbert-lln`, `article.tex:2645–2681`)**:
  `prop16_uniform_hilbert_lln` (uniform LLN in Hilbert spaces under uniform $(1 + \eta)$th moment).
- **Schauder Basis & Proposition 17 (`prop:uniform-lln`, `article.tex:2683–2723`)**:
  `SchauderBasis`, `SchauderBasis.partialProj`, `SchauderBasis.exists_opNorm_bound` (via
  Banach–Steinhaus), `schauderBasisOfHilbertBasis`, `prop17_uniform_banach_schauder_lln`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Real Markov Helper & Lemma 8: Expected Squared Norm of Independent Mean-Zero Sums -/

/-- Bochner-integral Markov inequality for non-negative real-valued functions on finite measure
spaces: $P(f \ge t) \le (\int f\,dP) / t$ for $t > 0$. -/
theorem real_markov_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ f ω} ≤ (∫ ω, f ω ∂P) / t := by
  rw [le_div_iff₀ ht]
  have hnm : NullMeasurableSet {ω | t ≤ f ω} P :=
    nullMeasurableSet_le aemeasurable_const hf_int.aemeasurable
  calc P.real {ω | t ≤ f ω} * t
      = ∫ _ in {ω | t ≤ f ω}, t ∂P := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in {ω | t ≤ f ω}, f ω ∂P := by
        refine setIntegral_mono_ae_restrict integrableOn_const hf_int.integrableOn ?_
        filter_upwards [ae_restrict_mem₀ hnm] with ω hω
        exact hω
    _ ≤ ∫ ω, f ω ∂P :=
        setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)

theorem norm_le_one_add_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {p : ℝ} (hp : 1 ≤ p) : ‖x‖ ≤ 1 + ‖x‖ ^ p := by
  by_cases hx : ‖x‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg x) p]
  · push Not at hx
    have h1 : ‖x‖ ^ (1 : ℝ) ≤ ‖x‖ ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp
    rw [Real.rpow_one] at h1
    linarith

theorem norm_sq_le_one_add_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {p : ℝ} (hp : 2 ≤ p) : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ p := by
  by_cases hx : ‖x‖ ≤ 1
  · have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith [Real.rpow_nonneg (norm_nonneg x) p]
  · push Not at hx
    have h1 : ‖x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp
    rw [Real.rpow_two] at h1
    linarith

/-- **Lemma 8 (`lem:hilbertian-expected-squared-norm`, `article.tex:2625–2643`, general `Finset`
form)**: if $(Y_i)_{i \in s}$ are mutually independent, mean-zero square-integrable random variables
taking values in a real inner product space $H$, then
\[
  \mathbb{E}\left[\left\lVert \sum_{i \in s} Y_i \right\rVert^2\right]
    = \sum_{i \in s} \mathbb{E}\lVert Y_i \rVert^2.
\] -/
theorem lemma8_hilbert_expected_sq_norm_sum_finset {ι Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {Y : ι → Ω → H}
    (hLp : ∀ i ∈ s, MemLp (Y i) 2 P)
    (hindep : iIndepFun (s.restrict Y) P)
    (hmean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂P := by
  classical
  have hint_pair : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪Y i ω, Y j ω⟫_ℝ) P :=
    fun i hi j hj ↦ by
      have hi_lp := hLp i hi
      have hj_lp := hLp j hj
      exact (hi_lp.norm.integrable_mul hj_lp.norm).mono'
        (continuous_inner.comp_aestronglyMeasurable₂ hi_lp.aestronglyMeasurable
          hj_lp.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, Pi.mul_apply,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
            abs_real_inner_le_norm (Y i ω) (Y j ω))
  have hpt (ω : Ω) : ‖∑ i ∈ s, Y i ω‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ⟪Y i ω, Y j ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint_pair i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint_pair i hi j hj,
    Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun hnot ↦ (hnot hi).elim)]
  · exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (Y i ω))
  · have hind : IndepFun (Y i) (Y j) P :=
      hindep.indepFun (show (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ from fun h ↦
        hji (congrArg Subtype.val h).symm)
    rw [show (fun ω ↦ ⟪Y i ω, Y j ω⟫_ℝ) = fun ω ↦ innerSL ℝ (Y i ω) (Y j ω) from rfl,
      hind.integral_bilin ((hLp i hi).integrable one_le_two)
        ((hLp j hj).integrable one_le_two) (innerSL ℝ),
      innerSL_apply_apply, hmean i hi, inner_zero_left]

/-- **Lemma 8 (`lem:hilbertian-expected-squared-norm`, `article.tex:2625–2643`, `Fin n` form)**:
for independent, mean-zero square-integrable Hilbertian random variables $Y_0, \dots, Y_{n-1}$,
$\mathbb{E}[\lVert \sum_{i < n} Y_i \rVert^2] = \sum_{i < n} \mathbb{E}\lVert Y_i \rVert^2$. -/
theorem lemma8_hilbert_expected_sq_norm_sum {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → H}
    (hLp : ∀ i : Fin n, MemLp (Y i) 2 P)
    (hindep : iIndepFun Y P)
    (hmean : ∀ i : Fin n, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, ‖∑ i : Fin n, Y i ω‖ ^ 2 ∂P = ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P :=
  lemma8_hilbert_expected_sq_norm_sum_finset Finset.univ (fun i _ ↦ hLp i)
    (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective hindep) (fun i _ ↦ hmean i)

/-- **Lemma 8 (`lem:hilbertian-expected-squared-norm`, `article.tex:2625–2643`, `Finset.range n`
form)**. -/
theorem lemma8_hilbert_expected_sq_norm_sum_range {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : ℕ → Ω → H}
    (hLp : ∀ i < n, MemLp (Y i) 2 P)
    (hindep : iIndepFun ((Finset.range n).restrict Y) P)
    (hmean : ∀ i < n, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, ‖∑ i ∈ Finset.range n, Y i ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P :=
  lemma8_hilbert_expected_sq_norm_sum_finset (Finset.range n)
    (fun i hi ↦ hLp i (Finset.mem_range.mp hi)) hindep
    (fun i hi ↦ hmean i (Finset.mem_range.mp hi))

/-! ## 2. Proposition 16: Uniform Law of Large Numbers in Hilbert Spaces -/

private noncomputable def truncLe {E : Type*} [SeminormedAddCommGroup E] (M : ℝ) : E → E :=
  {x : E | ‖x‖ ≤ M}.indicator id

private noncomputable def truncGt {E : Type*} [SeminormedAddCommGroup E] (M : ℝ) : E → E :=
  {x : E | M < ‖x‖}.indicator id

private lemma truncLe_add_truncGt {E : Type*} [SeminormedAddCommGroup E] (M : ℝ) (x : E) :
    truncLe M x + truncGt M x = x := by
  dsimp only [truncLe, truncGt]
  by_cases hx : ‖x‖ ≤ M
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_lt.mpr hx), add_zero, id_eq]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (not_le.mp hx), zero_add, id_eq]

private lemma measurable_truncLe {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (M : ℝ) : Measurable (truncLe M : E → E) :=
  measurable_id.indicator (isClosed_le continuous_norm continuous_const).measurableSet

private lemma measurable_truncGt {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (M : ℝ) : Measurable (truncGt M : E → E) :=
  measurable_id.indicator (isOpen_lt continuous_const continuous_norm).measurableSet

private lemma norm_truncLe_le {E : Type*} [SeminormedAddCommGroup E] {M : ℝ} (hM : 0 ≤ M)
    (x : E) : ‖truncLe M x‖ ≤ M := by
  dsimp only [truncLe]
  by_cases hx : ‖x‖ ≤ M
  · rw [Set.indicator_of_mem hx, id_eq]; exact hx
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM

private lemma norm_truncGt_le_rpow {E : Type*} [SeminormedAddCommGroup E] {M η : ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (x : E) :
    ‖truncGt M x‖ ≤ M ^ (-η) * ‖x‖ ^ (1 + η) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  dsimp only [truncGt]
  by_cases hx : M < ‖x‖
  · have hx_pos : 0 < ‖x‖ := hM_pos.trans hx
    have hpow : M ^ η ≤ ‖x‖ ^ η := Real.rpow_le_rpow hM_pos.le hx.le hη.le
    have h1 : 1 ≤ M ^ (-η) * ‖x‖ ^ η := by
      have hinv : M ^ (-η) * M ^ η = 1 := by
        rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = M ^ (-η) * M ^ η := hinv.symm
        _ ≤ M ^ (-η) * ‖x‖ ^ η :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM_pos.le _)
    rw [Set.indicator_of_mem hx, id_eq]
    calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ (M ^ (-η) * ‖x‖ ^ η) * ‖x‖ := mul_le_mul_of_nonneg_right h1 hx_pos.le
      _ = M ^ (-η) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ η) := by rw [Real.rpow_one]; ring
      _ = M ^ (-η) * ‖x‖ ^ (1 + η) := by rw [← Real.rpow_add hx_pos]
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (norm_nonneg x) _)

/-- **Proposition 16 (`prop:uniform-hilbert-lln`, `article.tex:2645–2681`)**: let
$(X_\theta)_{\theta \in \Theta}$ be Hilbertian random variables with $\mathbb{E}_\theta[X_\theta] =
0$ for all $\theta \in \Theta$ and $\mathbb{E}_\theta[\lVert X_\theta \rVert^{1+\eta}] \le C$ for
all $\theta \in \Theta$ with $C, \eta > 0$. If for each $\theta \in \Theta$ the sequence
$(X_{i, \theta})_{i \in \mathbb{N}}$ is i.i.d. with the same distribution as $X_\theta$ under
$P_\theta$, then
\[
  \frac{1}{n} \sum_{i=0}^{n-1} X_{i, \theta} \overset{P}{\rightrightarrows} 0.
\] -/
theorem prop16_uniform_hilbert_lln {Θ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H} {X_seq : ℕ → Θ → Ω → H}
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    {η C : ℝ} (hη : 0 < η) (_hC : 0 < C)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (1 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ ≤ C)
    (hindep : ∀ θ, iIndepFun (fun i ↦ X_seq i θ) (P θ))
    (hident : ∀ i θ, IdentDistrib (X_seq i θ) (X θ) (P θ) (P θ)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω)
      (fun _ _ ↦ 0) := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    rw [Metric.tendsto_nhds]
    intro δ_prob hδ_prob
    have hX_asm : ∀ θ, AEStronglyMeasurable (X θ) (P θ) :=
      fun θ ↦ (hident 0 θ).aemeasurable_snd.aestronglyMeasurable
    have hXseq_asm : ∀ i θ, AEStronglyMeasurable (X_seq i θ) (P θ) :=
      fun i θ ↦ (hident i θ).aemeasurable_fst.aestronglyMeasurable
    have hX_int : ∀ θ, Integrable (X θ) (P θ) := fun θ ↦ by
      have hdom : Integrable (fun ω ↦ 1 + ‖X θ ω‖ ^ (1 + η)) (P θ) :=
        (integrable_const (1 : ℝ)).fun_add (h_int θ)
      exact hdom.mono' (hX_asm θ)
        (Eventually.of_forall fun ω ↦ norm_le_one_add_rpow (X θ ω) (by linarith))
    let τ_cut : ℝ := min (ε / 3) (ε * δ_prob / 9)
    have hτ_pos : 0 < τ_cut := lt_min (by positivity) (by positivity)
    have hlim_M : Tendsto (fun M : ℝ ↦ C * M ^ (-η)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hη)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim_M.eventually (gt_mem_nhds hτ_pos))
    let M : ℝ := max 1 M₀
    have hM_ge1 : 1 ≤ M := le_max_left 1 M₀
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hCM_lt : C * M ^ (-η) < τ_cut := hM₀ M (le_max_right 1 M₀)
    have htruncGt_int : ∀ θ, Integrable (fun ω ↦ truncGt M (X θ ω)) (P θ) := fun θ ↦
      (hX_int θ).norm.mono'
        (((measurable_truncGt M).comp_aemeasurable
          (hident 0 θ).aemeasurable_snd).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [truncGt]
          by_cases h : X θ ω ∈ {x : H | M < ‖x‖}
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h])
    have htruncLe_int : ∀ θ, Integrable (fun ω ↦ truncLe M (X θ ω)) (P θ) := fun θ ↦
      Integrable.of_bound
        (((measurable_truncLe M).comp_aemeasurable
          (hident 0 θ).aemeasurable_snd).aestronglyMeasurable) M
        (Eventually.of_forall fun ω ↦ norm_truncLe_le hM_pos.le _)
    have htail_bd : ∀ θ, ∫ ω, ‖truncGt M (X θ ω)‖ ∂P θ ≤ C * M ^ (-η) := fun θ ↦ by
      calc ∫ ω, ‖truncGt M (X θ ω)‖ ∂P θ
          ≤ ∫ ω, M ^ (-η) * ‖X θ ω‖ ^ (1 + η) ∂P θ :=
            integral_mono (htruncGt_int θ).norm ((h_int θ).const_mul (M ^ (-η)))
              (fun ω ↦ norm_truncGt_le_rpow hM_ge1 hη (X θ ω))
        _ = M ^ (-η) * ∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ := integral_const_mul _ _
        _ ≤ C * M ^ (-η) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (h_mom θ) (Real.rpow_nonneg hM_pos.le _)
    have hmean_truncLe : ∀ θ, ‖∫ ω, truncLe M (X θ ω) ∂P θ‖ < ε / 3 := fun θ ↦ by
      have hsum : ∫ ω, (truncLe M (X θ ω) + truncGt M (X θ ω)) ∂P θ = 0 := by
        simp_rw [truncLe_add_truncGt]; exact hmean θ
      rw [integral_add (htruncLe_int θ) (htruncGt_int θ)] at hsum
      have heq : ∫ ω, truncLe M (X θ ω) ∂P θ = -∫ ω, truncGt M (X θ ω) ∂P θ :=
        eq_neg_of_add_eq_zero_left hsum
      rw [heq, norm_neg]
      exact ((norm_integral_le_integral_norm _).trans (htail_bd θ)).trans_lt
        (hCM_lt.trans_le (min_le_left _ _))
    have hN_lim : Tendsto (fun n : ℕ ↦ (4 * M ^ 2 / (n : ℝ)) / (ε / 3) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 4 * M ^ 2 * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := 4 * M ^ 2)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h2 : Tendsto (fun n : ℕ ↦ (4 * M ^ 2 / (n : ℝ)) / (ε / 3) ^ 2)
          atTop (𝓝 (0 / (ε / 3) ^ 2)) := by
        simp_rw [div_eq_mul_inv (4 * M ^ 2)]
        exact h1.div_const _
      simpa using h2
    filter_upwards [eventually_ge_atTop 1,
      hN_lim.eventually (gt_mem_nhds (show 0 < δ_prob / 3 by positivity))] with n hn1 hn_bd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]
    have hpt_θ : ∀ θ : Θ,
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖} ≤
          2 * δ_prob / 3 := fun θ ↦ by
      let μ_θ : H := ∫ ω, truncLe M (X θ ω) ∂P θ
      let Y : ℕ → Ω → H := fun i ω ↦ truncLe M (X_seq i θ ω) - μ_θ
      let Z : ℕ → Ω → H := fun i ω ↦ truncGt M (X_seq i θ ω)
      have hid_le : ∀ i, IdentDistrib (fun ω ↦ truncLe M (X_seq i θ ω))
          (fun ω ↦ truncLe M (X θ ω)) (P θ) (P θ) :=
        fun i ↦ (hident i θ).comp (measurable_truncLe M)
      have hid_gt : ∀ i, IdentDistrib (Z i) (fun ω ↦ truncGt M (X θ ω)) (P θ) (P θ) :=
        fun i ↦ (hident i θ).comp (measurable_truncGt M)
      have hμ_le : ‖μ_θ‖ ≤ M :=
        (norm_integral_le_integral_norm _).trans <| by
          calc ∫ ω', ‖truncLe M (X θ ω')‖ ∂P θ
              ≤ ∫ _, M ∂P θ :=
                integral_mono (htruncLe_int θ).norm (integrable_const M)
                  (fun _ ↦ norm_truncLe_le hM_pos.le _)
            _ = M := by rw [integral_const, probReal_univ, one_smul]
      have hY_lp2 : ∀ i < n, MemLp (Y i) 2 (P θ) := fun i _ ↦
        MemLp.of_bound
          ((((measurable_truncLe M).comp_aemeasurable
            (hident i θ).aemeasurable_fst).aestronglyMeasurable).sub
            aestronglyMeasurable_const)
          (2 * M)
          (Eventually.of_forall fun ω ↦ by
            calc ‖truncLe M (X_seq i θ ω) - μ_θ‖
                ≤ ‖truncLe M (X_seq i θ ω)‖ + ‖μ_θ‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (norm_truncLe_le hM_pos.le _) hμ_le
              _ = 2 * M := by ring)
      have hY_indep : iIndepFun ((Finset.range n).restrict Y) (P θ) :=
        (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective (hindep θ)).comp
          (fun _ x ↦ truncLe M x - μ_θ)
          (fun _ ↦ (measurable_truncLe M).sub measurable_const)
      have hY_mean : ∀ i < n, ∫ ω, Y i ω ∂P θ = 0 := fun i _ ↦ by
        have hi_int : Integrable (fun ω ↦ truncLe M (X_seq i θ ω)) (P θ) :=
          (hid_le i).integrable_iff.mpr (htruncLe_int θ)
        change ∫ ω, (truncLe M (X_seq i θ ω) - μ_θ) ∂P θ = 0
        rw [integral_sub hi_int (integrable_const μ_θ), (hid_le i).integral_eq,
          integral_const, probReal_univ, one_smul]
        exact sub_self μ_θ
      have hY_sq_sum :
          ∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2 ∂P θ ≤ 4 * M ^ 2 / (n : ℝ) := by
        have h1 : ∀ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2 =
            ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ Finset.range n, Y i ω‖ ^ 2 := fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), mul_pow, inv_pow]
        simp_rw [h1]
        rw [integral_const_mul, lemma8_hilbert_expected_sq_norm_sum_range hY_lp2 hY_indep hY_mean]
        have hterm : ∀ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P θ ≤ 4 * M ^ 2 := fun i hi ↦ by
          have hY_norm_le : ∀ ω, ‖Y i ω‖ ^ 2 ≤ 4 * M ^ 2 := fun ω ↦ by
            have h2M : ‖Y i ω‖ ≤ 2 * M :=
              (norm_sub_le _ _).trans
                ((add_le_add (norm_truncLe_le hM_pos.le _) hμ_le).trans_eq (by ring))
            nlinarith [norm_nonneg (Y i ω)]
          calc ∫ ω, ‖Y i ω‖ ^ 2 ∂P θ
              ≤ ∫ _, 4 * M ^ 2 ∂P θ :=
                integral_mono ((hY_lp2 i (Finset.mem_range.mp hi)).integrable_norm_pow
                  (by norm_num)) (integrable_const _) hY_norm_le
            _ = 4 * M ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        calc ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P θ
            ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _ ∈ Finset.range n, (4 * M ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (4 * M ^ 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = 4 * M ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
      have hprob_Y :
          (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖} ≤ δ_prob / 3 := by
        have hS_lp2 : MemLp (fun ω ↦ ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω) 2 (P θ) :=
          (memLp_finsetSum (Finset.range n) fun i hi ↦
            hY_lp2 i (Finset.mem_range.mp hi)).const_smul ((n : ℝ)⁻¹)
        have hsub_sq : {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖} ⊆
            {ω | (ε / 3) ^ 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2} :=
          fun ω hω ↦ by
            change ε / 3 ≤ _ at hω
            change (ε / 3) ^ 2 ≤ _
            nlinarith
        calc (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖}
            ≤ (P θ).real {ω | (ε / 3) ^ 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2} :=
              measureReal_mono hsub_sq
          _ ≤ (∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2 ∂P θ) / (ε / 3) ^ 2 :=
              real_markov_ineq (fun _ ↦ sq_nonneg _)
                (hS_lp2.integrable_norm_pow (by norm_num)) (by positivity)
          _ ≤ (4 * M ^ 2 / (n : ℝ)) / (ε / 3) ^ 2 :=
              div_le_div_of_nonneg_right hY_sq_sum (by positivity)
          _ ≤ δ_prob / 3 := hn_bd.le
      have hZ_int : ∀ i, Integrable (Z i) (P θ) :=
        fun i ↦ (hid_gt i).integrable_iff.mpr (htruncGt_int θ)
      have hprob_Z :
          (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖} ≤ δ_prob / 3 := by
        have hSZ_int : Integrable (fun ω ↦ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖) (P θ) :=
          ((integrable_finsetSum (Finset.range n) fun i _ ↦ hZ_int i).smul ((n : ℝ)⁻¹)).norm
        have hSZ_exp : ∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖ ∂P θ ≤ C * M ^ (-η) := by
          calc ∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖ ∂P θ
              ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ∂P θ := by
                refine integral_mono hSZ_int
                  ((integrable_finsetSum (Finset.range n) fun i _ ↦ (hZ_int i).norm).const_mul _)
                  fun ω ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
                exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
            _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, ‖Z i ω‖ ∂P θ := by
                rw [integral_const_mul,
                  integral_finsetSum (Finset.range n) fun i _ ↦ (hZ_int i).norm]
            _ = (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, ∫ ω, ‖truncGt M (X θ ω)‖ ∂P θ := by
                congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                exact ((hid_gt i).comp continuous_norm.measurable).integral_eq
            _ = ∫ ω, ‖truncGt M (X θ ω)‖ ∂P θ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  inv_mul_cancel_left₀ hn_pos.ne']
            _ ≤ C * M ^ (-η) := htail_bd θ
        calc (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖}
            ≤ (∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖ ∂P θ) / (ε / 3) :=
              real_markov_ineq (fun _ ↦ norm_nonneg _) hSZ_int (by positivity)
          _ ≤ (C * M ^ (-η)) / (ε / 3) :=
              div_le_div_of_nonneg_right hSZ_exp (by positivity)
          _ ≤ (ε * δ_prob / 9) / (ε / 3) :=
              div_le_div_of_nonneg_right ((hCM_lt.trans_le (min_le_right _ _)).le) (by positivity)
          _ = δ_prob / 3 := by field_simp [hε.ne']; ring
      have hdecomp : ∀ ω, ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω =
          (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω) + μ_θ +
            (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω) := fun ω ↦ by
        have hsum_i : ∑ i ∈ Finset.range n, X_seq i θ ω =
            (∑ i ∈ Finset.range n, Y i ω) + n • μ_θ + ∑ i ∈ Finset.range n, Z i ω := by
          have h1 : ∀ i, X_seq i θ ω = (Y i ω + μ_θ) + Z i ω := fun i ↦ by
            simp only [Y, Z, sub_add_cancel, truncLe_add_truncGt]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
        rw [hsum_i, smul_add, smul_add, ← Nat.cast_smul_eq_nsmul ℝ n μ_θ, smul_smul,
          inv_mul_cancel₀ hn_pos.ne', one_smul]
      have hsub_ev :
          {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖} ⊆
            {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖} ∪
              {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
        by_contra hnot
        push Not at hnot
        have hμ_lt : ‖μ_θ‖ < ε / 3 := hmean_truncLe θ
        have htri : ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω‖ ≤
            ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖ + ‖μ_θ‖ +
              ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖ := by
          rw [hdecomp ω]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        linarith [hnot.1, hnot.2]
      calc (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}
          ≤ (P θ).real ({ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖} ∪
              {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖}) :=
            measureReal_mono hsub_ev
        _ ≤ (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Y i ω‖} +
              (P θ).real {ω | ε / 3 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Z i ω‖} :=
            measureReal_union_le _ _
        _ ≤ δ_prob / 3 + δ_prob / 3 := add_le_add hprob_Y hprob_Z
        _ = 2 * δ_prob / 3 := by ring
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt_θ θ)).trans_lt
      (by linarith)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : ∀ n : ℕ, (Set.range fun θ : Θ ↦
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}) = ∅ :=
      fun _ ↦ Set.range_eq_empty _
    simp_rw [hempty, Real.sSup_empty]
    exact tendsto_const_nhds

/-! ## 3. Schauder Basis & Proposition 17: Uniform LLN on Banach Spaces with a Schauder Basis -/

/-- A **Schauder basis** (`article.tex:2683–2687`) of a real normed/Banach space `B`: basis vectors
`vec : ℕ → B` and continuous coordinate functionals `coord : ℕ → B →L[ℝ] ℝ` such that every
`v : B` is the norm limit of `∑ k ∈ Finset.range K, coord k v • vec k` as `K → ∞`, with unique
scalar coefficients. -/
structure SchauderBasis (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  /-- Sequence of basis vectors $(e_k)_{k \in \mathbb{N}}$. -/
  vec : ℕ → B
  /-- Continuous coordinate functionals $(e_k^*)_{k \in \mathbb{N}}$. -/
  coord : ℕ → B →L[ℝ] ℝ
  /-- Basis expansion convergence $\lVert v - \sum_{k < K} e_k^*(v) e_k \rVert \to 0$. -/
  tendsto_partialSum :
    ∀ v : B, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, coord k v • vec k) atTop (𝓝 v)
  /-- Uniqueness of expansion scalars. -/
  unique_coeff :
    ∀ {v : B} {α : ℕ → ℝ},
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, α k • vec k) atTop (𝓝 v) →
      ∀ k : ℕ, α k = coord k v

/-- Canonical partial-sum projection $P_K : B \toL[\mathbb{R}] B$ onto the first $K$ components of a
Schauder basis (`article.tex:2698–2701`). -/
@[expose] noncomputable def SchauderBasis.partialProj {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (sb : SchauderBasis B) (K : ℕ) : B →L[ℝ] B :=
  ∑ k ∈ Finset.range K, (sb.coord k).smulRight (sb.vec k)

@[simp]
theorem SchauderBasis.partialProj_apply {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (sb : SchauderBasis B) (K : ℕ) (v : B) :
    sb.partialProj K v = ∑ k ∈ Finset.range K, sb.coord k v • sb.vec k := by
  simp [SchauderBasis.partialProj, sum_apply]

/-- **Uniform operator-norm bound $\sup_{K \in \mathbb{N}} \lVert P_K \rVert_{\mathrm{op}} < \infty$
(`article.tex:2702`)**, derived from `banach_steinhaus` on a complete space `B`. -/
theorem SchauderBasis.exists_opNorm_bound {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (sb : SchauderBasis B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ‖sb.partialProj K‖ ≤ M := by
  have hpt : ∀ v : B, ∃ C : ℝ, ∀ K : ℕ, ‖sb.partialProj K v‖ ≤ C := fun v ↦ by
    have hlim : Tendsto (fun K : ℕ ↦ ‖sb.partialProj K v‖) atTop (𝓝 ‖v‖) := by
      simpa only [SchauderBasis.partialProj_apply] using (sb.tendsto_partialSum v).norm
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (lt_add_one ‖v‖)))
    let S_nn : ℝ≥0 := Finset.sup (Finset.range N) (fun K ↦ ‖sb.partialProj K v‖₊)
    refine ⟨max (‖v‖ + 1) (S_nn : ℝ), fun K ↦ ?_⟩
    by_cases hKN : N ≤ K
    · exact (hN K hKN).le.trans (le_max_left _ _)
    · push Not at hKN
      have hle_nn : ‖sb.partialProj K v‖₊ ≤ S_nn :=
        Finset.le_sup (f := fun j ↦ ‖sb.partialProj j v‖₊) (Finset.mem_range.mpr hKN)
      exact (NNReal.coe_le_coe.mpr hle_nn).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  exact ⟨max 0 M, le_max_left 0 M, fun K ↦ (hM K).trans (le_max_right 0 M)⟩

/-- Every `HilbertBasis ℕ ℝ H` induces a canonical `SchauderBasis H`. -/
@[expose] noncomputable def schauderBasisOfHilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) : SchauderBasis H where
  vec := e
  coord k := innerSL ℝ (e k)
  tendsto_partialSum v := by
    have h1 := (e.hasSum_repr v).tendsto_sum_nat
    refine h1.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [e.repr_apply_apply, innerSL_apply_apply]
  unique_coeff := by
    intro v α hlim k
    have hinner : Tendsto (fun K : ℕ ↦ ⟪e k, ∑ j ∈ Finset.range K, α j • e j⟫_ℝ)
        atTop (𝓝 ⟪e k, v⟫_ℝ) :=
      ((innerSL ℝ (e k)).continuous.tendsto v).comp hlim
    have hev : (fun _ : ℕ ↦ α k) =ᶠ[atTop]
        fun K : ℕ ↦ ⟪e k, ∑ j ∈ Finset.range K, α j • e j⟫_ℝ := by
      filter_upwards [eventually_gt_atTop k] with K hK
      symm
      rw [inner_sum, Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          rw [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal]
          simp [Ne.symm hjk])
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hK)).elim),
        inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hinner

private lemma tendsto_partialProj_uniform_on_compact {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (sb : SchauderBasis B) {K_set : Set B} (hK_set : IsCompact K_set) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ x ∈ K_set, ‖x - sb.partialProj K x‖ < δ := by
  obtain ⟨M_op, hM_nn, hM_op⟩ := sb.exists_opNorm_bound
  let L : ℝ := 1 + M_op
  have hL_pos : 0 < L := by linarith
  let r : ℝ := δ / (2 * L)
  have hr_pos : 0 < r := div_pos hδ (by positivity)
  obtain ⟨F, hF_cov⟩ := hK_set.elim_finite_subcover
    (fun x : B ↦ Metric.ball x r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_pos⟩)
  have hev_F : ∀ᶠ K : ℕ in atTop, ∀ c ∈ F, ‖c - sb.partialProj K c‖ < δ / 2 :=
    eventually_all_finset F |>.2 fun c _ ↦ by
      have hc_lim : Tendsto (fun K : ℕ ↦ ‖c - sb.partialProj K c‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K : ℕ ↦ sb.partialProj K c) atTop (𝓝 c) := by
          simpa only [SchauderBasis.partialProj_apply] using sb.tendsto_partialSum c
        simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := c)).sub h1).norm
      filter_upwards [(Metric.tendsto_nhds.mp hc_lim) (δ / 2) (half_pos hδ)] with K hK
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hK
  filter_upwards [hev_F] with K hKF x hx
  have hx_mem := hF_cov hx
  simp only [Set.mem_iUnion, exists_prop] at hx_mem
  obtain ⟨c, hcF, hxc⟩ := hx_mem
  rw [Metric.mem_ball, dist_eq_norm] at hxc
  have hdiff : x - sb.partialProj K x =
      (x - c) - sb.partialProj K (x - c) + (c - sb.partialProj K c) := by
    rw [map_sub]; abel
  calc ‖x - sb.partialProj K x‖
      ≤ ‖(x - c) - sb.partialProj K (x - c)‖ + ‖c - sb.partialProj K c‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ ≤ (1 + M_op) * ‖x - c‖ + ‖c - sb.partialProj K c‖ := by
        refine add_le_add ?_ le_rfl
        calc ‖(x - c) - sb.partialProj K (x - c)‖
            ≤ ‖x - c‖ + ‖sb.partialProj K (x - c)‖ := norm_sub_le _ _
          _ ≤ 1 * ‖x - c‖ + M_op * ‖x - c‖ := by
              rw [one_mul]
              exact add_le_add le_rfl
                ((sb.partialProj K).le_opNorm (x - c) |>.trans
                  (mul_le_mul_of_nonneg_right (hM_op K) (norm_nonneg _)))
          _ = (1 + M_op) * ‖x - c‖ := by ring
    _ < L * r + δ / 2 := add_lt_add (mul_lt_mul_of_pos_left hxc hL_pos) (hKF c hcF)
    _ = δ := by dsimp only [r]; field_simp [hL_pos.ne']; ring

private lemma exists_schauder_tail_l1_bound {Θ Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (sb : SchauderBasis B)
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → B} (hX_aem : ∀ θ, AEMeasurable (X θ) (P θ))
    {η C : ℝ} (hη : 0 < η) (_hC : 0 < C)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (1 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ ≤ C)
    (htight : IsUniformlyTight P X)
    {ε_tail : ℝ} (hε_tail : 0 < ε_tail) :
    ∃ K : ℕ, ∀ θ : Θ, ∫ ω, ‖X θ ω - sb.partialProj K (X θ ω)‖ ∂P θ ≤ ε_tail := by
  have hX_asm : ∀ θ, AEStronglyMeasurable (X θ) (P θ) :=
    fun θ ↦ (hX_aem θ).aestronglyMeasurable
  have hX_int : ∀ θ, Integrable (X θ) (P θ) := fun θ ↦
    ((integrable_const (1 : ℝ)).fun_add (h_int θ)).mono' (hX_asm θ)
      (Eventually.of_forall fun ω ↦ norm_le_one_add_rpow (X θ ω) (by linarith))
  obtain ⟨M_op, hM_nn, hM_op⟩ := sb.exists_opNorm_bound
  let L : ℝ := 1 + M_op
  have hL_pos : 0 < L := by linarith
  let δ_cut : ℝ := ε_tail / 3
  have hδ_cut_pos : 0 < δ_cut := by positivity
  have hM_lim : Tendsto (fun M_cut : ℝ ↦ L * C * M_cut ^ (-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hη)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hM_lim.eventually (gt_mem_nhds (show 0 < ε_tail / 3 by positivity)))
  let M_cut : ℝ := max 1 M₀
  have hM_cut_ge1 : 1 ≤ M_cut := le_max_left 1 M₀
  have hM_cut_pos : 0 < M_cut := lt_of_lt_of_le zero_lt_one hM_cut_ge1
  have hLCM_lt : L * C * M_cut ^ (-η) < ε_tail / 3 := hM₀ M_cut (le_max_right 1 M₀)
  let τ_tight : ℝ := ε_tail / (3 * (L * M_cut))
  have hτ_tight_pos : 0 < τ_tight := by positivity
  obtain ⟨K_set, hK_set, hK_tight⟩ := htight τ_tight hτ_tight_pos
  obtain ⟨K, hK_proj⟩ := (tendsto_partialProj_uniform_on_compact sb hK_set hδ_cut_pos).exists
  refine ⟨K, fun θ ↦ ?_⟩
  let R_K : B →L[ℝ] B := ContinuousLinearMap.id ℝ B - sb.partialProj K
  have hRK_norm : ∀ x : B, ‖R_K x‖ ≤ L * ‖x‖ := fun x ↦ by
    calc ‖x - sb.partialProj K x‖
        ≤ ‖x‖ + ‖sb.partialProj K x‖ := norm_sub_le _ _
      _ ≤ 1 * ‖x‖ + M_op * ‖x‖ := by
          rw [one_mul]
          exact add_le_add le_rfl
            ((sb.partialProj K).le_opNorm x |>.trans
              (mul_le_mul_of_nonneg_right (hM_op K) (norm_nonneg x)))
      _ = L * ‖x‖ := by ring
  have hKc_meas : MeasurableSet K_setᶜ := hK_set.isClosed.measurableSet.compl
  have hbdd_K : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (X θ')).real K_setᶜ) :=
    ⟨1, by
      rintro _ ⟨θ', rfl⟩
      have := isProbabilityMeasure_map_any (P θ') (X θ')
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hprob_RK : (P θ).real {ω | δ_cut < ‖R_K (X θ ω)‖} ≤ τ_tight := by
    have hsub : {ω | δ_cut < ‖R_K (X θ ω)‖} ⊆ X θ ⁻¹' K_setᶜ := fun ω hω hxK ↦ by
      change δ_cut < _ at hω
      exact not_lt.mpr (hK_proj (X θ ω) hxK).le hω
    have hmap : ((P θ).map (X θ)).real K_setᶜ = (P θ).real (X θ ⁻¹' K_setᶜ) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable (hX_aem θ) hKc_meas]
    exact (measureReal_mono hsub).trans
      (hmap ▸ ((le_csSup hbdd_K ⟨θ, rfl⟩).trans_lt hK_tight).le)
  have hnm_RK : NullMeasurableSet {ω | δ_cut < ‖R_K (X θ ω)‖} (P θ) :=
    nullMeasurableSet_lt aemeasurable_const
      (R_K.continuous.norm.comp_aestronglyMeasurable (hX_asm θ)).aemeasurable
  have hind_int : Integrable
      (fun ω ↦ (L * M_cut) * {ω' | δ_cut < ‖R_K (X θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω)
      (P θ) :=
    ((integrable_const (1 : ℝ)).indicator₀ hnm_RK).const_mul (L * M_cut)
  have hdom_int : Integrable
      (fun ω ↦ δ_cut + L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) +
        (L * M_cut) * {ω' | δ_cut < ‖R_K (X θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω)
      (P θ) :=
    ((integrable_const δ_cut).fun_add
      ((h_int θ).const_mul (L * M_cut ^ (-η)))).fun_add hind_int
  have hpt_dom : ∀ ω, ‖R_K (X θ ω)‖ ≤
      δ_cut + L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) +
        (L * M_cut) * {ω' | δ_cut < ‖R_K (X θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun ω ↦ by
      have ht2_nn : 0 ≤ L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) :=
        mul_nonneg (mul_nonneg hL_pos.le (Real.rpow_nonneg hM_cut_pos.le _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have ht3_nn : 0 ≤
          (L * M_cut) * {ω' | δ_cut < ‖R_K (X θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      by_cases hxM : M_cut < ‖X θ ω‖
      · have hmem : X θ ω ∈ {x : B | M_cut < ‖x‖} := hxM
        have hgt : ‖truncGt M_cut (X θ ω)‖ = ‖X θ ω‖ := by
          simp [truncGt, Set.indicator_of_mem hmem]
        have hrpow := norm_truncGt_le_rpow hM_cut_ge1 hη (X θ ω)
        rw [hgt] at hrpow
        have h1 : ‖R_K (X θ ω)‖ ≤ L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) := by
          calc ‖R_K (X θ ω)‖ ≤ L * ‖X θ ω‖ := hRK_norm (X θ ω)
            _ ≤ L * (M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η)) :=
                mul_le_mul_of_nonneg_left hrpow hL_pos.le
            _ = L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) := by ring
        linarith
      · push Not at hxM
        by_cases hδ_gt : δ_cut < ‖R_K (X θ ω)‖
        · rw [Set.indicator_of_mem hδ_gt, mul_one]
          have h1 : ‖R_K (X θ ω)‖ ≤ L * M_cut :=
            (hRK_norm (X θ ω)).trans (mul_le_mul_of_nonneg_left hxM hL_pos.le)
          linarith
        · push Not at hδ_gt
          linarith
  change ∫ ω, ‖R_K (X θ ω)‖ ∂P θ ≤ ε_tail
  calc ∫ ω, ‖R_K (X θ ω)‖ ∂P θ
      ≤ ∫ ω, (δ_cut + L * M_cut ^ (-η) * ‖X θ ω‖ ^ (1 + η) +
          (L * M_cut) * {ω' | δ_cut < ‖R_K (X θ ω')‖}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P θ :=
        integral_mono (R_K.integrable_comp (hX_int θ)).norm hdom_int hpt_dom
    _ = δ_cut + L * M_cut ^ (-η) * (∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ) +
          (L * M_cut) * (P θ).real {ω | δ_cut < ‖R_K (X θ ω)‖} := by
        rw [integral_add
            ((integrable_const δ_cut).fun_add ((h_int θ).const_mul (L * M_cut ^ (-η))))
            hind_int,
          integral_add (integrable_const δ_cut) ((h_int θ).const_mul (L * M_cut ^ (-η))),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul, integral_indicator₀ hnm_RK,
          setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ δ_cut + L * C * M_cut ^ (-η) + (L * M_cut) * τ_tight := by
        have hmid : L * M_cut ^ (-η) * (∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ) ≤
            L * C * M_cut ^ (-η) := by
          calc L * M_cut ^ (-η) * (∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ)
              ≤ L * M_cut ^ (-η) * C :=
                mul_le_mul_of_nonneg_left (h_mom θ)
                  (mul_nonneg hL_pos.le (Real.rpow_nonneg hM_cut_pos.le _))
            _ = L * C * M_cut ^ (-η) := by ring
        exact add_le_add (add_le_add le_rfl hmid)
          (mul_le_mul_of_nonneg_left hprob_RK (by positivity))
    _ ≤ ε_tail := by
        have h3 : (L * M_cut) * τ_tight = ε_tail / 3 := by
          dsimp only [τ_tight]; field_simp [hL_pos.ne', hM_cut_pos.ne']
        dsimp only [δ_cut]
        linarith

/-- **Proposition 17 (`prop:uniform-lln`, `article.tex:2689–2723`)**: let
$(X_\theta)_{\theta \in \Theta}$ be random variables taking values in a real Banach space $B$ with a
Schauder basis `sb : SchauderBasis B`, such that $\mathbb{E}_\theta[X_\theta] = 0$,
$\mathbb{E}_\theta[\lVert X_\theta \rVert^{1+\eta}] \le C$ ($C, \eta > 0$), and
$(X_\theta)_{\theta \in \Theta}$ is uniformly tight. If for each $\theta \in \Theta$ the sequence
$(X_{i, \theta})_{i \in \mathbb{N}}$ is i.i.d. with the same distribution as $X_\theta$ under
$P_\theta$, then
\[
  \frac{1}{n} \sum_{i=0}^{n-1} X_{i, \theta} \overset{P}{\rightrightarrows} 0.
\] -/
theorem prop17_uniform_banach_schauder_lln {Θ Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (sb : SchauderBasis B)
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → B} {X_seq : ℕ → Θ → Ω → B}
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (1 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ ≤ C)
    (htight : IsUniformlyTight P X)
    (hindep : ∀ θ, iIndepFun (fun i ↦ X_seq i θ) (P θ))
    (hident : ∀ i θ, IdentDistrib (X_seq i θ) (X θ) (P θ) (P θ)) :
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω)
      (fun _ _ ↦ 0) := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    rw [Metric.tendsto_nhds]
    intro δ_prob hδ_prob
    have hX_asm : ∀ θ, AEStronglyMeasurable (X θ) (P θ) :=
      fun θ ↦ (hident 0 θ).aemeasurable_snd.aestronglyMeasurable
    have hX_int : ∀ θ, Integrable (X θ) (P θ) := fun θ ↦
      ((integrable_const (1 : ℝ)).fun_add (h_int θ)).mono' (hX_asm θ)
        (Eventually.of_forall fun ω ↦ norm_le_one_add_rpow (X θ ω) (by linarith))
    let ε_tail : ℝ := (ε / 2) * (δ_prob / 3)
    obtain ⟨K, hRK_exp_le⟩ := exists_schauder_tail_l1_bound sb P
      (fun θ ↦ (hident 0 θ).aemeasurable_snd) hη hC h_int h_mom htight
      (show 0 < ε_tail by positivity)
    let R_K : B →L[ℝ] B := ContinuousLinearMap.id ℝ B - sb.partialProj K
    have hcoord_conv : ∀ k : ℕ,
        UniformlyConvergesInProb P
          (fun n θ ω ↦ ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω))
          (fun _ _ ↦ (0 : ℝ)) := fun k ↦ by
      let C_k : ℝ := (‖sb.coord k‖ + 1) ^ (1 + η) * C
      have hCk_pos : 0 < C_k := by positivity
      have hk_mean : ∀ θ, ∫ ω, sb.coord k (X θ ω) ∂P θ = 0 := fun θ ↦ by
        rw [(sb.coord k).integral_comp_comm (hX_int θ), hmean θ, map_zero]
      have hk_le : ∀ x : B,
          ‖sb.coord k x‖ ^ (1 + η) ≤ (‖sb.coord k‖ + 1) ^ (1 + η) * ‖x‖ ^ (1 + η) := fun x ↦ by
        have h1 : ‖sb.coord k x‖ ≤ (‖sb.coord k‖ + 1) * ‖x‖ :=
          ((sb.coord k).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
        calc ‖sb.coord k x‖ ^ (1 + η)
            ≤ ((‖sb.coord k‖ + 1) * ‖x‖) ^ (1 + η) :=
              Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
          _ = (‖sb.coord k‖ + 1) ^ (1 + η) * ‖x‖ ^ (1 + η) :=
              Real.mul_rpow (by positivity) (norm_nonneg x)
      have hrpow_cont : Continuous (fun y : ℝ ↦ ‖y‖ ^ (1 + η)) :=
        (Real.continuous_rpow_const (by positivity)).comp continuous_norm
      have hk_int : ∀ θ, Integrable (fun ω ↦ ‖sb.coord k (X θ ω)‖ ^ (1 + η)) (P θ) := fun θ ↦
        ((h_int θ).const_mul ((‖sb.coord k‖ + 1) ^ (1 + η))).mono'
          (hrpow_cont.comp_aestronglyMeasurable
            ((sb.coord k).continuous.comp_aestronglyMeasurable (hX_asm θ)))
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact hk_le (X θ ω))
      have hk_mom : ∀ θ, ∫ ω, ‖sb.coord k (X θ ω)‖ ^ (1 + η) ∂P θ ≤ C_k := fun θ ↦ by
        calc ∫ ω, ‖sb.coord k (X θ ω)‖ ^ (1 + η) ∂P θ
            ≤ ∫ ω, (‖sb.coord k‖ + 1) ^ (1 + η) * ‖X θ ω‖ ^ (1 + η) ∂P θ :=
              integral_mono (hk_int θ) ((h_int θ).const_mul _) (fun ω ↦ hk_le (X θ ω))
          _ = (‖sb.coord k‖ + 1) ^ (1 + η) * ∫ ω, ‖X θ ω‖ ^ (1 + η) ∂P θ :=
              integral_const_mul _ _
          _ ≤ C_k := mul_le_mul_of_nonneg_left (h_mom θ) (by positivity)
      exact prop16_uniform_hilbert_lln P hk_mean hη hCk_pos hk_int hk_mom
        (fun θ ↦ (hindep θ).comp (fun _ ↦ sb.coord k) (fun _ ↦ (sb.coord k).measurable))
        (fun i θ ↦ (hident i θ).comp (sb.coord k).measurable)
    have hev_head : ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
        (P θ).real {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n,
          sb.partialProj K (X_seq i θ ω)‖} ≤ δ_prob / 3 := by
      rcases Nat.eq_zero_or_pos K with rfl | hK_pos
      · refine Eventually.of_forall fun n θ ↦ ?_
        have hzero : {ω : Ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n,
            sb.partialProj 0 (X_seq i θ ω)‖} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, SchauderBasis.partialProj_apply, Finset.range_zero,
            Finset.sum_empty, Finset.sum_const_zero, smul_zero, norm_zero,
            Set.mem_empty_iff_false, iff_false, not_le]
          positivity
        rw [hzero, measureReal_empty]
        positivity
      · have hK_cast : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
        have hev_k : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K,
            sSup (Set.range fun θ : Θ ↦ (P θ).real
              {ω | (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) ≤
                ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω) - 0‖}) <
              δ_prob / (3 * (K : ℝ)) :=
          eventually_all_finset (Finset.range K) |>.2 fun k _ ↦ by
            have hk_lim := hcoord_conv k (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) (by positivity)
            filter_upwards [(Metric.tendsto_nhds.mp hk_lim) (δ_prob / (3 * (K : ℝ)))
              (by positivity)] with n hn
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg
              (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))] at hn
        filter_upwards [hev_k] with n hn_k θ
        have hsub_K :
            {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖} ⊆
              ⋃ k ∈ Finset.range K,
                {ω | (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) ≤
                  ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω) - 0‖} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
          by_contra hnot
          push Not at hnot
          have hsum_swap : ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω) =
              ∑ k ∈ Finset.range K,
                (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω)) • sb.vec k := by
            simp_rw [SchauderBasis.partialProj_apply]
            rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_smul, smul_assoc]
          have hnorm_lt : ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖ <
              ε / 2 := by
            rw [hsum_swap]
            calc ‖∑ k ∈ Finset.range K,
                    (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω)) • sb.vec k‖
                ≤ ∑ k ∈ Finset.range K,
                    ‖(((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω)) • sb.vec k‖ :=
                  norm_sum_le _ _
              _ < ∑ _ ∈ Finset.range K, (ε / (2 * (K : ℝ))) := by
                  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK_pos.ne')
                    fun k hk ↦ ?_
                  have hk_lt := hnot k hk
                  rw [sub_zero] at hk_lt
                  rw [norm_smul]
                  calc ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω)‖ * ‖sb.vec k‖
                      ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω)‖ *
                          (‖sb.vec k‖ + 1) :=
                        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                    _ < (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) * (‖sb.vec k‖ + 1) :=
                        mul_lt_mul_of_pos_right hk_lt (by positivity)
                    _ = ε / (2 * (K : ℝ)) := by
                        have hpos : 0 < ‖sb.vec k‖ + 1 := by positivity
                        field_simp [hpos.ne']
              _ = ε / 2 := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  field_simp [hK_cast.ne']
          linarith
        have hbiUnion_le : ∀ s : Finset ℕ,
            (f : ℕ → Set Ω) → (P θ).real (⋃ k ∈ s, f k) ≤ ∑ k ∈ s, (P θ).real (f k) := by
          classical
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
        calc (P θ).real
              {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖}
            ≤ (P θ).real (⋃ k ∈ Finset.range K,
                {ω | (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) ≤
                  ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω) - 0‖}) :=
              measureReal_mono hsub_K (measure_ne_top (P θ) _)
          _ ≤ ∑ k ∈ Finset.range K, (P θ).real
                {ω | (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) ≤
                  ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ ω) - 0‖} :=
              hbiUnion_le (Finset.range K) _
          _ ≤ ∑ _ ∈ Finset.range K, (δ_prob / (3 * (K : ℝ))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hbdd : BddAbove (Set.range fun θ' : Θ ↦ (P θ').real
                  {ω | (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) ≤
                    ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.coord k (X_seq i θ' ω) - 0‖}) :=
                ⟨1, by
                  rintro _ ⟨θ', rfl⟩
                  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
              exact ((le_csSup hbdd ⟨θ, rfl⟩).trans_lt (hn_k k hk)).le
          _ = δ_prob / 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hK_cast.ne']
    filter_upwards [eventually_ge_atTop 1, hev_head] with n hn1 hn_head
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]
    have hpt_θ : ∀ θ : Θ,
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖} ≤
          2 * δ_prob / 3 := fun θ ↦ by
      have hid_RK : ∀ i, IdentDistrib (fun ω ↦ R_K (X_seq i θ ω))
          (fun ω ↦ R_K (X θ ω)) (P θ) (P θ) :=
        fun i ↦ (hident i θ).comp R_K.measurable
      have hRK_i_int : ∀ i, Integrable (fun ω ↦ R_K (X_seq i θ ω)) (P θ) :=
        fun i ↦ (hid_RK i).integrable_iff.mpr (R_K.integrable_comp (hX_int θ))
      have hSRK_int :
          Integrable (fun ω ↦ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖) (P θ) :=
        ((integrable_finsetSum (Finset.range n) fun i _ ↦ hRK_i_int i).smul ((n : ℝ)⁻¹)).norm
      have hprob_tail :
          (P θ).real {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖} ≤
            δ_prob / 3 := by
        have hSRK_exp : ∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖ ∂P θ ≤
            ε_tail := by
          calc ∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖ ∂P θ
              ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖R_K (X_seq i θ ω)‖ ∂P θ := by
                refine integral_mono hSRK_int
                  ((integrable_finsetSum (Finset.range n) fun i _ ↦
                    (hRK_i_int i).norm).const_mul _)
                  fun ω ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
                exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
            _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, ‖R_K (X_seq i θ ω)‖ ∂P θ := by
                rw [integral_const_mul,
                  integral_finsetSum (Finset.range n) fun i _ ↦ (hRK_i_int i).norm]
            _ = (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, ∫ ω, ‖R_K (X θ ω)‖ ∂P θ := by
                congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                exact ((hid_RK i).comp continuous_norm.measurable).integral_eq
            _ = ∫ ω, ‖R_K (X θ ω)‖ ∂P θ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  inv_mul_cancel_left₀ hn_pos.ne']
            _ ≤ ε_tail := hRK_exp_le θ
        calc (P θ).real {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖}
            ≤ (∫ ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖ ∂P θ) / (ε / 2) :=
              real_markov_ineq (fun _ ↦ norm_nonneg _) hSRK_int (by positivity)
          _ ≤ ε_tail / (ε / 2) := div_le_div_of_nonneg_right hSRK_exp (by positivity)
          _ = δ_prob / 3 := by dsimp only [ε_tail]; field_simp [hε.ne']
      have hsub_ev :
          {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖} ⊆
            {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖} ∪
              {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
        by_contra hnot
        push Not at hnot
        have hsplit : ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω =
            (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)) +
              (((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)) := by
          rw [← smul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [R_K]
        have htri : ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω‖ ≤
            ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖ +
              ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖ := by
          rw [hsplit]; exact norm_add_le _ _
        linarith [hnot.1, hnot.2]
      calc (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}
          ≤ (P θ).real
              ({ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖} ∪
                {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖}) :=
            measureReal_mono hsub_ev
        _ ≤ (P θ).real
              {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, sb.partialProj K (X_seq i θ ω)‖} +
            (P θ).real
              {ω | ε / 2 ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, R_K (X_seq i θ ω)‖} :=
            measureReal_union_le _ _
        _ ≤ δ_prob / 3 + δ_prob / 3 := add_le_add (hn_head θ) hprob_tail
        _ = 2 * δ_prob / 3 := by ring
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt_θ θ)).trans_lt
      (by linarith)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : ∀ n : ℕ, (Set.range fun θ : Θ ↦
        (P θ).real {ω | ε ≤ ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω - 0‖}) = ∅ :=
      fun _ ↦ Set.range_eq_empty _
    simp_rw [hempty, Real.sSup_empty]
    exact tendsto_const_nhds

end Papers.arxiv_2101_07108
