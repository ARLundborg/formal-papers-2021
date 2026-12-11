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

public import Papers.arxiv_2101_07108.GHCMSampleSplitPower
public import Papers.arxiv_2101_07108.GaussianBasisDependence
public import Papers.arxiv_2101_07108.RidgeRegressionGHCM

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ProductMeasure

/-!
# Unconditional Infinite-Dimensional Non-Vacuity Witnesses for Headline GHCM Theorems

Constructs concrete, unconditional probability models on the infinite-dimensional separable real
Hilbert space `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$, `¬ FiniteDimensional ℝ SeqL2`) discharging
**every** hypothesis of the headline GHCM theorems without extra assumptions:

1. **`nonvacuity_thm2_thm3_thm5_ridge_ghcm`**: instantiates **Theorem 5**
   (`thm5_ridge_regression_ghcm_uniform_level`, and hence **Theorems 2 & 3** and **Lemmas 18 & 19**)
   on $H_X = H_Y = H_Z = \mathrm{SeqL2}$ with non-zero Hilbert–Schmidt regression operators
   $\mathscr{S}^X = \mathscr{S}^Y = e_0 \otimes e_0 \neq 0$, closed-ray GCV-tuned ridge regressions,
   and level $\alpha = 1 / 20$.
2. **`nonvacuity_thm4_sample_split_power`**: instantiates **Theorem 4**
   (`thm4_sample_split_ghcm_power`) on $H_X = H_Y = Z_0 = \mathrm{SeqL2}$ over the parameter space
   $\Theta = [-1, 1]$, proving simultaneously that the null sub-family $\Theta_0$ is non-empty with
   uniform asymptotic level $\alpha = 1 / 20$ **and** that along an explicit $O(n^{-1/2})$-shrinking
   local-alternative sequence $\theta_n \in \Theta$ ($\lVert \mathscr{K}_{\theta_n}
   \rVert_{\mathrm{HS}} = 2 c / \sqrt{n} \to 0$), the GHCM test achieves rejection probability at
   least $\beta = 4 / 5$ for all sufficiently large $n$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

section NonvacuityHelpers

private abbrev WitΩ : Type := ℕ → Fin 8

private noncomputable def unifFin8 : Measure (Fin 8) :=
  ((8 : ℝ≥0∞)⁻¹) • ∑ a : Fin 8, Measure.dirac a

private lemma finsetSum_dirac_fin8_univ :
    (∑ a : Fin 8, (Measure.dirac a : Measure (Fin 8))) Set.univ = 8 := by
  have h : ∀ s : Finset (Fin 8),
      (∑ a ∈ s, (Measure.dirac a : Measure (Fin 8))) Set.univ = (s.card : ℝ≥0∞) := by
    intro s
    refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' a MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, ih,
      Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one, add_comm]
  exact (h Finset.univ).trans (by simp)

private instance isProbabilityMeasure_unifFin8 : IsProbabilityMeasure unifFin8 := by
  refine ⟨?_⟩
  dsimp only [unifFin8]
  rw [smul_apply, finsetSum_dirac_fin8_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_unifFin8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Fin 8 → E) :
    ∫ a, φ a ∂unifFin8 = ((8 : ℝ)⁻¹) • ∑ a : Fin 8, φ a := by
  dsimp only [unifFin8]
  rw [integral_smul_measure]
  have hint_s : ∀ s : Finset (Fin 8),
      Integrable φ (∑ a ∈ s, (Measure.dirac a : Measure (Fin 8))) ∧
        ∫ b, φ b ∂(∑ a ∈ s, (Measure.dirac a : Measure (Fin 8))) = ∑ a ∈ s, φ a := by
    intro s
    refine Finset.induction_on s ⟨by simp, by simp⟩ fun a t hat ih ↦ ?_
    have hda : Integrable φ (Measure.dirac a) := integrable_dirac (by simp : ‖φ a‖ₑ < ⊤)
    rw [Finset.sum_insert hat]
    refine ⟨hda.add_measure ih.1, ?_⟩
    rw [integral_add_measure hda ih.1, integral_dirac, ih.2, Finset.sum_insert hat]
  rw [(hint_s Finset.univ).2, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private noncomputable def witP8 : Measure WitΩ :=
  Measure.infinitePi fun _ : ℕ ↦ unifFin8

private instance isProbabilityMeasure_witP8 : IsProbabilityMeasure witP8 := by
  dsimp only [witP8]
  infer_instance

private lemma witP8_map_coord (k : ℕ) :
    witP8.map (fun ω : WitΩ ↦ ω k) = unifFin8 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ unifFin8) k

private lemma integral_witP8_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (k : ℕ) (φ : Fin 8 → E) :
    ∫ ω, φ (ω k) ∂witP8 = ((8 : ℝ)⁻¹) • ∑ a : Fin 8, φ a := by
  have hm : Measurable φ := measurable_of_finite φ
  have h1 : ∫ ω, φ (ω k) ∂witP8 = ∫ a, φ a ∂(witP8.map (fun ω : WitΩ ↦ ω k)) :=
    (integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable).symm
  rw [h1, witP8_map_coord k, integral_unifFin8 φ]

private def zSign8 (a : Fin 8) : ℝ :=
  if a.1 < 4 then 1 else -1

private def xSign8 (a : Fin 8) : ℝ :=
  if (a.1 / 2) % 2 = 0 then 1 else -1

private def ySign8 (a : Fin 8) : ℝ :=
  if a.1 % 2 = 0 then 1 else -1

private lemma zSign8_sq (a : Fin 8) : zSign8 a ^ 2 = 1 := by
  dsimp only [zSign8]; split_ifs <;> norm_num

private lemma xSign8_sq (a : Fin 8) : xSign8 a ^ 2 = 1 := by
  dsimp only [xSign8]; split_ifs <;> norm_num

private lemma ySign8_sq (a : Fin 8) : ySign8 a ^ 2 = 1 := by
  dsimp only [ySign8]; split_ifs <;> norm_num

private lemma zSign8_abs (a : Fin 8) : |zSign8 a| = 1 := by
  dsimp only [zSign8]; split_ifs <;> norm_num

private lemma xSign8_abs (a : Fin 8) : |xSign8 a| = 1 := by
  dsimp only [xSign8]; split_ifs <;> norm_num

private lemma ySign8_abs (a : Fin 8) : |ySign8 a| = 1 := by
  dsimp only [ySign8]; split_ifs <;> norm_num

private noncomputable def e0Seq : SeqL2 := seqL2Basis 0

private lemma norm_e0Seq : ‖e0Seq‖ = 1 := seqL2Basis.orthonormal.1 0

private lemma inner_e0Seq_self : ⟪e0Seq, e0Seq⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Seq, one_pow]

private noncomputable def ceFin8Z (φ : Fin 8 → ℝ) (z : SeqL2) : ℝ :=
  if 0 < ⟪z, e0Seq⟫_ℝ then
    (4 : ℝ)⁻¹ * (φ 0 + φ 1 + φ 2 + φ 3)
  else
    (4 : ℝ)⁻¹ * (φ 4 + φ 5 + φ 6 + φ 7)

private lemma measurable_ceFin8Z (φ : Fin 8 → ℝ) : Measurable (ceFin8Z φ) :=
  measurable_const.ite
    (measurableSet_lt measurable_const (innerSLFlip ℝ e0Seq).continuous.measurable)
    measurable_const

private lemma condExp_fin8_given_zSign (k : ℕ) (φ : Fin 8 → ℝ) :
    let Zk : WitΩ → SeqL2 := fun ω ↦ zSign8 (ω k) • e0Seq
    witP8[(fun ω ↦ φ (ω k)) | (inferInstance : MeasurableSpace SeqL2).comap Zk] =ᵐ[witP8]
      fun ω ↦ ceFin8Z φ (Zk ω) := by
  intro Zk
  classical
  have hZk_m : Measurable Zk :=
    ((measurable_of_finite zSign8).comp (measurable_pi_apply k)).smul_const e0Seq
  have hφ_m : Measurable (fun ω : WitΩ ↦ φ (ω k)) :=
    (measurable_of_finite φ).comp (measurable_pi_apply k)
  have hφ_int : Integrable (fun ω : WitΩ ↦ φ (ω k)) witP8 :=
    Integrable.of_bound hφ_m.aestronglyMeasurable (∑ a : Fin 8, |φ a|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (φ a)) (Finset.mem_univ (ω k)))
  have hce_sm :
      StronglyMeasurable[(inferInstance : MeasurableSpace SeqL2).comap Zk]
        (fun ω ↦ ceFin8Z φ (Zk ω)) :=
    ((measurable_ceFin8Z φ).comp (comap_measurable Zk)).stronglyMeasurable
  have hce_m : Measurable (fun ω ↦ ceFin8Z φ (Zk ω)) :=
    (hce_sm.mono hZk_m.comap_le).measurable
  have hce_int : Integrable (fun ω ↦ ceFin8Z φ (Zk ω)) witP8 :=
    Integrable.of_bound hce_m.aestronglyMeasurable
      (|(4 : ℝ)⁻¹ * (φ 0 + φ 1 + φ 2 + φ 3)| + |(4 : ℝ)⁻¹ * (φ 4 + φ 5 + φ 6 + φ 7)|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [ceFin8Z]
        split_ifs
        · exact le_add_of_nonneg_right (abs_nonneg _)
        · exact le_add_of_nonneg_left (abs_nonneg _))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZk_m.comap_le hφ_int
    (fun _ _ _ ↦ hce_int.integrableOn) ?_ hce_sm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨B, hB, rfl⟩
  rw [← integral_indicator (hZk_m hB), ← integral_indicator (hZk_m hB)]
  have h1 : ((Zk ⁻¹' B).indicator fun ω ↦ ceFin8Z φ (Zk ω)) =
      fun ω ↦ if zSign8 (ω k) • e0Seq ∈ B then ceFin8Z φ (zSign8 (ω k) • e0Seq) else 0 := by
    ext ω; by_cases hm : zSign8 (ω k) • e0Seq ∈ B <;> simp [Zk, Set.mem_preimage, hm]
  have h2 : ((Zk ⁻¹' B).indicator fun ω ↦ φ (ω k)) =
      fun ω ↦ if zSign8 (ω k) • e0Seq ∈ B then φ (ω k) else 0 := by
    ext ω; by_cases hm : zSign8 (ω k) • e0Seq ∈ B <;> simp [Zk, Set.mem_preimage, hm]
  rw [h1, h2,
    integral_witP8_coord k
      (fun a ↦ if zSign8 a • e0Seq ∈ B then ceFin8Z φ (zSign8 a • e0Seq) else 0),
    integral_witP8_coord k (fun a ↦ if zSign8 a • e0Seq ∈ B then φ a else 0),
    Fin.sum_univ_eight, Fin.sum_univ_eight]
  have hz0 : zSign8 0 = 1 := rfl
  have hz1 : zSign8 1 = 1 := rfl
  have hz2 : zSign8 2 = 1 := rfl
  have hz3 : zSign8 3 = 1 := rfl
  have hz4 : zSign8 4 = -1 := rfl
  have hz5 : zSign8 5 = -1 := rfl
  have hz6 : zSign8 6 = -1 := rfl
  have hz7 : zSign8 7 = -1 := rfl
  rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  have hce_pos : ceFin8Z φ ((1 : ℝ) • e0Seq) = (4 : ℝ)⁻¹ * (φ 0 + φ 1 + φ 2 + φ 3) := by
    dsimp only [ceFin8Z]; rw [one_smul, inner_e0Seq_self]; simp
  have hce_neg : ceFin8Z φ ((-1 : ℝ) • e0Seq) = (4 : ℝ)⁻¹ * (φ 4 + φ 5 + φ 6 + φ 7) := by
    dsimp only [ceFin8Z]; rw [neg_one_smul, inner_neg_left, inner_e0Seq_self]; norm_num
  rw [hce_pos, hce_neg]
  by_cases hp : (1 : ℝ) • e0Seq ∈ B <;> by_cases hn : (-1 : ℝ) • e0Seq ∈ B <;>
    simp only [hp, hn, ↓reduceIte, smul_eq_mul] <;> ring

private lemma condExp_fin8_given_const_zero (k : ℕ) (φ : Fin 8 → ℝ) :
    witP8[(fun ω ↦ φ (ω k)) |
        (inferInstance : MeasurableSpace SeqL2).comap (fun _ : WitΩ ↦ (0 : SeqL2))] =ᵐ[witP8]
      fun _ ↦ (8 : ℝ)⁻¹ * ∑ a : Fin 8, φ a := by
  have hZ0_m : Measurable (fun _ : WitΩ ↦ (0 : SeqL2)) := measurable_const
  have hφ_m : Measurable (fun ω : WitΩ ↦ φ (ω k)) :=
    (measurable_of_finite φ).comp (measurable_pi_apply k)
  have hφ_int : Integrable (fun ω : WitΩ ↦ φ (ω k)) witP8 :=
    Integrable.of_bound hφ_m.aestronglyMeasurable (∑ a : Fin 8, |φ a|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (φ a)) (Finset.mem_univ (ω k)))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ0_m.comap_le hφ_int
    (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨B, _, rfl⟩
  by_cases h0 : (0 : SeqL2) ∈ B
  · have hpre : (fun _ : WitΩ ↦ (0 : SeqL2)) ⁻¹' B = Set.univ := by ext ω; simp [h0]
    rw [hpre, Measure.restrict_univ, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_witP8_coord k φ, smul_eq_mul]
  · have hpre : (fun _ : WitΩ ↦ (0 : SeqL2)) ⁻¹' B = ∅ := by ext ω; simp [h0]
    simp [hpre]

private lemma hsOuter_smul_e0Seq (c d : ℝ) :
    hsOuter (c • e0Seq) (d • e0Seq) = (c * d) • hsOuter e0Seq e0Seq := by
  apply HSOp.ext_op; apply ContinuousLinearMap.ext; intro x
  simp only [hsOuter_op_apply, HSOp.op_smul, smul_apply, inner_smul_left, RCLike.conj_to_real,
    smul_smul]
  congr 1; ring

private lemma opNorm_tcOuter_hsOuter_e0_ge_one :
    (1 : ℝ) ≤ ‖(tcOuter (hsOuter e0Seq e0Seq) (hsOuter e0Seq e0Seq)).op‖ := by
  let E00 : HSOp SeqL2 SeqL2 := hsOuter e0Seq e0Seq
  have hE00_norm : ‖E00‖ = 1 := by
    dsimp only [E00]; rw [norm_hsOuter, norm_e0Seq, mul_one]
  have happly : (tcOuter E00 E00).op E00 = E00 := by
    rw [tcOuter_op_apply, real_inner_self_eq_norm_sq, hE00_norm, one_pow, one_smul]
  have hle := (tcOuter E00 E00).op.le_opNorm E00
  rw [happly, hE00_norm, mul_one] at hle
  exact hle

private lemma integrable_fin8_coord (k : ℕ) (φ : Fin 8 → ℝ) :
    Integrable (fun ω : WitΩ ↦ φ (ω k)) witP8 :=
  Integrable.of_bound ((measurable_of_finite φ).comp (measurable_pi_apply k)).aestronglyMeasurable
    (∑ a : Fin 8, |φ a|)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (φ a)) (Finset.mem_univ (ω k)))

private lemma condExp_smul_const_zero (Z_fn : WitΩ → SeqL2) (hZ_m : Measurable Z_fn)
    {φ : WitΩ → ℝ} (hφ_int : Integrable φ witP8)
    (hce : witP8[φ | (inferInstance : MeasurableSpace SeqL2).comap Z_fn] =ᵐ[witP8] 0)
    (v : SeqL2) :
    witP8[(fun ω ↦ φ ω • v) |
      (inferInstance : MeasurableSpace SeqL2).comap Z_fn] =ᵐ[witP8] 0 := by
  have hm := hZ_m.comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hφ_int.smul_const v)
    (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro s hs _
  simp only [Pi.zero_apply, integral_zero]
  symm
  rw [integral_smul_const, ← setIntegral_condExp hm hφ_int hs,
    setIntegral_congr_ae (hm s hs) (hce.mono fun _ h _ ↦ h)]
  simp only [Pi.zero_apply, integral_zero, zero_smul]

private lemma tail_sum_zero_of_span_e0 {Θ : Type*} (P : Θ → Measure WitΩ)
    (X_res Y_res : Θ → WitΩ → SeqL2)
    (hX : ∀ θ ω, ∃ c : ℝ, X_res θ ω = c • e0Seq)
    (hY : ∀ θ ω, ∃ c : ℝ, Y_res θ ω = c • e0Seq) :
    Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ℕ × ℕ // K ≤ Function.Embedding.refl ℕ q.1 + Function.Embedding.refl ℕ q.2},
        ∫ ω, ⟪seqL2Basis p.1.1, X_res θ ω⟫_ℝ ^ 2 *
          ⟪seqL2Basis p.1.2, Y_res θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun K hK ↦ ?_
  have h0 : ∀ θ : Θ,
      (∑' p : {q : ℕ × ℕ // K ≤ Function.Embedding.refl ℕ q.1 + Function.Embedding.refl ℕ q.2},
        ∫ ω, ⟪seqL2Basis p.1.1, X_res θ ω⟫_ℝ ^ 2 *
          ⟪seqL2Basis p.1.2, Y_res θ ω⟫_ℝ ^ 2 ∂P θ) = 0 := fun θ ↦ by
    have hfn0 :
        (fun p : {q : ℕ × ℕ //
            K ≤ Function.Embedding.refl ℕ q.1 + Function.Embedding.refl ℕ q.2} ↦
          ∫ ω, ⟪seqL2Basis p.1.1, X_res θ ω⟫_ℝ ^ 2 *
            ⟪seqL2Basis p.1.2, Y_res θ ω⟫_ℝ ^ 2 ∂P θ) = fun _ ↦ 0 := by
      funext p
      have hp_le : K ≤ p.1.1 + p.1.2 := p.2
      have hne : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by omega
      have hpt : ∀ ω : WitΩ,
          ⟪seqL2Basis p.1.1, X_res θ ω⟫_ℝ ^ 2 *
            ⟪seqL2Basis p.1.2, Y_res θ ω⟫_ℝ ^ 2 = 0 := fun ω ↦ by
        obtain ⟨cx, hcx⟩ := hX θ ω
        obtain ⟨cy, hcy⟩ := hY θ ω
        rw [hcx, hcy, inner_smul_right, inner_smul_right]
        rcases hne with h1 | h2
        · rw [show e0Seq = seqL2Basis 0 from rfl, seqL2Basis.orthonormal.2 h1, mul_zero,
            zero_pow (by norm_num), zero_mul]
        · rw [show e0Seq = seqL2Basis 0 from rfl, seqL2Basis.orthonormal.2 h2, mul_zero,
            zero_pow (by norm_num), mul_zero]
      simp_rw [hpt, integral_zero]
    rw [hfn0, tsum_zero]
  simp_rw [h0]
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have hr : (Set.range fun _ : Θ ↦ (0 : ℝ)) = {0} := Set.range_const
    rw [hr, csSup_singleton]
  · have : IsEmpty Θ := not_nonempty_iff.1 hΘ
    rw [Set.range_eq_empty, Real.sSup_empty]

end NonvacuityHelpers

/-! ## 1. Unconditional Infinite-Dimensional Witness for Theorems 2, 3, and 5 (Ridge GHCM) -/

/-- **Unconditional non-vacuity witness for Theorem 5 (`thm5_ridge_regression_ghcm_uniform_level`,
and hence Theorems 2 & 3 and Lemmas 18 & 19)** on the infinite-dimensional Hilbert space `SeqL2`
(`¬ FiniteDimensional ℝ SeqL2`) with non-zero Hilbert–Schmidt regression operators
$\mathscr{S}^X = \mathscr{S}^Y = e_0 \otimes e_0 \neq 0$ and closed-ray GCV ridge regressions at
nominal level $\alpha = 1 / 20$. -/
theorem nonvacuity_thm2_thm3_thm5_ridge_ghcm :
    ¬ FiniteDimensional ℝ SeqL2 ∧
    ∃ (Θ Ω : Type) (_ : Nonempty Θ) (_ : MeasurableSpace Ω)
      (P : Θ → Measure Ω) (_ : ∀ θ, IsProbabilityMeasure (P θ))
      (X_seq Y_seq Z_seq : ℕ → Θ → Ω → SeqL2)
      (S_X S_Y : Θ → HSOp SeqL2 SeqL2),
      (∀ θ, S_X θ ≠ 0 ∧ S_Y θ ≠ 0) ∧
      (∀ k θ, CondIndepRV (P θ) (X_seq k θ) (Y_seq k θ) (Z_seq k θ)) ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
        |(P θ).real {ω |
          ghcmTest (1 / 20 : ℝ)
            (fun i : Fin n ↦ X_seq i θ ω -
              ridgeGCVFitted (fun k : Fin n ↦ Z_seq k θ ω) (fun k : Fin n ↦ X_seq k θ ω) i)
            (fun i : Fin n ↦ Y_seq i θ ω -
              ridgeGCVFitted (fun k : Fin n ↦ Z_seq k θ ω) (fun k : Fin n ↦ Y_seq k θ ω) i) =
            1} - (1 / 20 : ℝ)|))
        atTop (𝓝 0) := by
  refine ⟨not_finiteDimensional_seqL2, ?_⟩
  let P : Unit → Measure WitΩ := fun _ ↦ witP8
  let S0 : HSOp SeqL2 SeqL2 := hsOuter e0Seq e0Seq
  have hS0_norm : ‖S0‖ = 1 := by dsimp only [S0]; rw [norm_hsOuter, norm_e0Seq, mul_one]
  have hS0_ne : S0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS0_norm; norm_num at hS0_norm
  have hS0_smul : ∀ c : ℝ, S0.op (c • e0Seq) = c • e0Seq := fun c ↦ by
    dsimp only [S0]
    rw [hsOuter_op_apply, inner_smul_right, inner_e0Seq_self, mul_one]
  let S_X : Unit → HSOp SeqL2 SeqL2 := fun _ ↦ S0
  let S_Y : Unit → HSOp SeqL2 SeqL2 := fun _ ↦ S0
  let Z_seq : ℕ → Unit → WitΩ → SeqL2 := fun k _ ω ↦ zSign8 (ω k) • e0Seq
  let X_seq : ℕ → Unit → WitΩ → SeqL2 := fun k _ ω ↦ (zSign8 (ω k) + xSign8 (ω k)) • e0Seq
  let Y_seq : ℕ → Unit → WitΩ → SeqL2 := fun k _ ω ↦ (zSign8 (ω k) + ySign8 (ω k)) • e0Seq
  let Z : Unit → WitΩ → SeqL2 := Z_seq 0
  let X : Unit → WitΩ → SeqL2 := X_seq 0
  let Y : Unit → WitΩ → SeqL2 := Y_seq 0
  let u_P : Unit → SeqL2 → ℝ := fun _ _ ↦ 1
  let v_P : Unit → SeqL2 → ℝ := fun _ _ ↦ 1
  let μ : Unit → ℕ → ℝ := fun _ k ↦ if k = 0 then 1 else 0
  have hX_res : ∀ k θ ω, X_seq k θ ω - (S_X θ).op (Z_seq k θ ω) = xSign8 (ω k) • e0Seq :=
    fun k _ ω ↦ by
      dsimp only [X_seq, Z_seq, S_X]
      rw [hS0_smul, add_smul, add_sub_cancel_left]
  have hY_res : ∀ k θ ω, Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω) = ySign8 (ω k) • e0Seq :=
    fun k _ ω ↦ by
      dsimp only [Y_seq, Z_seq, S_Y]
      rw [hS0_smul, add_smul, add_sub_cancel_left]
  have hZ_seq_m : ∀ k θ, Measurable (Z_seq k θ) := fun k _ ↦
    ((measurable_of_finite zSign8).comp (measurable_pi_apply k)).smul_const e0Seq
  have hX_seq_m : ∀ k θ, Measurable (X_seq k θ) := fun k _ ↦
    (((measurable_of_finite zSign8).add (measurable_of_finite xSign8)).comp
      (measurable_pi_apply k)).smul_const e0Seq
  have hY_seq_m : ∀ k θ, Measurable (Y_seq k θ) := fun k _ ↦
    (((measurable_of_finite zSign8).add (measurable_of_finite ySign8)).comp
      (measurable_pi_apply k)).smul_const e0Seq
  let triple8 : Fin 8 → SeqL2 × SeqL2 × SeqL2 := fun a ↦
    ((zSign8 a + xSign8 a) • e0Seq, (zSign8 a + ySign8 a) • e0Seq, zSign8 a • e0Seq)
  have htriple_m : Measurable triple8 := measurable_of_finite triple8
  have hindep_sample : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (P θ) :=
    fun _ ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifFin8) fun _ ↦ measurable_id).comp
      (fun _ ↦ triple8) (fun _ ↦ htriple_m)
  have hident_sample : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Y θ ω, Z θ ω)) (P θ) (P θ) := fun k _ ↦ by
    refine ⟨(htriple_m.comp (measurable_pi_apply k)).aemeasurable,
      (htriple_m.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 : witP8.map (triple8 ∘ fun ω : WitΩ ↦ ω k) =
        (witP8.map (fun ω : WitΩ ↦ ω k)).map triple8 :=
      (Measure.map_map htriple_m (measurable_pi_apply k)).symm
    have h2 : witP8.map (triple8 ∘ fun ω : WitΩ ↦ ω 0) =
        (witP8.map (fun ω : WitΩ ↦ ω 0)).map triple8 :=
      (Measure.map_map htriple_m (measurable_pi_apply 0)).symm
    change witP8.map (triple8 ∘ fun ω : WitΩ ↦ ω k) = witP8.map (triple8 ∘ fun ω : WitΩ ↦ ω 0)
    rw [h1, h2, witP8_map_coord k, witP8_map_coord 0]
  have hCI_seq : ∀ k θ, CondIndepRV (P θ) (X_seq k θ) (Y_seq k θ) (Z_seq k θ) := fun k _ ↦ by
    intro f g _ _ _ _
    let φf : Fin 8 → ℝ := fun a ↦ f ((zSign8 a + xSign8 a) • e0Seq)
    let φg : Fin 8 → ℝ := fun a ↦ g ((zSign8 a + ySign8 a) • e0Seq)
    have hce_fg := condExp_fin8_given_zSign k (fun a ↦ φf a * φg a)
    have hce_f := condExp_fin8_given_zSign k φf
    have hce_g := condExp_fin8_given_zSign k φg
    filter_upwards [hce_fg, hce_f, hce_g] with ω h1 h2 h3
    change witP8[(fun ω' ↦ φf (ω' k) * φg (ω' k)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k ())] ω =
      witP8[(fun ω' ↦ φf (ω' k)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k ())] ω *
      witP8[(fun ω' ↦ φg (ω' k)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k ())] ω
    rw [h1, h2, h3]
    have hf01 : φf 1 = φf 0 := rfl
    have hf23 : φf 3 = φf 2 := rfl
    have hf45 : φf 5 = φf 4 := rfl
    have hf67 : φf 7 = φf 6 := rfl
    have hg02 : φg 2 = φg 0 := rfl
    have hg13 : φg 3 = φg 1 := rfl
    have hg46 : φg 6 = φg 4 := rfl
    have hg57 : φg 7 = φg 5 := rfl
    dsimp only [ceFin8Z]
    rw [hf01, hf23, hf45, hf67, hg02, hg13, hg46, hg57]
    split_ifs <;> ring
  have hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - (S_X θ).op (Z θ ω)) 2 (P θ) := fun θ ↦
    MemLp.of_bound ((hX_seq_m 0 θ).sub ((S_X θ).op.continuous.measurable.comp
      (hZ_seq_m 0 θ))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [hX_res 0 θ ω, norm_smul, Real.norm_eq_abs, xSign8_abs, norm_e0Seq, mul_one])
  have hξ_lp2 : ∀ θ, MemLp (fun ω ↦ Y θ ω - (S_Y θ).op (Z θ ω)) 2 (P θ) := fun θ ↦
    MemLp.of_bound ((hY_seq_m 0 θ).sub ((S_Y θ).op.continuous.measurable.comp
      (hZ_seq_m 0 θ))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [hY_res 0 θ ω, norm_smul, Real.norm_eq_abs, ySign8_abs, norm_e0Seq, mul_one])
  have hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0 := fun k θ ↦ by
    have hfn : (fun ω ↦ X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)) =
        fun ω ↦ xSign8 (ω k) • e0Seq := funext (hX_res k θ)
    rw [hfn]
    refine condExp_smul_const_zero (Z_seq k θ) (hZ_seq_m k θ) (integrable_fin8_coord k xSign8)
      ?_ e0Seq
    filter_upwards [condExp_fin8_given_zSign k xSign8] with ω hω
    rw [hω]; dsimp only [Pi.zero_apply, ceFin8Z]; split_ifs <;> (dsimp only [xSign8]; norm_num)
  have hξ_ce : ∀ k θ,
      (P θ)[(fun ω ↦ Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0 := fun k θ ↦ by
    have hfn : (fun ω ↦ Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)) =
        fun ω ↦ ySign8 (ω k) • e0Seq := funext (hY_res k θ)
    rw [hfn]
    refine condExp_smul_const_zero (Z_seq k θ) (hZ_seq_m k θ) (integrable_fin8_coord k ySign8)
      ?_ e0Seq
    filter_upwards [condExp_fin8_given_zSign k ySign8] with ω hω
    rw [hω]; dsimp only [Pi.zero_apply, ceFin8Z]; split_ifs <;> (dsimp only [ySign8]; norm_num)
  have hu_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ]
      fun ω ↦ u_P θ (Z_seq k θ ω) := fun k θ ↦ by
    have h1 : (fun ω ↦ ‖X_seq k θ ω - (S_X θ).op (Z_seq k θ ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [hX_res k θ ω, norm_smul, Real.norm_eq_abs, xSign8_abs, norm_e0Seq, mul_one,
        one_pow]
    rw [h1, condExp_const (hZ_seq_m k θ).comap_le (1 : ℝ)]
  have hv_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ]
      fun ω ↦ v_P θ (Z_seq k θ ω) := fun k θ ↦ by
    have h1 : (fun ω ↦ ‖Y_seq k θ ω - (S_Y θ).op (Z_seq k θ ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [hY_res k θ ω, norm_smul, Real.norm_eq_abs, ySign8_abs, norm_e0Seq, mul_one,
        one_pow]
    rw [h1, condExp_const (hZ_seq_m k θ).comap_le (1 : ℝ)]
  have hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ) := fun θ ↦
    MemLp.of_bound (hZ_seq_m 0 θ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Z, Z_seq]; rw [norm_smul, Real.norm_eq_abs, zSign8_abs, norm_e0Seq, mul_one])
  have hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0 := fun _ ↦ by
    change ∫ ω, zSign8 (ω 0) • e0Seq ∂witP8 = 0
    rw [integral_witP8_coord 0 (fun a ↦ zSign8 a • e0Seq), Fin.sum_univ_eight, ← add_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    have hsum0 : zSign8 0 + zSign8 1 + zSign8 2 + zSign8 3 + zSign8 4 + zSign8 5 + zSign8 6 +
        zSign8 7 = 0 := by dsimp only [zSign8]; norm_num
    rw [hsum0, zero_smul, smul_zero]
  have hMZ : ∀ θ, ∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ ≤ (1 : ℝ) := fun _ ↦ by
    have h1 : (fun ω : WitΩ ↦ ‖Z () ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp only [Z, Z_seq]
      rw [norm_smul, Real.norm_eq_abs, zSign8_abs, norm_e0Seq, mul_one, one_pow]
    rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hcoveig : ∀ θ k, covOp (P θ) (Z θ) (seqL2Basis k) = (μ θ k) • seqL2Basis k :=
    fun θ k ↦ by
      refine ext_inner_right ℝ fun x ↦ ?_
      have h1 := inner_crossCovOp (hZ_lp2 θ) (hZ_lp2 θ) x (seqL2Basis k)
      rw [hZ_mean θ] at h1; simp only [sub_zero] at h1
      rw [show covOp (P θ) (Z θ) = crossCovOp (P θ) (Z θ) (Z θ) from rfl, h1]
      dsimp only [Z, Z_seq, P, μ]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, one_smul]
        have hfn : (fun ω : WitΩ ↦ ⟪zSign8 (ω 0) • e0Seq, x⟫_ℝ *
            ⟪zSign8 (ω 0) • e0Seq, seqL2Basis 0⟫_ℝ) = fun _ ↦ ⟪seqL2Basis 0, x⟫_ℝ := by
          ext ω
          rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            show e0Seq = seqL2Basis 0 from rfl, real_inner_self_eq_norm_sq,
            seqL2Basis.orthonormal.1 0, one_pow, mul_one]
          calc (zSign8 (ω 0) * ⟪seqL2Basis 0, x⟫_ℝ) * zSign8 (ω 0)
              = zSign8 (ω 0) ^ 2 * ⟪seqL2Basis 0, x⟫_ℝ := by ring
            _ = ⟪seqL2Basis 0, x⟫_ℝ := by rw [zSign8_sq, one_mul]
        rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul]
      · simp only [hk, ↓reduceIte, zero_smul, inner_zero_left]
        have hfn : (fun ω : WitΩ ↦ ⟪zSign8 (ω 0) • e0Seq, x⟫_ℝ *
            ⟪zSign8 (ω 0) • e0Seq, seqL2Basis k⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
          ext ω
          rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            show e0Seq = seqL2Basis 0 from rfl, seqL2Basis.orthonormal.2 (Ne.symm hk),
            mul_zero, mul_zero]
        rw [hfn, integral_zero]
  have hcond_5iii : Tendsto
      (fun γ : ℝ ↦ sSup (Set.range fun θ : Unit ↦ ∑' k : ℕ, min (μ θ k) γ)) (𝓝[>] 0) (𝓝 0) := by
    have hts : ∀ γ : ℝ, 0 < γ →
        sSup (Set.range fun θ : Unit ↦ ∑' k : ℕ, min (μ θ k) γ) = min 1 γ := fun γ hγ ↦ by
      have hfn : (fun θ : Unit ↦ ∑' k : ℕ, min (μ θ k) γ) = fun _ ↦ min 1 γ := by
        ext _
        rw [tsum_eq_single 0]
        · simp [μ]
        · intro k hk; simp [μ, hk, min_eq_left hγ.le]
      rw [hfn, Set.range_const, csSup_singleton]
    have hcont : Continuous (fun γ : ℝ ↦ min (1 : ℝ) γ) := continuous_const.min continuous_id
    have ht0 : Tendsto (fun γ : ℝ ↦ min (1 : ℝ) γ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht0.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun γ hγ ↦
      (hts γ hγ).symm))
  have hmom_const : ∀ (p : ℝ) (θ : Unit),
      (fun ω : WitΩ ↦
        ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ p * ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ p) =
      fun _ ↦ (1 : ℝ) := fun p θ ↦ by
    ext ω
    rw [hX_res 0 θ ω, hY_res 0 θ ω, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      xSign8_abs, ySign8_abs, norm_e0Seq, mul_one, Real.one_rpow, mul_one]
  have hmom_low : ∀ θ, (1 : ℝ) ≤ ∫ ω,
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ 2 * ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ 2 ∂P θ := fun θ ↦ by
    have hc := hmom_const 2 θ
    norm_cast at hc
    rw [hc, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ ((2 : ℝ) + 1) *
        ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ ((2 : ℝ) + 1)) (P θ) := fun θ ↦ by
    rw [hmom_const (2 + 1) θ]; exact integrable_const 1
  have hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - (S_X θ).op (Z θ ω)‖ ^ ((2 : ℝ) + 1) *
        ‖Y θ ω - (S_Y θ).op (Z θ ω)‖ ^ ((2 : ℝ) + 1) ∂P θ ≤ (1 : ℝ) := fun θ ↦ by
    rw [hmom_const (2 + 1) θ, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Unit ↦
      ∑' p : {q : ℕ × ℕ // K ≤ Function.Embedding.refl ℕ q.1 + Function.Embedding.refl ℕ q.2},
        ∫ ω, ⟪seqL2Basis p.1.1, X θ ω - (S_X θ).op (Z θ ω)⟫_ℝ ^ 2 *
          ⟪seqL2Basis p.1.2, Y θ ω - (S_Y θ).op (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0) :=
    tail_sum_zero_of_span_e0 P _ _
      (fun θ ω ↦ ⟨xSign8 (ω 0), hX_res 0 θ ω⟩)
      (fun θ ω ↦ ⟨ySign8 (ω 0), hY_res 0 θ ω⟩)
  have heq14 : ∀ θ, (1 : ℝ) ≤
      ‖(ghcmPopCov (P θ) (fun ω ↦ X θ ω - (S_X θ).op (Z θ ω))
        (fun ω ↦ Y θ ω - (S_Y θ).op (Z θ ω))).op‖ := fun θ ↦ by
    have hpop : ghcmPopCov (P θ) (fun ω ↦ X θ ω - (S_X θ).op (Z θ ω))
        (fun ω ↦ Y θ ω - (S_Y θ).op (Z θ ω)) = tcOuter S0 S0 := by
      dsimp only [ghcmPopCov]
      have hfn : (fun ω : WitΩ ↦
          tcOuter (hsOuter (X θ ω - (S_X θ).op (Z θ ω)) (Y θ ω - (S_Y θ).op (Z θ ω)))
            (hsOuter (X θ ω - (S_X θ).op (Z θ ω)) (Y θ ω - (S_Y θ).op (Z θ ω)))) =
          fun _ ↦ tcOuter S0 S0 := by
        funext ω
        rw [hX_res 0 θ ω, hY_res 0 θ ω, hsOuter_smul_e0Seq]
        apply TraceClassOp.ext_op; apply ContinuousLinearMap.ext; intro T
        simp only [tcOuter_op_apply, inner_smul_left, RCLike.conj_to_real, smul_smul, S0]
        congr 1
        calc xSign8 (ω 0) * ySign8 (ω 0) * ⟪hsOuter e0Seq e0Seq, T⟫_ℝ *
                (xSign8 (ω 0) * ySign8 (ω 0))
            = (xSign8 (ω 0) ^ 2 * ySign8 (ω 0) ^ 2) * ⟪hsOuter e0Seq e0Seq, T⟫_ℝ := by ring
          _ = ⟪hsOuter e0Seq e0Seq, T⟫_ℝ := by rw [xSign8_sq, ySign8_sq, mul_one, one_mul]
      rw [hfn, integral_const, probReal_univ, one_smul]
    rw [hpop]
    exact opNorm_tcOuter_hsOuter_e0_ge_one
  have hthm5 := thm5_ridge_regression_ghcm_uniform_level P
    (Function.Embedding.refl ℕ) seqL2Basis (Function.Embedding.refl ℕ) seqL2Basis
    S_X S_Y (hX_seq_m 0) (hY_seq_m 0) (hZ_seq_m 0) hX_seq_m hY_seq_m hZ_seq_m
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hindep_sample hident_sample
    (hCI_seq 0) hCI_seq hε_lp2 hξ_lp2 hε_ce hξ_ce hu_ce hv_ce
    zero_lt_one (fun _ ↦ by simp [S_X, S_Y, hS0_norm])
    zero_lt_one (fun _ ↦ Eventually.of_forall fun _ ↦ max_le le_rfl le_rfl)
    hZ_lp2 hZ_mean hMZ (fun _ ↦ seqL2Basis) hcoveig hcond_5iii
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hmom_low hint_mom hmom_high hcond_iv heq14
    (α := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨Unit, WitΩ, inferInstance, inferInstance, P, inferInstance, X_seq, Y_seq, Z_seq,
    S_X, S_Y, fun _ ↦ ⟨hS0_ne, hS0_ne⟩, hCI_seq, hthm5⟩

/-! ## 2. Unconditional Infinite-Dimensional Witness for Theorem 4 (Uniform Level & Local Power) -/

private lemma thm4_wit_cov_props (δ : ℝ) (hδ : |δ| ≤ 1) :
    let X₀ : WitΩ → SeqL2 := fun ω ↦ xSign8 (ω 0) • e0Seq
    let Y₀ : WitΩ → SeqL2 := fun ω ↦ (δ * xSign8 (ω 0) + ySign8 (ω 0)) • e0Seq
    ghcmExpCondCov witP8 X₀ Y₀ = δ • hsOuter e0Seq e0Seq ∧
    (1 : ℝ) ≤ ‖(ghcmCenteredPopCov witP8 X₀ Y₀).op‖ := by
  intro X₀ Y₀
  let E00 : HSOp SeqL2 SeqL2 := hsOuter e0Seq e0Seq
  have houter : ∀ a : Fin 8,
      hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq) =
        (δ + xSign8 a * ySign8 a) • E00 := fun a ↦ by
    rw [hsOuter_smul_e0Seq]
    congr 1
    calc xSign8 a * (δ * xSign8 a + ySign8 a)
        = δ * xSign8 a ^ 2 + xSign8 a * ySign8 a := by ring
      _ = δ + xSign8 a * ySign8 a := by rw [xSign8_sq, mul_one]
  have hK : ghcmExpCondCov witP8 X₀ Y₀ = δ • E00 := by
    dsimp only [ghcmExpCondCov, X₀, Y₀]
    rw [integral_witP8_coord 0 (fun a ↦
      hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq))]
    simp_rw [houter]
    rw [Fin.sum_univ_eight, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul,
      ← add_smul, ← add_smul, smul_smul]
    congr 1; dsimp only [xSign8, ySign8]; norm_num; ring
  refine ⟨hK, ?_⟩
  have hX_m : Measurable X₀ :=
    ((measurable_of_finite xSign8).comp (measurable_pi_apply 0)).smul_const e0Seq
  have hY_m : Measurable Y₀ :=
    (((measurable_const.mul (measurable_of_finite xSign8)).add
      (measurable_of_finite ySign8)).comp (measurable_pi_apply 0)).smul_const e0Seq
  have hW_lp2 : MemLp (fun ω ↦ hsOuter (X₀ ω) (Y₀ ω)) 2 witP8 :=
    MemLp.of_bound
      (by
        simpa only [Function.comp_def, hsOuterCLM_apply] using
          hsOuterCLM.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
            (hX_m.aestronglyMeasurable.prodMk hY_m.aestronglyMeasurable))
      2 (Eventually.of_forall fun ω ↦ by
        dsimp only [X₀, Y₀]
        rw [houter (ω 0), norm_smul, Real.norm_eq_abs,
          show ‖E00‖ = 1 by dsimp only [E00]; rw [norm_hsOuter, norm_e0Seq, mul_one], mul_one]
        calc |δ + xSign8 (ω 0) * ySign8 (ω 0)|
            ≤ |δ| + |xSign8 (ω 0) * ySign8 (ω 0)| := abs_add_le _ _
          _ = |δ| + 1 := by rw [abs_mul, xSign8_abs, ySign8_abs, mul_one]
          _ ≤ 2 := by linarith)
  have hpop : ghcmPopCov witP8 X₀ Y₀ = (δ ^ 2 + 1) • tcOuter E00 E00 := by
    dsimp only [ghcmPopCov, X₀, Y₀]
    have htc : ∀ a : Fin 8,
        tcOuter (hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq))
          (hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq)) =
          ((δ + xSign8 a * ySign8 a) ^ 2) • tcOuter E00 E00 := fun a ↦ by
      rw [houter a]
      apply TraceClassOp.ext_op; apply ContinuousLinearMap.ext; intro T
      simp only [tcOuter_op_apply, TraceClassOp.op_smul, smul_apply, inner_smul_left,
        RCLike.conj_to_real, smul_smul]
      congr 1; ring
    rw [integral_witP8_coord 0 (fun a ↦
      tcOuter (hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq))
        (hsOuter (xSign8 a • e0Seq) ((δ * xSign8 a + ySign8 a) • e0Seq))),
      Fin.sum_univ_eight]
    simp_rw [htc]
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul,
      smul_smul]
    congr 1; dsimp only [xSign8, ySign8]; norm_num; ring
  have hKK : tcOuter (δ • E00) (δ • E00) = (δ ^ 2) • tcOuter E00 E00 := by
    apply TraceClassOp.ext_op; apply ContinuousLinearMap.ext; intro T
    simp only [tcOuter_op_apply, TraceClassOp.op_smul, smul_apply, inner_smul_left,
      RCLike.conj_to_real, smul_smul]
    congr 1; ring
  have hcent : ghcmCenteredPopCov witP8 X₀ Y₀ = tcOuter E00 E00 := by
    rw [ghcmCenteredPopCov_eq_sub_tcOuter hW_lp2, hpop, hK, hKK, ← sub_smul]; simp
  rw [hcent]
  exact opNorm_tcOuter_hsOuter_e0_ge_one

/-- **Unconditional non-vacuity witness for Theorem 4 (`thm4_sample_split_ghcm_power`)** on the
infinite-dimensional Hilbert space `SeqL2` (`¬ FiniteDimensional ℝ SeqL2`), exhibiting a family
$\{P_\theta\}_{\theta \in \Theta}$ simultaneously admitting:
1. a non-empty conditional-independence null sub-family $\Theta_0 \subset \Theta$ with uniform
   asymptotic level $\alpha = 1 / 20$, and
2. an explicit $O(n^{-1/2})$-shrinking local-alternative sequence $\theta_n \in \Theta$
   ($c / \sqrt{n} < \lVert \mathscr{K}_{\theta_n} \rVert_{\mathrm{HS}} \le 2 c / \sqrt{n} \to 0$)
   on which the GHCM test achieves rejection probability $\ge 4 / 5$ for all sufficiently large
   $n$. -/
theorem nonvacuity_thm4_sample_split_power :
    ¬ FiniteDimensional ℝ SeqL2 ∧
    ∃ (Θ Ω : Type) (_ : MeasurableSpace Ω)
      (P : Θ → Measure Ω) (_ : ∀ θ, IsProbabilityMeasure (P θ))
      (X Y Z : Θ → Ω → SeqL2)
      (X_seq Y_seq : ℕ → Θ → Ω → SeqL2)
      (f_P : Θ → SeqL2 → SeqL2) (g_P : Θ → SeqL2 → SeqL2),
      let Θ₀ := {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)}
      let K_op : Θ → HSOp SeqL2 SeqL2 := fun θ ↦
        ghcmExpCondCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω)) (fun ω ↦ Y θ ω - g_P θ (Z θ ω))
      Nonempty Θ₀ ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ₀ ↦
        |(P θ.1).real {ω |
          ghcmTest (1 / 20 : ℝ) (fun i : Fin n ↦ X_seq i θ.1 ω)
            (fun i : Fin n ↦ Y_seq i θ.1 ω) = 1} - (1 / 20 : ℝ)|))
        atTop (𝓝 0) ∧
      ∃ (c : ℝ) (N : ℕ) (θ_alt : ℕ → Θ), 0 < c ∧
        Tendsto (fun n ↦ ‖K_op (θ_alt n)‖) atTop (𝓝 0) ∧
        ∀ n ≥ N,
          c / Real.sqrt n < ‖K_op (θ_alt n)‖ ∧
          (4 / 5 : ℝ) ≤ (P (θ_alt n)).real {ω |
            ghcmTest (1 / 20 : ℝ) (fun i : Fin n ↦ X_seq i (θ_alt n) ω)
              (fun i : Fin n ↦ Y_seq i (θ_alt n) ω) = 1} := by
  refine ⟨not_finiteDimensional_seqL2, ?_⟩
  let Θ : Type := {δ : ℝ // |δ| ≤ 1}
  let P : Θ → Measure WitΩ := fun _ ↦ witP8
  let X_seq : ℕ → Θ → WitΩ → SeqL2 := fun k _ ω ↦ xSign8 (ω k) • e0Seq
  let Y_seq : ℕ → Θ → WitΩ → SeqL2 := fun k θ ω ↦
    (θ.1 * xSign8 (ω k) + ySign8 (ω k)) • e0Seq
  let Z_seq : ℕ → Θ → WitΩ → SeqL2 := fun _ _ _ ↦ 0
  let X : Θ → WitΩ → SeqL2 := fun θ ↦ X_seq 0 θ
  let Y : Θ → WitΩ → SeqL2 := fun θ ↦ Y_seq 0 θ
  let Z : Θ → WitΩ → SeqL2 := fun _ _ ↦ 0
  let A_aux : Θ → WitΩ → Unit := fun _ _ ↦ ()
  let f_P : Θ → SeqL2 → SeqL2 := fun _ _ ↦ 0
  let g_P : Θ → SeqL2 → SeqL2 := fun _ _ ↦ 0
  let u_P : Θ → SeqL2 → ℝ := fun _ _ ↦ 1
  let v_P : Θ → SeqL2 → ℝ := fun θ _ ↦ θ.1 ^ 2 + 1
  let f_hat : (n : ℕ) → Θ → Fin n → WitΩ → SeqL2 := fun _ _ _ _ ↦ 0
  let g_hat : (n : ℕ) → Θ → Fin n → WitΩ → SeqL2 := fun _ _ _ _ ↦ 0
  have hX_seq_m : ∀ k θ, Measurable (X_seq k θ) := fun k _ ↦
    ((measurable_of_finite xSign8).comp (measurable_pi_apply k)).smul_const e0Seq
  have hY_seq_m : ∀ k θ, Measurable (Y_seq k θ) := fun k θ ↦
    (((measurable_const.mul (measurable_of_finite xSign8)).add
      (measurable_of_finite ySign8)).comp (measurable_pi_apply k)).smul_const e0Seq
  have hZ_seq_m : ∀ k θ, Measurable (Z_seq k θ) := fun _ _ ↦ measurable_const
  let tripleθ : Θ → Fin 8 → SeqL2 × SeqL2 × SeqL2 := fun θ a ↦
    (xSign8 a • e0Seq, (θ.1 * xSign8 a + ySign8 a) • e0Seq, 0)
  have htriple_m : ∀ θ, Measurable (tripleθ θ) := fun θ ↦ measurable_of_finite (tripleθ θ)
  have hindep_sample : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (P θ) :=
    fun θ ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifFin8) fun _ ↦ measurable_id).comp
      (fun _ ↦ tripleθ θ) (fun _ ↦ htriple_m θ)
  have hident_sample : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Y θ ω, Z θ ω)) (P θ) (P θ) := fun k θ ↦ by
    refine ⟨((htriple_m θ).comp (measurable_pi_apply k)).aemeasurable,
      ((htriple_m θ).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 : witP8.map (tripleθ θ ∘ fun ω : WitΩ ↦ ω k) =
        (witP8.map (fun ω : WitΩ ↦ ω k)).map (tripleθ θ) :=
      (Measure.map_map (htriple_m θ) (measurable_pi_apply k)).symm
    have h2 : witP8.map (tripleθ θ ∘ fun ω : WitΩ ↦ ω 0) =
        (witP8.map (fun ω : WitΩ ↦ ω 0)).map (tripleθ θ) :=
      (Measure.map_map (htriple_m θ) (measurable_pi_apply 0)).symm
    change witP8.map (tripleθ θ ∘ fun ω : WitΩ ↦ ω k) =
      witP8.map (tripleθ θ ∘ fun ω : WitΩ ↦ ω 0)
    rw [h1, h2, witP8_map_coord k, witP8_map_coord 0]
  have hindep_aux : ∀ θ,
      IndepFun (fun ω (k : ℕ) ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (A_aux θ) (P θ) :=
    fun _ ↦ indepFun_const_right _ ()
  have hY_norm_le : ∀ (θ : Θ) (a : Fin 8), ‖(θ.1 * xSign8 a + ySign8 a) • e0Seq‖ ≤ 2 :=
    fun θ a ↦ by
      rw [norm_smul, norm_e0Seq, mul_one, Real.norm_eq_abs]
      calc |θ.1 * xSign8 a + ySign8 a|
          ≤ |θ.1 * xSign8 a| + |ySign8 a| := abs_add_le _ _
        _ = |θ.1| * |xSign8 a| + |ySign8 a| := by rw [abs_mul]
        _ = |θ.1| + 1 := by rw [xSign8_abs, ySign8_abs, mul_one]
        _ ≤ 2 := by linarith [θ.2]
  have hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - f_P θ (Z θ ω)) 2 (P θ) := fun θ ↦
    MemLp.of_bound ((hX_seq_m 0 θ).sub measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        dsimp only [X, X_seq, f_P]; rw [sub_zero, norm_smul, Real.norm_eq_abs, xSign8_abs,
          norm_e0Seq, mul_one])
  have hξ_lp2 : ∀ θ, MemLp (fun ω ↦ Y θ ω - g_P θ (Z θ ω)) 2 (P θ) := fun θ ↦
    MemLp.of_bound ((hY_seq_m 0 θ).sub measurable_const).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Y, Y_seq, g_P]; rw [sub_zero]; exact hY_norm_le θ _)
  have hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0 := fun k θ ↦ by
    have hfn : (fun ω : WitΩ ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)) =
        fun ω ↦ xSign8 (ω k) • e0Seq := funext fun _ ↦ sub_zero _
    rw [hfn]
    refine condExp_smul_const_zero (Z_seq k θ) (hZ_seq_m k θ) (integrable_fin8_coord k xSign8)
      ?_ e0Seq
    filter_upwards [condExp_fin8_given_const_zero k xSign8] with ω hω
    rw [hω, Fin.sum_univ_eight]; dsimp only [Pi.zero_apply, xSign8]; norm_num
  have hξ_ce : ∀ k θ,
      (P θ)[(fun ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0 := fun k θ ↦ by
    have hfn : (fun ω : WitΩ ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)) =
        fun ω ↦ (θ.1 * xSign8 (ω k) + ySign8 (ω k)) • e0Seq := funext fun _ ↦ sub_zero _
    rw [hfn]
    refine condExp_smul_const_zero (Z_seq k θ) (hZ_seq_m k θ)
      (integrable_fin8_coord k (fun a ↦ θ.1 * xSign8 a + ySign8 a)) ?_ e0Seq
    filter_upwards [condExp_fin8_given_const_zero k (fun a ↦ θ.1 * xSign8 a + ySign8 a)] with ω hω
    rw [hω, Fin.sum_univ_eight]; dsimp only [Pi.zero_apply, xSign8, ySign8]; norm_num; ring
  have hu_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - f_P θ (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ]
      fun ω ↦ u_P θ (Z_seq k θ ω) := fun k θ ↦ by
    have h1 : (fun ω ↦ ‖X_seq k θ ω - f_P θ (Z_seq k θ ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp only [X_seq, f_P]
      rw [sub_zero, norm_smul, Real.norm_eq_abs, xSign8_abs, norm_e0Seq, mul_one, one_pow]
    rw [h1, condExp_const (hZ_seq_m k θ).comap_le (1 : ℝ)]
  have hv_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - g_P θ (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ]
      fun ω ↦ v_P θ (Z_seq k θ ω) := fun k θ ↦ by
    have h1 : (fun ω ↦ ‖Y_seq k θ ω - g_P θ (Z_seq k θ ω)‖ ^ 2) =
        fun ω ↦ (θ.1 * xSign8 (ω k) + ySign8 (ω k)) ^ 2 := by
      ext ω; dsimp only [Y_seq, g_P]
      rw [sub_zero, norm_smul, norm_e0Seq, mul_one, Real.norm_eq_abs, sq_abs]
    rw [h1]
    filter_upwards [condExp_fin8_given_const_zero k
      (fun a ↦ (θ.1 * xSign8 a + ySign8 a) ^ 2)] with ω hω
    rw [hω]; dsimp only [v_P]
    rw [Fin.sum_univ_eight]; dsimp only [xSign8, ySign8]; norm_num; ring
  have hzero_prob : ∀ (F : ℕ → Θ → WitΩ → ℝ), (∀ n θ ω, F n θ ω = 0) →
      UniformlyConvergesInProb P F (fun _ _ ↦ 0) := fun F hF ε hε ↦ by
    have h0 : ∀ n, sSup (Set.range fun θ : Θ ↦ (P θ).real {ω | ε ≤ ‖F n θ ω - 0‖}) = 0 :=
      fun n ↦ by
        have hset : ∀ θ : Θ, {ω : WitΩ | ε ≤ ‖F n θ ω - 0‖} = ∅ := fun θ ↦ by
          ext ω; simp [hF n θ ω, not_le.2 hε]
        have : Nonempty Θ := ⟨⟨0, by simp⟩⟩
        simp_rw [hset, measureReal_empty]
        rw [Set.range_const, csSup_singleton]
    simp_rw [h0]; exact tendsto_const_nhds
  have hcond_i : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) *
        ghcmMSPE (fun i ↦ f_P θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) *
        ghcmMSPE (fun i ↦ g_P θ (Z_seq i θ ω)) (fun i ↦ g_hat n θ i ω))
      (fun _ _ ↦ 0) :=
    hzero_prob _ fun _ _ _ ↦ by simp [ghcmMSPE, f_P, g_P, f_hat, g_hat]
  have hcond_ii_f : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ f_P θ (Z_seq i θ ω))
        (fun i ↦ f_hat n θ i ω) (fun i ↦ v_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0) :=
    hzero_prob _ fun _ _ _ ↦ by simp [ghcmWeightedMSPE, f_P, f_hat]
  have hcond_ii_g : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ g_P θ (Z_seq i θ ω))
        (fun i ↦ g_hat n θ i ω) (fun i ↦ u_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0) :=
    hzero_prob _ fun _ _ _ ↦ by simp [ghcmWeightedMSPE, g_P, g_hat]
  have hmom_low : ∀ θ, (1 : ℝ) ≤ ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ 2 * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ 2 ∂P θ := fun θ ↦ by
    have hfn : (fun ω : WitΩ ↦ ‖X θ ω - f_P θ (Z θ ω)‖ ^ 2 * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ 2) =
        fun ω ↦ (θ.1 * xSign8 (ω 0) + ySign8 (ω 0)) ^ 2 := by
      ext ω; dsimp only [X, Y, X_seq, Y_seq, f_P, g_P]
      rw [sub_zero, sub_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        xSign8_abs, norm_e0Seq, mul_one, mul_one, one_pow, one_mul, sq_abs]
    rw [hfn, integral_witP8_coord 0 (fun a ↦ (θ.1 * xSign8 a + ySign8 a) ^ 2),
      Fin.sum_univ_eight]
    dsimp only [xSign8, ySign8, smul_eq_mul]; norm_num
    nlinarith [sq_nonneg θ.1]
  have hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2) *
        ‖Y θ ω - g_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2)) (P θ) := fun θ ↦ by
    have hrw : (fun ω : WitΩ ↦
        ‖X θ ω - f_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2) *
          ‖Y θ ω - g_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2)) =
        fun ω ↦ ‖(θ.1 * xSign8 (ω 0) + ySign8 (ω 0)) • e0Seq‖ ^ (4 : ℕ) := by
      ext ω; dsimp only [X, Y, X_seq, Y_seq, f_P, g_P]
      rw [sub_zero, sub_zero, show ((2 : ℝ) + 2) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, norm_smul (xSign8 (ω 0)) e0Seq,
        Real.norm_eq_abs, xSign8_abs, norm_e0Seq, mul_one, one_pow, one_mul]
    rw [hrw]
    have hpow4_m :
        Measurable (fun (ω : WitΩ) ↦ ‖(θ.1 * xSign8 (ω 0) + ySign8 (ω 0)) • e0Seq‖ ^ (4 : ℕ)) :=
      (((continuous_pow 4).comp continuous_norm).measurable.comp (hY_seq_m 0 θ))
    exact Integrable.of_bound hpow4_m.aestronglyMeasurable 16 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le θ (ω 0)) 4).trans (by norm_num))
  have hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2) *
        ‖Y θ ω - g_P θ (Z θ ω)‖ ^ ((2 : ℝ) + 2) ∂P θ ≤ (16 : ℝ) := fun θ ↦ by
    refine (integral_mono (hint_mom θ) (integrable_const 16) fun ω ↦ ?_).trans
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    dsimp only [X, Y, X_seq, Y_seq, f_P, g_P]
    rw [sub_zero, sub_zero, show ((2 : ℝ) + 2) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, norm_smul (xSign8 (ω 0)) e0Seq,
      Real.norm_eq_abs, xSign8_abs, norm_e0Seq, mul_one, one_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le θ (ω 0)) 4).trans (by norm_num)
  have hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ℕ × ℕ // K ≤ Function.Embedding.refl ℕ q.1 + Function.Embedding.refl ℕ q.2},
        ∫ ω, ⟪seqL2Basis p.1.1, X θ ω - f_P θ (Z θ ω)⟫_ℝ ^ 2 *
          ⟪seqL2Basis p.1.2, Y θ ω - g_P θ (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0) :=
    tail_sum_zero_of_span_e0 P _ _
      (fun _ ω ↦ ⟨xSign8 (ω 0), sub_zero _⟩)
      (fun θ ω ↦ ⟨θ.1 * xSign8 (ω 0) + ySign8 (ω 0), sub_zero _⟩)
  let E00 : HSOp SeqL2 SeqL2 := hsOuter e0Seq e0Seq
  have hE00_norm : ‖E00‖ = 1 := by dsimp only [E00]; rw [norm_hsOuter, norm_e0Seq, mul_one]
  have hK_eval : ∀ θ : Θ,
      ghcmExpCondCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω)) (fun ω ↦ Y θ ω - g_P θ (Z θ ω)) =
        θ.1 • E00 := fun θ ↦ by
    simpa only [X, Y, X_seq, Y_seq, f_P, g_P, P, sub_zero] using (thm4_wit_cov_props θ.1 θ.2).1
  have heq14_cent : ∀ θ : Θ, (1 : ℝ) ≤
      ‖(ghcmCenteredPopCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω))
        (fun ω ↦ Y θ ω - g_P θ (Z θ ω))).op‖ := fun θ ↦ by
    simpa only [X, Y, X_seq, Y_seq, f_P, g_P, P, sub_zero] using (thm4_wit_cov_props θ.1 θ.2).2
  have hthm4 := thm4_sample_split_ghcm_power P
    (Function.Embedding.refl ℕ) seqL2Basis (Function.Embedding.refl ℕ) seqL2Basis
    (hX_seq_m 0) (hY_seq_m 0) (fun _ ↦ measurable_const) hX_seq_m hY_seq_m hZ_seq_m
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    hindep_sample hident_sample hindep_aux hε_lp2 hξ_lp2 hε_ce hξ_ce hu_ce hv_ce
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ stronglyMeasurable_const)
    hcond_i hcond_ii_f hcond_ii_g
    zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 16) zero_lt_one
    hmom_low hint_mom hmom_high hcond_iv heq14_cent
  let θ_zero : Θ := ⟨0, by simp⟩
  have hCI_zero : CondIndepRV (P θ_zero) (X θ_zero) (Y θ_zero) (Z θ_zero) := by
    intro f g _ _ _ _
    let φf : Fin 8 → ℝ := fun a ↦ f (xSign8 a • e0Seq)
    let φg : Fin 8 → ℝ := fun a ↦ g ((0 * xSign8 a + ySign8 a) • e0Seq)
    filter_upwards [condExp_fin8_given_const_zero 0 (fun a ↦ φf a * φg a),
      condExp_fin8_given_const_zero 0 φf, condExp_fin8_given_const_zero 0 φg] with ω h1 h2 h3
    change witP8[(fun ω' ↦ φf (ω' 0) * φg (ω' 0)) |
        (inferInstance : MeasurableSpace SeqL2).comap (fun _ ↦ (0 : SeqL2))] ω =
      witP8[(fun ω' ↦ φf (ω' 0)) |
        (inferInstance : MeasurableSpace SeqL2).comap (fun _ ↦ (0 : SeqL2))] ω *
      witP8[(fun ω' ↦ φg (ω' 0)) |
        (inferInstance : MeasurableSpace SeqL2).comap (fun _ ↦ (0 : SeqL2))] ω
    rw [h1, h2, h3, Fin.sum_univ_eight, Fin.sum_univ_eight, Fin.sum_univ_eight]
    have hf : φf 1 = φf 0 ∧ φf 4 = φf 0 ∧ φf 5 = φf 0 ∧
        φf 3 = φf 2 ∧ φf 6 = φf 2 ∧ φf 7 = φf 2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hφg : ∀ a : Fin 8, φg a = g (ySign8 a • e0Seq) := fun a ↦ by
      dsimp only [φg]; rw [zero_mul, zero_add]
    have hg : φg 2 = φg 0 ∧ φg 4 = φg 0 ∧ φg 6 = φg 0 ∧
        φg 3 = φg 1 ∧ φg 5 = φg 1 ∧ φg 7 = φg 1 := by
      simp only [hφg]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
    ring
  have hlevel := hthm4.2.2.1 (α := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨c, N₀, hc_pos, hpow⟩ :=
    hthm4.2.2.2 (α := (1 / 20 : ℝ)) (β := (4 / 5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * c) ^ 2 + 1)
  let θ_alt : ℕ → Θ := fun n ↦
    ⟨min 1 (2 * c / Real.sqrt (n : ℝ)), by
      have hnn : 0 ≤ min (1 : ℝ) (2 * c / Real.sqrt (n : ℝ)) :=
        le_min zero_le_one (by positivity)
      rw [abs_of_nonneg hnn]
      exact min_le_left _ _⟩
  have halt_tend : Tendsto (fun n : ℕ ↦
      ‖ghcmExpCondCov (P (θ_alt n))
        (fun ω ↦ X (θ_alt n) ω - f_P (θ_alt n) (Z (θ_alt n) ω))
        (fun ω ↦ Y (θ_alt n) ω - g_P (θ_alt n) (Z (θ_alt n) ω))‖) atTop (𝓝 0) := by
    have hnorm_eq : ∀ n : ℕ,
        ‖ghcmExpCondCov (P (θ_alt n))
          (fun ω ↦ X (θ_alt n) ω - f_P (θ_alt n) (Z (θ_alt n) ω))
          (fun ω ↦ Y (θ_alt n) ω - g_P (θ_alt n) (Z (θ_alt n) ω))‖ =
          min 1 (2 * c / Real.sqrt (n : ℝ)) := fun n ↦ by
      rw [hK_eval (θ_alt n), norm_smul, Real.norm_eq_abs, hE00_norm, mul_one]
      exact abs_of_nonneg (le_min zero_le_one (by positivity))
    simp_rw [hnorm_eq]
    refine squeeze_zero (fun _ ↦ le_min zero_le_one (by positivity)) (fun _ ↦ min_le_right _ _) ?_
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := 2 * c)).mul (tendsto_inv_atTop_zero.comp hsqrt_tend)
  have hfnX : ∀ (n : ℕ) (θ : Θ) (ω : WitΩ),
      (fun x : Fin n ↦ X_seq x θ ω - f_hat n θ x ω) = fun i : Fin n ↦ X_seq i θ ω :=
    fun _ _ _ ↦ funext fun _ ↦ sub_zero _
  have hfnY : ∀ (n : ℕ) (θ : Θ) (ω : WitΩ),
      (fun x : Fin n ↦ Y_seq x θ ω - g_hat n θ x ω) = fun i : Fin n ↦ Y_seq i θ ω :=
    fun _ _ _ ↦ funext fun _ ↦ sub_zero _
  have hset_eq : ∀ (n : ℕ) (θ : Θ),
      {ω : WitΩ | ghcmTest (1 / 20 : ℝ) (fun x : Fin n ↦ X_seq x θ ω - f_hat n θ x ω)
        (fun x : Fin n ↦ Y_seq x θ ω - g_hat n θ x ω) = 1} =
      {ω : WitΩ | ghcmTest (1 / 20 : ℝ) (fun i : Fin n ↦ X_seq i θ ω)
        (fun i : Fin n ↦ Y_seq i θ ω) = 1} := fun n θ ↦ by
    ext ω
    change (ghcmTest (1 / 20 : ℝ) (fun x : Fin n ↦ X_seq x θ ω - f_hat n θ x ω)
        (fun x : Fin n ↦ Y_seq x θ ω - g_hat n θ x ω) = 1) ↔
      (ghcmTest (1 / 20 : ℝ) (fun i : Fin n ↦ X_seq i θ ω)
        (fun i : Fin n ↦ Y_seq i θ ω) = 1)
    rw [hfnX n θ ω, hfnY n θ ω]
  refine ⟨Θ, WitΩ, inferInstance, P, inferInstance, X, Y, Z, X_seq, Y_seq, f_P, g_P,
    ⟨⟨θ_zero, hCI_zero⟩⟩, ?_, c, max N₀ (max N₁ 1), θ_alt, hc_pos, halt_tend, fun n hn ↦ ?_⟩
  · have hlvl_fn :
        (fun n : ℕ ↦ sSup (Set.range fun θ : {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)} ↦
          |(P θ.1).real {ω | ghcmTest (1 / 20 : ℝ)
            (fun x : Fin n ↦ X_seq x θ.1 ω - f_hat n θ.1 x ω)
            (fun x : Fin n ↦ Y_seq x θ.1 ω - g_hat n θ.1 x ω) = 1} - (1 / 20 : ℝ)|)) =
        (fun n : ℕ ↦ sSup (Set.range fun θ : {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)} ↦
          |(P θ.1).real {ω | ghcmTest (1 / 20 : ℝ)
            (fun i : Fin n ↦ X_seq i θ.1 ω)
            (fun i : Fin n ↦ Y_seq i θ.1 ω) = 1} - (1 / 20 : ℝ)|)) := by
      funext n
      congr 1
      have hrange :
          (fun θ : {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)} ↦
            |(P θ.1).real {ω | ghcmTest (1 / 20 : ℝ)
              (fun x : Fin n ↦ X_seq x θ.1 ω - f_hat n θ.1 x ω)
              (fun x : Fin n ↦ Y_seq x θ.1 ω - g_hat n θ.1 x ω) = 1} - (1 / 20 : ℝ)|) =
          (fun θ : {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)} ↦
            |(P θ.1).real {ω | ghcmTest (1 / 20 : ℝ)
              (fun i : Fin n ↦ X_seq i θ.1 ω)
              (fun i : Fin n ↦ Y_seq i θ.1 ω) = 1} - (1 / 20 : ℝ)|) := by
        funext θ
        rw [hset_eq n θ.1]
      rw [hrange]
    exact hlvl_fn ▸ hlevel
  · have hn0 : N₀ ≤ n := le_of_max_le_left hn
    have hn1 : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hn_pos : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
    have h2c_le : 2 * c / Real.sqrt (n : ℝ) ≤ 1 := by
      rw [div_le_one hrt_pos]
      have hsq : (2 * c) ^ 2 ≤ (n : ℝ) := by
        have h := hN₁.trans (Nat.cast_le.2 hn1); linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * c)]
      exact Real.sqrt_le_sqrt hsq
    have hK_norm :
        ‖ghcmExpCondCov (P (θ_alt n))
          (fun ω ↦ X (θ_alt n) ω - f_P (θ_alt n) (Z (θ_alt n) ω))
          (fun ω ↦ Y (θ_alt n) ω - g_P (θ_alt n) (Z (θ_alt n) ω))‖ =
          2 * c / Real.sqrt (n : ℝ) := by
      rw [hK_eval (θ_alt n), norm_smul, Real.norm_eq_abs, hE00_norm, mul_one]
      dsimp only [θ_alt]
      rw [min_eq_right h2c_le, abs_of_nonneg (by positivity)]
    have hgt : c / Real.sqrt (n : ℝ) <
        ‖ghcmExpCondCov (P (θ_alt n))
          (fun ω ↦ X (θ_alt n) ω - f_P (θ_alt n) (Z (θ_alt n) ω))
          (fun ω ↦ Y (θ_alt n) ω - g_P (θ_alt n) (Z (θ_alt n) ω))‖ := by
      rw [hK_norm]
      exact div_lt_div_of_pos_right (by linarith) hrt_pos
    exact ⟨hgt, hset_eq n (θ_alt n) ▸ hpow n hn0 (θ_alt n) hgt⟩

end Papers.arxiv_2101_07108
