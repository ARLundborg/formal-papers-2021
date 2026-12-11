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

public import Papers.arxiv_2101_07108.UniformConvergence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Uniform CDF Convergence, Sequential Tightness, and Uniform Slutsky's Lemma (Appendix B, Part 2)

Formalization of **Propositions 13–15 (`article.tex:2494–2621`)** of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`):

- **Proposition 13 (`prop:uniform-convergence-of-distribution-functions`,
  `article.tex:2494–2500`)**: `prop13_uniform_conv_cdf`.
- **Proposition 14 (`prop:uniform-convergence-in-distribution-implies-sequential-tightness`,
  `article.tex:2532–2535`)**: `prop14_uniform_conv_distrib_implies_seq_tight`.
- **Proposition 15 (`prop:uniform-slutsky`, `article.tex:2568–2575`)**:
  `prop15_uniform_slutsky_add`, `prop15_uniform_slutsky_smul`, `prop15_uniform_slutsky`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## 1. Proposition 13: Uniform Convergence of Cumulative Distribution Functions -/

private noncomputable def cdfRamp (z r : ℝ) (y : ℝ) : ℝ :=
  max 0 (min 1 (1 - (y - z) / r))

private lemma cdfRamp_mem_lipschitzBoundedBySet (z : ℝ) {r : ℝ} (hr : 0 < r) :
    cdfRamp z r ∈ Metric.lipschitzBoundedBySet ℝ r⁻¹ 1 := by
  refine Metric.mem_lipschitzBoundedBySet_iff.mpr ⟨fun y ↦ ?_, fun x y ↦ ?_⟩
  · have h0 : 0 ≤ cdfRamp z r y := le_max_left _ _
    have h1 : cdfRamp z r y ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_of_nonneg h0]
    exact h1
  · dsimp only [cdfRamp]
    have hmax : |max (0 : ℝ) (min 1 (1 - (x - z) / r)) - max 0 (min 1 (1 - (y - z) / r))| ≤
        |min (1 : ℝ) (1 - (x - z) / r) - min 1 (1 - (y - z) / r)| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
          (min 1 (1 - (x - z) / r)) (min 1 (1 - (y - z) / r))
    have hmin : |min (1 : ℝ) (1 - (x - z) / r) - min 1 (1 - (y - z) / r)| ≤
        |(1 - (x - z) / r) - (1 - (y - z) / r)| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul
          (1 - (x - z) / r) (1 - (y - z) / r)
    have hlin : |(1 - (x - z) / r) - (1 - (y - z) / r)| = r⁻¹ * dist x y := by
      rw [show (1 - (x - z) / r) - (1 - (y - z) / r) = -((x - y) / r) by ring,
        abs_neg, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), Real.dist_eq]
    exact (hmax.trans hmin).trans_eq hlin

private lemma cdfRamp_eq_one_of_le {z r y : ℝ} (hr : 0 < r) (hy : y ≤ z) :
    cdfRamp z r y = 1 := by
  dsimp only [cdfRamp]
  have hge : 1 ≤ 1 - (y - z) / r := by
    have : (y - z) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma cdfRamp_eq_zero_of_ge {z r y : ℝ} (hr : 0 < r) (hy : z + r ≤ y) :
    cdfRamp z r y = 0 := by
  dsimp only [cdfRamp]
  have hle : 1 - (y - z) / r ≤ 0 := by
    have : 1 ≤ (y - z) / r := (one_le_div hr).2 (by linarith)
    linarith
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma prop13_pointwise_cdf_of_dBL {Θ Ω : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → ℝ} {X : Θ → Ω → ℝ}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (huac : IsUniformlyAbsCont P X μ)
    (hconv : UniformlyConvergesInDistrib P X_seq X) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |cdf ((P θ).map (X_seq n θ)) z - cdf ((P θ).map (X θ)) z|)) atTop (𝓝 0) := by
  have hprob_seq : ∀ n θ, IsProbabilityMeasure ((P θ).map (X_seq n θ)) :=
    fun n θ ↦ (Measure.isProbabilityMeasure_map_iff (hX_seq n θ)).2 inferInstance
  have hprob_lim : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  have hG_cont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huac (ε / 3) (by positivity)
  obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt δ hδ_pos
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hμ_hi : μ (Set.Ioc z (z + r / 2)) < ENNReal.ofReal δ := by
    have h1 : μ.real (Set.Ioc z (z + r / 2)) < δ := by
      rw [μ.measureReal_Ioc_eq_cdf_sub (by linarith)]
      have hd := @hr_cont (z + r / 2) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr2_pos]; linarith)
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt hd
    rw [← ofReal_measureReal_eq μ _]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 h1
  have hμ_lo : μ (Set.Ioc (z - r / 2) z) < ENNReal.ofReal δ := by
    have h1 : μ.real (Set.Ioc (z - r / 2) z) < δ := by
      rw [μ.measureReal_Ioc_eq_cdf_sub (by linarith)]
      have hd := @hr_cont (z - r / 2) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr2_pos]; linarith)
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (le_abs_self _).trans_lt hd
    rw [← ofReal_measureReal_eq μ _]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 h1
  have hu_hi := hδ (Set.Ioc z (z + r / 2)) measurableSet_Ioc hμ_hi
  have hu_lo := hδ (Set.Ioc (z - r / 2) z) measurableSet_Ioc hμ_lo
  let C : ℝ := max (r / 2)⁻¹ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [(Metric.tendsto_nhds.mp hconv) (ε / (3 * C)) (by positivity)] with n hn
  have hs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦ dBL (P θ) (X_seq n θ) (X θ)) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact dBL_nonneg _ _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn] at hn
  have hbdd_dBL : BddAbove (Set.range fun θ : Θ ↦ dBL (P θ) (X_seq n θ) (X θ)) :=
    ⟨2, by rintro _ ⟨θ, rfl⟩; exact dBL_le_two (P θ) (X_seq n θ) (X θ)⟩
  have hbdd_hi : BddAbove
      (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real (Set.Ioc z (z + r / 2))) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩; have := hprob_lim θ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hbdd_lo : BddAbove
      (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real (Set.Ioc (z - r / 2) z)) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩; have := hprob_lim θ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hpt_θ : ∀ θ : Θ,
      |cdf ((P θ).map (X_seq n θ)) z - cdf ((P θ).map (X θ)) z| ≤ 2 * ε / 3 := fun θ ↦ by
    have := hprob_seq n θ
    have := hprob_lim θ
    let νn := (P θ).map (X_seq n θ)
    let ν := (P θ).map (X θ)
    have hd_θ : C * dBL (P θ) (X_seq n θ) (X θ) ≤ ε / 3 := by
      have h1 : dBL (P θ) (X_seq n θ) (X θ) ≤ ε / (3 * C) :=
        ((le_csSup hbdd_dBL ⟨θ, rfl⟩).trans_lt hn).le
      calc C * dBL (P θ) (X_seq n θ) (X θ)
          ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
        _ = ε / 3 := by field_simp [hC_pos.ne']
    have hhi_θ : cdf ν (z + r / 2) - cdf ν z ≤ ε / 3 := by
      rw [← ν.measureReal_Ioc_eq_cdf_sub (by linarith)]
      exact ((le_csSup hbdd_hi ⟨θ, rfl⟩).trans_lt hu_hi).le
    have hlo_θ : cdf ν z - cdf ν (z - r / 2) ≤ ε / 3 := by
      rw [← ν.measureReal_Ioc_eq_cdf_sub (by linarith)]
      exact ((le_csSup hbdd_lo ⟨θ, rfl⟩).trans_lt hu_lo).le
    have hramp_int : ∀ (a : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable (cdfRamp a (r / 2)) ρ :=
      fun a ρ _ ↦ MeasureTheory.integrable_of_mem_lipschitzBoundedBySet
        (cdfRamp_mem_lipschitzBoundedBySet a hr2_pos)
    have hramp_bounds : ∀ (a : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        cdf ρ a ≤ ∫ y, cdfRamp a (r / 2) y ∂ρ ∧
          ∫ y, cdfRamp a (r / 2) y ∂ρ ≤ cdf ρ (a + r / 2) := fun a ρ _ ↦ by
      constructor
      · have h1 : cdf ρ a = ∫ y, (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) y ∂ρ := by
          rw [integral_indicator measurableSet_Iic, integral_const, cdf_eq_real]
          simp [Measure.real_def]
        rw [h1]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
          (hramp_int a ρ) fun y ↦ ?_
        by_cases hy : y ≤ a
        · rw [Set.indicator_of_mem hy, cdfRamp_eq_one_of_le hr2_pos hy]
        · rw [Set.indicator_of_notMem hy]
          exact le_max_left 0 _
      · have h2 : cdf ρ (a + r / 2) =
            ∫ y, (Set.Iic (a + r / 2)).indicator (fun _ ↦ (1 : ℝ)) y ∂ρ := by
          rw [integral_indicator measurableSet_Iic, integral_const, cdf_eq_real]
          simp [Measure.real_def]
        rw [h2]
        refine integral_mono (hramp_int a ρ)
          ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) fun y ↦ ?_
        by_cases hy : y ≤ a + r / 2
        · rw [Set.indicator_of_mem hy]
          exact max_le zero_le_one (min_le_left _ _)
        · rw [Set.indicator_of_notMem hy,
            cdfRamp_eq_zero_of_ge hr2_pos (not_le.mp hy).le]
    have hpair1 := MeasureTheory.abs_integral_sub_le_of_mem_lipschitzBoundedBySet
      (μ := νn) (ν := ν) (cdfRamp_mem_lipschitzBoundedBySet z hr2_pos)
    have hpair2 := MeasureTheory.abs_integral_sub_le_of_mem_lipschitzBoundedBySet
      (μ := νn) (ν := ν) (cdfRamp_mem_lipschitzBoundedBySet (z - r / 2) hr2_pos)
    have hub : cdf νn z - cdf ν z ≤ 2 * ε / 3 := by
      have hb1 := (hramp_bounds z νn).1
      have hb2 := (hramp_bounds z ν).2
      have hp1 : ∫ y, cdfRamp z (r / 2) y ∂νn - ∫ y, cdfRamp z (r / 2) y ∂ν ≤
          C * dBL (P θ) (X_seq n θ) (X θ) := (le_abs_self _).trans hpair1
      linarith
    have hlb : cdf ν z - cdf νn z ≤ 2 * ε / 3 := by
      have hb1 := (hramp_bounds (z - r / 2) ν).1
      have hb2 := (hramp_bounds (z - r / 2) νn).2
      rw [sub_add_cancel] at hb2
      have hp2 : ∫ y, cdfRamp (z - r / 2) (r / 2) y ∂ν -
          ∫ y, cdfRamp (z - r / 2) (r / 2) y ∂νn ≤
          C * dBL (P θ) (X_seq n θ) (X θ) := by
        rw [← neg_sub]; exact (neg_le_abs _).trans hpair2
      linarith
    exact abs_sub_le_iff.mpr ⟨hub, hlb⟩
  have hs_nn2 : 0 ≤ sSup (Set.range fun θ : Θ ↦
      |cdf ((P θ).map (X_seq n θ)) z - cdf ((P θ).map (X θ)) z|) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn2]
  exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt_θ θ)).trans_lt
    (by linarith)

private lemma prop13_forward {Θ Ω : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → ℝ} {X : Θ → Ω → ℝ}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (huac : IsUniformlyAbsCont P X μ)
    (hconv : UniformlyConvergesInDistrib P X_seq X) :
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        sSup (Set.range fun θ : Θ ↦
          |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|)))
      atTop (𝓝 0) := by
  have hprob_seq : ∀ n θ, IsProbabilityMeasure ((P θ).map (X_seq n θ)) :=
    fun n θ ↦ (Measure.isProbabilityMeasure_map_iff (hX_seq n θ)).2 inferInstance
  have hprob_lim : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  have hG_cont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hG_bot : Tendsto (cdf μ) atBot (𝓝 0) := tendsto_cdf_atBot μ
  have hG_top : Tendsto (cdf μ) atTop (𝓝 1) := tendsto_cdf_atTop μ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := huac η hη
  obtain ⟨u, hu⟩ := (hG_bot.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ))).exists
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp
    (hG_top.eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  let v : ℝ := max (u + 1) v₀
  have huv : u < v := (lt_add_one u).trans_le (le_max_left _ _)
  have hv : 1 - δ < cdf μ v := hv₀ v (le_max_right _ _)
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc u v) hG_cont.continuousOn)
    δ hδ_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((v - u) / δ_uc)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let s : ℝ := (v - u) / ((m : ℝ) + 1)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr huv) hm1
  let t : Fin (m + 2) → ℝ := fun k ↦ u + (k.1 : ℝ) * s
  let kTop : Fin (m + 2) := Fin.last (m + 1)
  have ht0 : t 0 = u := by simp [t]
  have htn : t kTop = v := by
    dsimp [t, kTop, s]; push_cast; rw [mul_div_cancel₀ _ hm1.ne']; ring
  have ht_mem (k : Fin (m + 2)) : t k ∈ Set.Icc u v := by
    have hk_le : (k.1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have hmul := (mul_le_mul_of_nonneg_right hk_le hs_pos.le).trans_eq
      (mul_div_cancel₀ _ hm1.ne')
    exact ⟨le_add_of_nonneg_right (mul_nonneg k.1.cast_nonneg hs_pos.le),
      by dsimp [t]; linarith⟩
  have hμ_t0 : μ (Set.Iic (t 0)) < ENNReal.ofReal δ := by
    rw [ht0, ← ofReal_measureReal_eq μ _, ← cdf_eq_real]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hu
  have hμ_tn : μ (Set.Ioi (t kTop)) < ENNReal.ofReal δ := by
    rw [htn, ← ofReal_measureReal_eq μ _]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 ?_
    have hcompl : Set.Ioi v = (Set.Iic v)ᶜ := by ext y; simp
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
    linarith
  have hμ_step {k : ℕ} (hk : k < m + 1) :
      μ (Set.Ioc (t ⟨k, Nat.lt_succ_of_lt hk⟩) (t ⟨k + 1, Nat.succ_lt_succ hk⟩)) <
        ENNReal.ofReal δ := by
    let k₀ : Fin (m + 2) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let k₁ : Fin (m + 2) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hlt_t : t k₀ < t k₁ := by
      have hdiff : t k₁ - t k₀ = s := by dsimp [t, k₀, k₁]; push_cast; ring
      linarith
    have hdist : dist (t k₁) (t k₀) < δ_uc := by
      have hdiff : t k₁ - t k₀ = s := by dsimp [t, k₀, k₁]; push_cast; ring
      rw [Real.dist_eq, hdiff, abs_of_pos hs_pos, div_lt_iff₀ hm1]
      linarith [(div_lt_iff₀ hδ_uc_pos).mp hm]
    have hφd := hδ_uc _ (ht_mem k₁) _ (ht_mem k₀) hdist
    rw [Real.dist_eq] at hφd
    rw [← ofReal_measureReal_eq μ _,
      μ.measureReal_Ioc_eq_cdf_sub hlt_t.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 ((le_abs_self _).trans_lt hφd)
  have hbdd_meas (B : Set ℝ) :
      BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real B) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩; have := hprob_lim θ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hθ_t0 : ∀ θ : Θ, cdf ((P θ).map (X θ)) (t 0) ≤ η := fun θ ↦ by
    have := hprob_lim θ
    rw [cdf_eq_real]
    exact ((le_csSup (hbdd_meas _) ⟨θ, rfl⟩).trans_lt
      (hδ _ measurableSet_Iic hμ_t0)).le
  have hθ_tn : ∀ θ : Θ, 1 - η ≤ cdf ((P θ).map (X θ)) (t kTop) := fun θ ↦ by
    have := hprob_lim θ
    have h1 : ((P θ).map (X θ)).real (Set.Ioi (t kTop)) ≤ η :=
      ((le_csSup (hbdd_meas _) ⟨θ, rfl⟩).trans_lt
        (hδ _ measurableSet_Ioi hμ_tn)).le
    have hcompl : Set.Ioi (t kTop) = (Set.Iic (t kTop))ᶜ := by ext y; simp
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real] at h1
    linarith
  have hθ_step : ∀ {k : ℕ} (hk : k < m + 1) (θ : Θ),
      cdf ((P θ).map (X θ)) (t ⟨k + 1, Nat.succ_lt_succ hk⟩) -
        cdf ((P θ).map (X θ)) (t ⟨k, Nat.lt_succ_of_lt hk⟩) ≤ η := fun {k} hk θ ↦ by
    have := hprob_lim θ
    have hlt_t : t ⟨k, Nat.lt_succ_of_lt hk⟩ < t ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
      have hdiff : t ⟨k + 1, Nat.succ_lt_succ hk⟩ - t ⟨k, Nat.lt_succ_of_lt hk⟩ = s := by
        dsimp [t]; push_cast; ring
      linarith
    rw [← ((P θ).map (X θ)).measureReal_Ioc_eq_cdf_sub hlt_t.le]
    exact ((le_csSup (hbdd_meas _) ⟨θ, rfl⟩).trans_lt
      (hδ _ measurableSet_Ioc (hμ_step hk))).le
  have hev_grid : ∀ᶠ n in atTop, ∀ k : Fin (m + 2),
      sSup (Set.range fun θ : Θ ↦
        |cdf ((P θ).map (X_seq n θ)) (t k) - cdf ((P θ).map (X θ)) (t k)|) < η :=
    eventually_all.mpr fun k ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp
        (prop13_pointwise_cdf_of_dBL P hX_seq hX huac hconv (t k))) η hη] with n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _))] at hn
  filter_upwards [hev_grid] with n hn_grid
  have hbdd_grid (k : Fin (m + 2)) :
      BddAbove (Set.range fun θ : Θ ↦
        |cdf ((P θ).map (X_seq n θ)) (t k) - cdf ((P θ).map (X θ)) (t k)|) :=
    ⟨2, by
      rintro _ ⟨θ, rfl⟩
      have := hprob_seq n θ
      have := hprob_lim θ
      exact ((abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _))
        ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)))).trans_eq (by norm_num)⟩
  have hpt_all : ∀ (x : ℝ) (θ : Θ),
      |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x| ≤ 2 * η := fun x θ ↦ by
    have := hprob_seq n θ
    have := hprob_lim θ
    let Fn := cdf ((P θ).map (X_seq n θ))
    let F := cdf ((P θ).map (X θ))
    have hF_mono : Monotone F := monotone_cdf _
    have hFn_mono : Monotone Fn := monotone_cdf _
    have hg : ∀ k : Fin (m + 2), |Fn (t k) - F (t k)| ≤ η :=
      fun k ↦ ((le_csSup (hbdd_grid k) ⟨θ, rfl⟩).trans_lt (hn_grid k)).le
    by_cases hx0 : x ≤ t 0
    · have hg0 : Fn (t 0) - F (t 0) ≤ η := (le_abs_self _).trans (hg 0)
      exact abs_sub_le_iff.mpr
        ⟨by linarith [hFn_mono hx0, hθ_t0 θ, cdf_nonneg ((P θ).map (X θ)) x],
         by linarith [hF_mono hx0, hθ_t0 θ, cdf_nonneg ((P θ).map (X_seq n θ)) x]⟩
    · by_cases hx1 : t kTop ≤ x
      · have hgm : F (t kTop) - Fn (t kTop) ≤ η := by
          rw [← neg_sub]; exact (neg_le_abs _).trans (hg kTop)
        exact abs_sub_le_iff.mpr
          ⟨by linarith [hF_mono hx1, hθ_tn θ, cdf_le_one ((P θ).map (X_seq n θ)) x],
           by linarith [hFn_mono hx1, hθ_tn θ, cdf_le_one ((P θ).map (X θ)) x]⟩
      · push Not at hx0 hx1
        let r_idx : ℝ := (x - u) / s
        let k : ℕ := ⌊r_idx⌋₊
        have hxu_nn : 0 ≤ r_idx := div_nonneg (by rw [ht0] at hx0; linarith) hs_pos.le
        have hk_lt : k < m + 1 := (Nat.floor_lt hxu_nn).mpr <| by
          rw [div_lt_iff₀ hs_pos]
          rw [htn] at hx1
          dsimp [s]; push_cast; rw [mul_div_cancel₀ _ hm1.ne']; linarith
        let k₀ : Fin (m + 2) := ⟨k, Nat.lt_succ_of_lt hk_lt⟩
        let k₁ : Fin (m + 2) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
        have hlo : t k₀ ≤ x := by
          dsimp [t, k₀]; linarith [(le_div_iff₀ hs_pos).mp (Nat.floor_le hxu_nn)]
        have hhi : x ≤ t k₁ := by
          dsimp [t, k₁]; push_cast
          linarith [(div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one r_idx)]
        have hgk : F (t k₀) - Fn (t k₀) ≤ η := by
          rw [← neg_sub]; exact (neg_le_abs _).trans (hg k₀)
        have hgk1 : Fn (t k₁) - F (t k₁) ≤ η := (le_abs_self _).trans (hg k₁)
        have hst := hθ_step hk_lt θ
        exact abs_sub_le_iff.mpr ⟨by linarith [hFn_mono hhi, hF_mono hlo],
          by linarith [hFn_mono hlo, hF_mono hhi]⟩
  have houter_nn : 0 ≤ sSup (Set.range fun x : ℝ ↦
      sSup (Set.range fun θ : Θ ↦
        |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|)) :=
    Real.sSup_nonneg (by
      rintro _ ⟨x, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg houter_nn]
  refine (csSup_le (Set.range_nonempty _) ?_).trans_lt (show 2 * η < ε by dsimp [η]; linarith)
  rintro _ ⟨x, rfl⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt_all x θ)

private lemma prop13_backward {Θ Ω : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → ℝ} {X : Θ → Ω → ℝ}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (huac : IsUniformlyAbsCont P X μ)
    (hcdf : Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        sSup (Set.range fun θ : Θ ↦
          |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|)))
      atTop (𝓝 0)) :
    UniformlyConvergesInDistrib P X_seq X := by
  have hprob_seq : ∀ n θ, IsProbabilityMeasure ((P θ).map (X_seq n θ)) :=
    fun n θ ↦ (Measure.isProbabilityMeasure_map_iff (hX_seq n θ)).2 inferInstance
  have hprob_lim : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  have hG_bot : Tendsto (cdf μ) atBot (𝓝 0) := tendsto_cdf_atBot μ
  have hG_top : Tendsto (cdf μ) atTop (𝓝 1) := tendsto_cdf_atTop μ
  unfold UniformlyConvergesInDistrib
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huac (ε / 10) (by positivity)
  obtain ⟨u, hu⟩ := (hG_bot.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ))).exists
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp
    (hG_top.eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  let v : ℝ := max (u + 1) v₀
  have huv : u < v := (lt_add_one u).trans_le (le_max_left _ _)
  have hv : 1 - δ < cdf μ v := hv₀ v (le_max_right _ _)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((v - u) / (ε / 10))
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let h_step : ℝ := (v - u) / ((M : ℝ) + 1)
  have hh_pos : 0 < h_step := div_pos (sub_pos.mpr huv) hM1
  have hh_lt : h_step < ε / 10 := by
    dsimp only [h_step]
    rw [div_lt_iff₀ hM1]
    linarith [(div_lt_iff₀ (show (0 : ℝ) < ε / 10 by positivity)).mp hM_gt]
  let a : ℕ → ℝ := fun j ↦ u + (j : ℝ) * h_step
  have haM : a (M + 1) = v := by
    dsimp [a, h_step]; push_cast; rw [mul_div_cancel₀ _ hM1.ne']; ring
  have hμ_u : μ (Set.Iic u) < ENNReal.ofReal δ := by
    rw [← ofReal_measureReal_eq μ _, ← cdf_eq_real]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hu
  have hμ_v : μ (Set.Ioi v) < ENNReal.ofReal δ := by
    rw [← ofReal_measureReal_eq μ _]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 ?_
    have hcompl : Set.Ioi v = (Set.Iic v)ᶜ := by ext y; simp
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
    linarith
  have hbdd_meas (B : Set ℝ) :
      BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real B) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩; have := hprob_lim θ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hlim_u : ∀ θ : Θ, cdf ((P θ).map (X θ)) u ≤ ε / 10 := fun θ ↦ by
    have := hprob_lim θ
    rw [cdf_eq_real]
    exact ((le_csSup (hbdd_meas _) ⟨θ, rfl⟩).trans_lt (hδ _ measurableSet_Iic hμ_u)).le
  have hlim_v : ∀ θ : Θ, 1 - cdf ((P θ).map (X θ)) v ≤ ε / 10 := fun θ ↦ by
    have := hprob_lim θ
    have hcompl : Set.Ioi v = (Set.Iic v)ᶜ := by ext y; simp
    have h1 : ((P θ).map (X θ)).real (Set.Ioi v) ≤ ε / 10 :=
      ((le_csSup (hbdd_meas _) ⟨θ, rfl⟩).trans_lt (hδ _ measurableSet_Ioi hμ_v)).le
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real] at h1
    exact h1
  let τ : ℝ := ε / (20 * ((M : ℝ) + 1))
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ ε / 10 := by
    dsimp only [τ]
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp hcdf) τ hτ_pos] with n hn_cdf
  have houter_nn : 0 ≤ sSup (Set.range fun x : ℝ ↦
      sSup (Set.range fun θ : Θ ↦
        |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|)) :=
    Real.sSup_nonneg (by
      rintro _ ⟨x, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg houter_nn] at hn_cdf
  have hbdd_inner (x : ℝ) : BddAbove (Set.range fun θ : Θ ↦
      |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|) :=
    ⟨2, by
      rintro _ ⟨θ, rfl⟩
      have := hprob_seq n θ
      have := hprob_lim θ
      exact ((abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _))
        ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)))).trans_eq (by norm_num)⟩
  have hbdd_outer : BddAbove (Set.range fun x : ℝ ↦
      sSup (Set.range fun θ : Θ ↦
        |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x|)) :=
    ⟨2, by
      rintro _ ⟨x, rfl⟩
      exact csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨θ, rfl⟩
            have := hprob_seq n θ
            have := hprob_lim θ
            exact ((abs_sub _ _).trans (add_le_add
              ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _))
              ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)))).trans_eq
              (by norm_num))⟩
  have hcdf_pt : ∀ (x : ℝ) (θ : Θ),
      |cdf ((P θ).map (X_seq n θ)) x - cdf ((P θ).map (X θ)) x| ≤ τ := fun x θ ↦
    ((le_csSup (hbdd_inner x) ⟨θ, rfl⟩).trans
      (le_csSup hbdd_outer ⟨x, rfl⟩)).trans hn_cdf.le
  have hpt_dBL : ∀ θ : Θ, dBL (P θ) (X_seq n θ) (X θ) ≤ 9 * ε / 10 := fun θ ↦ by
    have := hprob_seq n θ
    have := hprob_lim θ
    let νn := (P θ).map (X_seq n θ)
    let ν := (P θ).map (X θ)
    refine MeasureTheory.boundedLipDist_le_of_forall fun f hf ↦ ?_
    obtain ⟨hf_lip, hf_bdd⟩ := Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one.mp hf
    let stepFn : ℝ → ℝ := fun x ↦
      ∑ j ∈ Finset.range (M + 1),
        (Set.Ioc (a j) (a (j + 1))).indicator (fun _ ↦ f (a j)) x
    have hstep_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable stepFn ρ :=
      fun ρ _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_const (f (a j))).indicator measurableSet_Ioc
    have hstep_eval : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        ∫ x, stepFn x ∂ρ =
          ∑ j ∈ Finset.range (M + 1), f (a j) * (cdf ρ (a (j + 1)) - cdf ρ (a j)) := by
      intro ρ _
      dsimp only [stepFn]
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_const (f (a j))).indicator measurableSet_Ioc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt_a : a j < a (j + 1) := by
        dsimp only [a]; push_cast; linarith
      rw [integral_indicator measurableSet_Ioc, integral_const, Measure.real_def,
        Measure.restrict_apply_univ, ← Measure.real_def,
        smul_eq_mul, mul_comm, ρ.measureReal_Ioc_eq_cdf_sub hlt_a.le]
    have hpart_Ioc : ∀ x ∈ Set.Ioc u v,
        ∃! j : ℕ, j < M + 1 ∧ x ∈ Set.Ioc (a j) (a (j + 1)) := by
      intro x hx
      let q : ℝ := (x - u) / h_step
      have hq_pos : 0 < q := div_pos (sub_pos.mpr hx.1) hh_pos
      let j₀ : ℕ := ⌈q⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈q⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
      have hj₀_lt : j₀ < M + 1 := by
        have hceil_le : ⌈q⌉₊ ≤ M + 1 := Nat.ceil_le.mpr <| by
          dsimp only [q, h_step]
          rw [div_le_iff₀ hh_pos]
          have : ((M + 1 : ℕ) : ℝ) * ((v - u) / ((M : ℝ) + 1)) = v - u := by
            push_cast; exact mul_div_cancel₀ _ hM1.ne'
          linarith [hx.2]
        omega
      have hx_j₀ : x ∈ Set.Ioc (a j₀) (a (j₀ + 1)) := by
        have h1 : (j₀ : ℝ) < q := by
          have : (⌈q⌉₊ : ℝ) - 1 < q := by
            have hlt := Nat.ceil_lt_add_one hq_pos.le
            linarith
          have hj_eq : (j₀ : ℝ) = (⌈q⌉₊ : ℝ) - 1 := by
            dsimp only [j₀]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
          rwa [hj_eq]
        have h2 : q ≤ ((j₀ + 1 : ℕ) : ℝ) := by
          have hj1 : j₀ + 1 = ⌈q⌉₊ := by omega
          rw [hj1]; exact Nat.le_ceil q
        constructor
        · dsimp only [a]; linarith [(lt_div_iff₀ hh_pos).mp h1]
        · dsimp only [a]; linarith [(div_le_iff₀ hh_pos).mp h2]
      refine ⟨j₀, ⟨hj₀_lt, hx_j₀⟩, fun j ⟨_, hxj⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_a : a (j + 1) ≤ a j₀ := by
          dsimp only [a]
          have : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hlt
          nlinarith
        linarith [hxj.2, hx_j₀.1]
      · have hle_a : a (j₀ + 1) ≤ a j := by
          dsimp only [a]
          have : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
          nlinarith
        linarith [hx_j₀.2, hxj.1]
    have hpt_err : ∀ x : ℝ,
        |f x - stepFn x| ≤
          h_step + ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) x +
            (Set.Ioi v).indicator (fun _ ↦ (1 : ℝ)) x) := fun x ↦ by
      by_cases hxu : x ≤ u
      · have hst0 : stepFn x = 0 := Finset.sum_eq_zero fun j _ ↦
          Set.indicator_of_notMem (fun hx ↦ by
            have hu_le : u ≤ a j := by
              dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
            linarith [hx.1]) _
        rw [hst0, sub_zero, Set.indicator_of_mem hxu,
          Set.indicator_of_notMem (show x ∉ Set.Ioi v by simp; linarith), add_zero]
        have hfb : |f x| ≤ 1 := by simpa only [Real.norm_eq_abs] using hf_bdd x
        linarith
      · by_cases hxv : v < x
        · have hst0 : stepFn x = 0 := Finset.sum_eq_zero fun j hj ↦
            Set.indicator_of_notMem (fun hx ↦ by
              have ha_le : a (j + 1) ≤ v := by
                rw [← haM]; dsimp only [a]
                have : ((j + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Finset.mem_range.mp hj
                nlinarith
              linarith [hx.2]) _
          rw [hst0, sub_zero,
            Set.indicator_of_notMem (show x ∉ Set.Iic u by simp; linarith),
            Set.indicator_of_mem hxv, zero_add]
          have hfb : |f x| ≤ 1 := by simpa only [Real.norm_eq_abs] using hf_bdd x
          linarith
        · push Not at hxu hxv
          obtain ⟨j₀, ⟨hj₀_lt, hxj₀⟩, hj₀_uniq⟩ := hpart_Ioc x ⟨hxu, hxv⟩
          have hst_eq : stepFn x = f (a j₀) := by
            dsimp only [stepFn]
            rw [Finset.sum_eq_single j₀
              (fun j hj hne ↦ Set.indicator_of_notMem (fun hxj ↦
                hne (hj₀_uniq j ⟨Finset.mem_range.mp hj, hxj⟩)) _)
              (fun hnot ↦ (hnot (Finset.mem_range.mpr hj₀_lt)).elim),
              Set.indicator_of_mem hxj₀]
          rw [hst_eq, Set.indicator_of_notMem (show x ∉ Set.Iic u by simp; linarith),
            Set.indicator_of_notMem (show x ∉ Set.Ioi v by simp; linarith), add_zero, add_zero]
          have hlip := hf_lip.dist_le_mul x (a j₀)
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
          have hdx : |x - a j₀| ≤ h_step := by
            have hdiff : a (j₀ + 1) - a j₀ = h_step := by dsimp [a]; push_cast; ring
            rw [abs_of_pos (sub_pos.mpr hxj₀.1)]
            linarith [hxj₀.2]
          exact hlip.trans hdx
    have herr_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        |∫ x, f x ∂ρ - ∫ x, stepFn x ∂ρ| ≤ h_step + cdf ρ u + (1 - cdf ρ v) := by
      intro ρ _
      have hf_int : Integrable f ρ := MeasureTheory.integrable_of_mem_lipschitzUnitSet hf
      rw [← integral_sub hf_int (hstep_int ρ), ← Real.norm_eq_abs]
      have hdom_int : Integrable (fun x ↦ h_step +
          ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) x +
            (Set.Ioi v).indicator (fun _ ↦ (1 : ℝ)) x)) ρ :=
        (integrable_const h_step).add
          (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).add
            ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi))
      calc ‖∫ x, (f x - stepFn x) ∂ρ‖
          ≤ ∫ x, |f x - stepFn x| ∂ρ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ f x - stepFn x)
        _ ≤ ∫ x, (h_step + ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) x +
              (Set.Ioi v).indicator (fun _ ↦ (1 : ℝ)) x)) ∂ρ :=
            integral_mono (hf_int.sub (hstep_int ρ)).abs hdom_int hpt_err
        _ = h_step + cdf ρ u + (1 - cdf ρ v) := by
            have hi1 : Integrable ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ))) ρ :=
              (integrable_const (1 : ℝ)).indicator measurableSet_Iic
            have hi2 : Integrable ((Set.Ioi v).indicator (fun _ ↦ (1 : ℝ))) ρ :=
              (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
            rw [integral_add (integrable_const h_step) (hi1.fun_add hi2),
              integral_add hi1 hi2,
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_indicator measurableSet_Iic, integral_const, Measure.real_def,
              Measure.restrict_apply_univ, ← Measure.real_def, smul_eq_mul, mul_one,
              ← cdf_eq_real,
              integral_indicator measurableSet_Ioi, integral_const, Measure.real_def,
              Measure.restrict_apply_univ, ← Measure.real_def, smul_eq_mul, mul_one]
            have hcompl : Set.Ioi v = (Set.Iic v)ᶜ := by ext y; simp
            rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
            ring
    have hstep_diff : |∫ x, stepFn x ∂νn - ∫ x, stepFn x ∂ν| ≤ ε / 10 := by
      rw [hstep_eval νn, hstep_eval ν, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range (M + 1),
            (f (a j) * (cdf νn (a (j + 1)) - cdf νn (a j)) -
              f (a j) * (cdf ν (a (j + 1)) - cdf ν (a j)))|
          ≤ ∑ j ∈ Finset.range (M + 1),
              |f (a j) * ((cdf νn (a (j + 1)) - cdf ν (a (j + 1))) -
                (cdf νn (a j) - cdf ν (a j)))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
        _ ≤ ∑ _ ∈ Finset.range (M + 1), (2 * τ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hfb : |f (a j)| ≤ 1 := by
              simpa only [Real.norm_eq_abs] using hf_bdd (a j)
            have h1 := hcdf_pt (a (j + 1)) θ
            have h2 := hcdf_pt (a j) θ
            have h3 : |(cdf νn (a (j + 1)) - cdf ν (a (j + 1))) -
                (cdf νn (a j) - cdf ν (a j))| ≤ 2 * τ :=
              (abs_sub _ _).trans (by linarith)
            nlinarith [abs_nonneg (f (a j))]
        _ = (((M + 1 : ℕ) : ℝ)) * (2 * τ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ε / 10 := by
            dsimp only [τ]; push_cast; field_simp [hM1.ne']; ring
    have hνn_u : cdf νn u ≤ 2 * ε / 10 := by
      have h1 : cdf νn u - cdf ν u ≤ τ := (le_abs_self _).trans (hcdf_pt u θ)
      linarith [hlim_u θ]
    have hνn_v : 1 - cdf νn v ≤ 2 * ε / 10 := by
      have h1 : cdf ν v - cdf νn v ≤ τ := by
        rw [← neg_sub]; exact (neg_le_abs _).trans (hcdf_pt v θ)
      linarith [hlim_v θ]
    have he1 := herr_int νn
    have he2 := herr_int ν
    dsimp only [ν] at he2
    calc |∫ x, f x ∂νn - ∫ x, f x ∂ν|
        = |(∫ x, f x ∂νn - ∫ x, stepFn x ∂νn) +
            (∫ x, stepFn x ∂νn - ∫ x, stepFn x ∂ν) +
            -(∫ x, f x ∂ν - ∫ x, stepFn x ∂ν)| := by ring_nf
      _ ≤ |∫ x, f x ∂νn - ∫ x, stepFn x ∂νn| +
            |∫ x, stepFn x ∂νn - ∫ x, stepFn x ∂ν| +
            |∫ x, f x ∂ν - ∫ x, stepFn x ∂ν| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 9 * ε / 10 := by linarith [hlim_u θ, hlim_v θ]
  have hs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦ dBL (P θ) (X_seq n θ) (X θ)) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact dBL_nonneg _ _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]
  exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt_dBL θ)).trans_lt
    (by linarith)

/-- **Proposition 13 (`prop:uniform-convergence-of-distribution-functions`,
`article.tex:2494–2528`)**: let $(X_{n, \theta})$ and $(X_\theta)$ be real-valued random variables
and assume $(X_\theta)_{\theta \in \Theta}$ is uniformly absolutely continuous with respect to an
atomless probability measure $\mu$ (`[IsProbabilityMeasure μ] [NullSingletonClass μ]`). Then
$X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$ if and only if
\[
  \lim_{n \to \infty} \sup_{x \in \mathbb{R}} \sup_{\theta \in \Theta}
    |\mathbb{P}_\theta(X_{n, \theta} \le x) - \mathbb{P}_\theta(X_\theta \le x)| = 0.
\] -/
theorem prop13_uniform_conv_cdf {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → ℝ} {X : Θ → Ω → ℝ}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (huac : IsUniformlyAbsCont P X μ) :
    UniformlyConvergesInDistrib P X_seq X ↔
      Tendsto
        (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
          sSup (Set.range fun θ : Θ ↦
            |(P θ).real {ω | X_seq n θ ω ≤ x} - (P θ).real {ω | X θ ω ≤ x}|)))
        atTop (𝓝 0) := by
  have hcdf_eq_seq : ∀ n θ x,
      (P θ).real {ω | X_seq n θ ω ≤ x} = cdf ((P θ).map (X_seq n θ)) x := fun n θ x ↦ by
    rw [Measure.cdf_map (P θ) (X_seq n θ) (hX_seq n θ) x]
    rfl
  have hcdf_eq_lim : ∀ θ x,
      (P θ).real {ω | X θ ω ≤ x} = cdf ((P θ).map (X θ)) x := fun θ x ↦ by
    rw [Measure.cdf_map (P θ) (X θ) (hX θ) x]
    rfl
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    simp_rw [hcdf_eq_seq, hcdf_eq_lim]
    exact ⟨prop13_forward P hX_seq hX huac, prop13_backward P hX_seq hX huac⟩
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty1 : ∀ n, (Set.range fun θ : Θ ↦ dBL (P θ) (X_seq n θ) (X θ)) = ∅ :=
      fun _ ↦ Set.range_eq_empty _
    have hempty2 : ∀ n x, (Set.range fun θ : Θ ↦
        |(P θ).real {ω | X_seq n θ ω ≤ x} - (P θ).real {ω | X θ ω ≤ x}|) = ∅ :=
      fun _ _ ↦ Set.range_eq_empty _
    have hrange0 : (Set.range fun _ : ℝ ↦ (0 : ℝ)) = {0} := by
      ext y; simp
    unfold UniformlyConvergesInDistrib
    simp_rw [hempty1, hempty2, Real.sSup_empty, hrange0, csSup_singleton]

/-! ## 2. Propositions 14 & 15: Sequential Tightness and Uniform Slutsky's Lemma -/

/-- **Proposition 14 (`prop:uniform-convergence-in-distribution-implies-sequential-tightness`,
`article.tex:2532–2563`)**: on a Polish Borel space $E$, if $(X_\theta)_{\theta \in \Theta}$ is
uniformly tight and $X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$, then
$(X_{n, \theta})_{n \in \mathbb{N}, \theta \in \Theta}$ is sequentially tight. -/
theorem prop14_uniform_conv_distrib_implies_seq_tight {Θ Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (htight : IsUniformlyTight P X)
    (hconv : UniformlyConvergesInDistrib P X_seq X) :
    IsSequentiallyTight P X_seq := by
  intro θ_seq
  have hprob_n : ∀ n : ℕ, IsProbabilityMeasure ((P (θ_seq n)).map (X_seq n (θ_seq n))) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hX_seq n (θ_seq n))).2 inferInstance
  have hprob_lim : ∀ θ : Θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  rw [isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily]
  unfold IsRelativelyCompactMeasureFamily
  intro m_seq
  have hZ_tight :
      IsTightMeasureFamily (fun k : ℕ ↦ (P (θ_seq (m_seq k))).map (X (θ_seq (m_seq k)))) := by
    rw [isTightMeasureFamily_iff_isTightMeasureSet]
    refine ((isTightMeasureFamily_iff_isTightMeasureSet _).1 htight).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨θ_seq (m_seq k), rfl⟩
  have hZ_rc := (isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily
    (fun k : ℕ ↦ (P (θ_seq (m_seq k))).map (X (θ_seq (m_seq k))))).1 hZ_tight
  unfold IsRelativelyCompactMeasureFamily at hZ_rc
  by_cases hsub : ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (m_seq ∘ r) atTop atTop
  · obtain ⟨r, hr_mono, hmr_top⟩ := hsub
    obtain ⟨s, ν, hs_mono, hs_tendsto⟩ := hZ_rc r
    have hZ_dBL : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (m_seq (r (s j))))).map (X (θ_seq (m_seq (r (s j))))))
          (ν : Measure E)) atTop (𝓝 0) :=
      MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hs_tendsto
    have hYZ_dBL : Tendsto (fun j : ℕ ↦
        dBL (P (θ_seq (m_seq (r (s j)))))
          (X_seq (m_seq (r (s j))) (θ_seq (m_seq (r (s j)))))
          (X (θ_seq (m_seq (r (s j)))))) atTop (𝓝 0) := by
      have h1 := ((prop8_uniform_conv_distrib_seq_iff P X_seq X).1 hconv) θ_seq
      exact h1.comp (hmr_top.comp hs_mono.tendsto_atTop)
    have hY_dBL : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (m_seq (r (s j))))).map
            (X_seq (m_seq (r (s j))) (θ_seq (m_seq (r (s j))))))
          (ν : Measure E)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ MeasureTheory.boundedLipDist_nonneg _ _)
        (fun j ↦ MeasureTheory.boundedLipDist_triangle _
          ((P (θ_seq (m_seq (r (s j))))).map (X (θ_seq (m_seq (r (s j)))))) _) ?_
      dsimp only [dBL] at hYZ_dBL
      simpa only [add_zero] using hYZ_dBL.add hZ_dBL
    exact ⟨r ∘ s, ν, hr_mono.comp hs_mono,
      MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mpr hY_dBL⟩
  · have hbdd : ∃ B : ℕ, ∃ᶠ k in atTop, m_seq k ≤ B := by
      by_contra hnot
      push Not at hnot
      have hev : ∀ B : ℕ, ∀ᶠ k in atTop, B < m_seq k := fun B ↦ by
        simpa only [not_le] using hnot B
      have hstep : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ n < m_seq k := fun n ↦ by
        obtain ⟨k, hk1, hk2⟩ := ((eventually_gt_atTop n).and (hev n)).exists
        exact ⟨k, hk1, hk2⟩
      choose next hnext_gt hnext_m using hstep
      let r : ℕ → ℕ := fun j ↦ Nat.rec (next 0) (fun i prev ↦ next (max (i + 1) prev)) j
      have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun j ↦
        (le_max_right (j + 1) (r j)).trans_lt (hnext_gt _)
      have hmr_ge : ∀ j : ℕ, j < m_seq (r (j + 1)) := fun j ↦
        (Nat.lt_succ_self j).trans ((le_max_left (j + 1) (r j)).trans_lt (hnext_m _))
      apply hsub
      refine ⟨fun j ↦ r (j + 1), fun a b hab ↦ hr_mono (Nat.succ_lt_succ hab),
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ (hj.trans (hmr_ge j).le)⟩⟩
    obtain ⟨B, hfreqB⟩ := hbdd
    have hpigeon : ∃ b ≤ B, ∃ᶠ k in atTop, m_seq k = b := by
      by_contra hnone
      push Not at hnone
      have hev_ne : ∀ᶠ k in atTop, ∀ b ∈ Finset.Iic B, m_seq k ≠ b :=
        eventually_all_finset (Finset.Iic B) |>.2 fun b hb ↦ hnone b (Finset.mem_Iic.1 hb)
      rw [Filter.Frequently] at hfreqB
      exact hfreqB (hev_ne.mono fun k hk hle ↦ hk (m_seq k) (Finset.mem_Iic.2 hle) rfl)
    obtain ⟨b, _, hfreq_b⟩ := hpigeon
    obtain ⟨r, hr_mono, hr_eq⟩ := Filter.extraction_of_frequently_atTop hfreq_b
    let ν : ProbabilityMeasure E := ⟨(P (θ_seq b)).map (X_seq b (θ_seq b)), hprob_n b⟩
    refine ⟨r, ν, hr_mono, ?_⟩
    refine tendsto_const_nhds.congr fun j ↦ ?_
    ext1
    simp [ν, hr_eq j]

/-- **Proposition 15(i) (`prop:uniform-slutsky`, `article.tex:2572, 2578–2595`)**: if
$X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$ and
$Y_{n, \theta} \overset{P}{\rightrightarrows} 0$, then
$X_{n, \theta} + Y_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$. -/
theorem prop15_uniform_slutsky_add {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq Y_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX_seq : ∀ n θ, Measurable (X_seq n θ))
    (hY_seq : ∀ n θ, Measurable (Y_seq n θ))
    (hXconv : UniformlyConvergesInDistrib P X_seq X)
    (hYconv : UniformlyConvergesInProb P Y_seq (fun _ _ ↦ 0)) :
    UniformlyConvergesInDistrib P (fun n θ ω ↦ X_seq n θ ω + Y_seq n θ ω) X := by
  rw [prop8_uniform_conv_distrib_seq_iff] at hXconv ⊢
  intro θ_seq
  have hY_seq_prob := (prop8_uniform_conv_prob_seq_iff P Y_seq (fun _ _ ↦ 0)).1 hYconv θ_seq
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp (hXconv θ_seq)) (ε / 3) (by positivity),
    (Metric.tendsto_nhds.mp (hY_seq_prob δ hδ_pos)) (ε / 6) (by positivity)] with n hnX hnY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _ _)] at hnX ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnY
  have hprob_add : IsProbabilityMeasure
      ((P (θ_seq n)).map (fun ω ↦ X_seq n (θ_seq n) ω + Y_seq n (θ_seq n) ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hX_seq n (θ_seq n)).add (hY_seq n (θ_seq n))).aemeasurable).2 inferInstance
  have hprob_X : IsProbabilityMeasure ((P (θ_seq n)).map (X_seq n (θ_seq n))) :=
    (Measure.isProbabilityMeasure_map_iff (hX_seq n (θ_seq n)).aemeasurable).2 inferInstance
  let μ_add : ProbabilityMeasure E :=
    ⟨(P (θ_seq n)).map (fun ω ↦ X_seq n (θ_seq n) ω + Y_seq n (θ_seq n) ω), hprob_add⟩
  let μ_X : ProbabilityMeasure E := ⟨(P (θ_seq n)).map (X_seq n (θ_seq n)), hprob_X⟩
  have hky := MeasureTheory.boundedLipDist_le_add_two_mul_of_hasLaw
    (μ := μ_add) (ν := μ_X)
    ((hX_seq n (θ_seq n)).add (hY_seq n (θ_seq n))) (hX_seq n (θ_seq n))
    ⟨((hX_seq n (θ_seq n)).add (hY_seq n (θ_seq n))).aemeasurable, rfl⟩
    ⟨(hX_seq n (θ_seq n)).aemeasurable, rfl⟩ hδ_pos.le
  have hsub : {ω | δ < dist (X_seq n (θ_seq n) ω + Y_seq n (θ_seq n) ω) (X_seq n (θ_seq n) ω)} ⊆
      {ω | δ ≤ ‖Y_seq n (θ_seq n) ω - 0‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, sub_zero] at hω ⊢
    exact hω.le
  have hd_add : dBL (P (θ_seq n)) (fun ω ↦ X_seq n (θ_seq n) ω + Y_seq n (θ_seq n) ω)
      (X_seq n (θ_seq n)) ≤ δ + 2 * (P (θ_seq n)).real {ω | δ ≤ ‖Y_seq n (θ_seq n) ω - 0‖} :=
    hky.trans (add_le_add_right (mul_le_mul_of_nonneg_left (measureReal_mono hsub) zero_le_two) _)
  have htri := dBL_triangle (P (θ_seq n))
    (fun ω ↦ X_seq n (θ_seq n) ω + Y_seq n (θ_seq n) ω) (X_seq n (θ_seq n)) (X (θ_seq n))
  dsimp only [δ] at hd_add
  linarith

/-- **Proposition 15(ii) (`prop:uniform-slutsky`, `article.tex:2573, 2596–2620`)**: if
$X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$ on a separable Banach space $E$,
$(X_\theta)_{\theta \in \Theta}$ is uniformly tight, and real-valued
$Y_{n, \theta} \overset{P}{\rightrightarrows} 0$, then
$Y_{n, \theta} \cdot X_{n, \theta} \overset{P}{\rightrightarrows} 0$. -/
theorem prop15_uniform_slutsky_smul {Θ Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E} {Y_seq : ℕ → Θ → Ω → ℝ}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (hXconv : UniformlyConvergesInDistrib P X_seq X)
    (htight : IsUniformlyTight P X)
    (hYconv : UniformlyConvergesInProb P Y_seq (fun _ _ ↦ 0)) :
    UniformlyConvergesInProb P (fun n θ ω ↦ Y_seq n θ ω • X_seq n θ ω) (fun _ _ ↦ 0) := by
  have hseq_tight := prop14_uniform_conv_distrib_implies_seq_tight P hX_seq hX htight hXconv
  rw [prop8_uniform_conv_prob_seq_iff]
  intro θ_seq ε hε
  have hY_seq_prob := (prop8_uniform_conv_prob_seq_iff P Y_seq (fun _ _ ↦ 0)).1 hYconv θ_seq
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hK_lt⟩ := (hseq_tight θ_seq) (η / 2) (half_pos hη)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  let M : ℝ := max 1 R
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_norm : ∀ x ∈ K, ‖x‖ < M := fun x hx ↦ by
    have h1 := hR hx
    rw [Metric.mem_ball, dist_zero_right] at h1
    exact h1.trans_le (le_max_right 1 R)
  have hKc_meas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hbdd_K : BddAbove
      (Set.range fun n : ℕ ↦ ((P (θ_seq n)).map (X_seq n (θ_seq n))).real Kᶜ) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      have := isProbabilityMeasure_map_any (P (θ_seq n)) (X_seq n (θ_seq n))
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hY_seq_prob (ε / M) (div_pos hε hM_pos)))
    (η / 2) (half_pos hη)] with n hnY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnY ⊢
  have hsub : {ω | ε ≤ ‖Y_seq n (θ_seq n) ω • X_seq n (θ_seq n) ω - 0‖} ⊆
      X_seq n (θ_seq n) ⁻¹' Kᶜ ∪ {ω | ε / M ≤ ‖Y_seq n (θ_seq n) ω - 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs, Set.mem_union,
      Set.mem_preimage, Set.mem_compl_iff] at hω ⊢
    by_cases hxK : X_seq n (θ_seq n) ω ∈ K
    · right
      have hxM : ‖X_seq n (θ_seq n) ω‖ ≤ M := (hK_norm _ hxK).le
      rw [div_le_iff₀ hM_pos]
      exact hω.trans (mul_le_mul_of_nonneg_left hxM (abs_nonneg _))
    · exact Or.inl hxK
  have hKn : (P (θ_seq n)).real (X_seq n (θ_seq n) ⁻¹' Kᶜ) < η / 2 := by
    have hmap : ((P (θ_seq n)).map (X_seq n (θ_seq n))).real Kᶜ =
        (P (θ_seq n)).real (X_seq n (θ_seq n) ⁻¹' Kᶜ) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable (hX_seq n (θ_seq n)) hKc_meas]
    rw [← hmap]
    exact (le_csSup hbdd_K ⟨n, rfl⟩).trans_lt hK_lt
  calc (P (θ_seq n)).real {ω | ε ≤ ‖Y_seq n (θ_seq n) ω • X_seq n (θ_seq n) ω - 0‖}
      ≤ (P (θ_seq n)).real (X_seq n (θ_seq n) ⁻¹' Kᶜ ∪
          {ω | ε / M ≤ ‖Y_seq n (θ_seq n) ω - 0‖}) := measureReal_mono hsub
    _ ≤ (P (θ_seq n)).real (X_seq n (θ_seq n) ⁻¹' Kᶜ) +
          (P (θ_seq n)).real {ω | ε / M ≤ ‖Y_seq n (θ_seq n) ω - 0‖} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hKn hnY
    _ = η := add_halves η

/-- **Proposition 15 (`prop:uniform-slutsky`, `article.tex:2568–2575`)**: combined Uniform
Slutsky's lemma (additive perturbation in distribution and scalar-multiplication perturbation in
probability under uniform tightness). -/
theorem prop15_uniform_slutsky {Θ Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX_seq : ∀ n θ, Measurable (X_seq n θ))
    (hX : ∀ θ, Measurable (X θ))
    (hXconv : UniformlyConvergesInDistrib P X_seq X) :
    (∀ {Y_seq : ℕ → Θ → Ω → E}, (∀ n θ, Measurable (Y_seq n θ)) →
      UniformlyConvergesInProb P Y_seq (fun _ _ ↦ 0) →
      UniformlyConvergesInDistrib P (fun n θ ω ↦ X_seq n θ ω + Y_seq n θ ω) X) ∧
    (∀ {Y_real : ℕ → Θ → Ω → ℝ}, IsUniformlyTight P X →
      UniformlyConvergesInProb P Y_real (fun _ _ ↦ 0) →
      UniformlyConvergesInProb P (fun n θ ω ↦ Y_real n θ ω • X_seq n θ ω) (fun _ _ ↦ 0)) :=
  ⟨fun hYm hYc ↦ prop15_uniform_slutsky_add P hX_seq hYm hXconv hYc,
   fun ht hYc ↦ prop15_uniform_slutsky_smul P
     (fun n θ ↦ (hX_seq n θ).aemeasurable) (fun θ ↦ (hX θ).aemeasurable) hXconv ht hYc⟩

end Papers.arxiv_2101_07108
