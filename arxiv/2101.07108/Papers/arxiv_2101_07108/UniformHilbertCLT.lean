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

public import Papers.arxiv_2101_07108.CondIndepAndBasisSplit
public import Papers.arxiv_2101_07108.ConditionalAndHilbertGaussian
public import Papers.arxiv_2101_07108.UniformHilbertLLN

import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

/-!
# Uniform Hilbertian Central Limit Theorem (Appendix B, Part 3b)

Formalization of **Appendix B (`app:uniform-convergence`, `article.tex:2725–2806`)** of Lundborg,
Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications
to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Proposition 18 (`prop:conditions-for-uniform-convergence-in-distribution`,
  `article.tex:2727–2758`)**: `prop18_hilbert_uniform_conv_distrib_of_inner_and_tight`.
- **Proposition 19 (`prop:uniform-clt`, `article.tex:2762–2805`)**:
  `prop19_uniform_hilbert_clt_law` and `prop19_uniform_hilbert_clt` (uniform Hilbertian CLT under
  uniform $(2 + \eta)$th moment and Eq. (15) uniform covariance basis-tail decay).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Proposition 18: Sufficient Conditions for Uniform Convergence in Distribution -/

/-- **Proposition 18 (`prop:conditions-for-uniform-convergence-in-distribution`,
`article.tex:2727–2758`)**: let $(X_{n, \theta})_{n \in \mathbb{N}, \theta \in \Theta}$ and
$(X_\theta)_{\theta \in \Theta}$ be random variables in a separable complete real Hilbert space $H$.
If
1. for every $h \in H$, $\langle X_{n, \theta}, h \rangle \overset{\mathcal{D}}{\rightrightarrows}
   \langle X_\theta, h \rangle$,
2. $(X_{n, \theta})_{n \in \mathbb{N}, \theta \in \Theta}$ is sequentially tight, and
3. $(X_\theta)_{\theta \in \Theta}$ is uniformly tight,
then $X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$. -/
theorem prop18_hilbert_uniform_conv_distrib_of_inner_and_tight {Θ Ω H : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → H} {X : Θ → Ω → H}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (hinner : ∀ h : H,
      UniformlyConvergesInDistrib P (fun n θ ω ↦ ⟪X_seq n θ ω, h⟫_ℝ) (fun θ ω ↦ ⟪X θ ω, h⟫_ℝ))
    (hseq_tight : IsSequentiallyTight P X_seq)
    (htight : IsUniformlyTight P X) :
    UniformlyConvergesInDistrib P X_seq X := by
  rw [prop8_uniform_conv_distrib_seq_iff]
  intro θ_seq
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n : ℕ in atTop,
      ε ≤ dBL (P (θ_seq n)) (X_seq n (θ_seq n)) (X (θ_seq n)) := by
    refine hfreq.mono fun n hn ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _ _)] at hn
  obtain ⟨k, hk_mono, hk_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hprob_Y : ∀ m : ℕ, IsProbabilityMeasure ((P (θ_seq m)).map (X_seq m (θ_seq m))) :=
    fun m ↦ (Measure.isProbabilityMeasure_map_iff (hX_seq m (θ_seq m))).2 inferInstance
  have hprob_Z : ∀ θ : Θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  have hY_rc := (isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily
    (fun m : ℕ ↦ (P (θ_seq m)).map (X_seq m (θ_seq m)))).1 (hseq_tight θ_seq)
  obtain ⟨k', ν_Y, hk'_mono, hY_conv⟩ := hY_rc k
  have hZ_rc := (isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily
    (fun θ : Θ ↦ (P θ).map (X θ))).1 htight
  obtain ⟨k'', ν_Z, hk''_mono, hZ_conv⟩ := hZ_rc (fun j ↦ θ_seq (k (k' j)))
  let l : ℕ → ℕ := fun j ↦ k (k' (k'' j))
  have hl_mono : StrictMono l := (hk_mono.comp hk'_mono).comp hk''_mono
  have hY_l : Tendsto (fun j : ℕ ↦
      ((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j)))).toProbabilityMeasure)
      atTop (𝓝 ν_Y) :=
    hY_conv.comp hk''_mono.tendsto_atTop
  have hZ_l : Tendsto (fun j : ℕ ↦
      ((P (θ_seq (l j))).map (X (θ_seq (l j)))).toProbabilityMeasure)
      atTop (𝓝 ν_Z) := hZ_conv
  have hν_eq : (ν_Y : Measure H) = (ν_Z : Measure H) := by
    apply Measure.ext_of_charFun
    ext h
    let L_h : H →L[ℝ] ℝ := innerSL ℝ h
    have hLh_eq : ∀ x : H, L_h x = ⟪x, h⟫_ℝ := fun x ↦ real_inner_comm x h
    have hY_map : Tendsto (fun j : ℕ ↦
        (((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j)))).toProbabilityMeasure).map L_h)
        atTop (𝓝 (ν_Y.map L_h)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hY_l L_h.continuous
    have hZ_map : Tendsto (fun j : ℕ ↦
        (((P (θ_seq (l j))).map (X (θ_seq (l j)))).toProbabilityMeasure).map L_h)
        atTop (𝓝 (ν_Z.map L_h)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hZ_l L_h.continuous
    have hY_dBL : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
          ((ν_Y : Measure H).map L_h)) atTop (𝓝 0) := by
      have h1 := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hY_map
      refine h1.congr fun j ↦ ?_
      simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      congr 1
      rw [AEMeasurable.map_map_of_aemeasurable L_h.continuous.aemeasurable
        (hX_seq (l j) (θ_seq (l j)))]
      congr 1; ext ω; exact hLh_eq _
    have hZ_dBL : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ))
          ((ν_Z : Measure H).map L_h)) atTop (𝓝 0) := by
      have h1 := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hZ_map
      refine h1.congr fun j ↦ ?_
      simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      congr 1
      rw [AEMeasurable.map_map_of_aemeasurable L_h.continuous.aemeasurable
        (hX (θ_seq (l j)))]
      congr 1; ext ω; exact hLh_eq _
    have hmid_dBL : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ))) atTop (𝓝 0) := by
      have h1 := ((prop8_uniform_conv_distrib_seq_iff P
        (fun n θ ω ↦ ⟪X_seq n θ ω, h⟫_ℝ) (fun θ ω ↦ ⟪X θ ω, h⟫_ℝ)).1 (hinner h)) θ_seq
      exact h1.comp hl_mono.tendsto_atTop
    have hprob_Y_Lh : IsProbabilityMeasure ((ν_Y : Measure H).map L_h) :=
      (Measure.isProbabilityMeasure_map_iff L_h.continuous.aemeasurable).2 inferInstance
    have hprob_Z_Lh : IsProbabilityMeasure ((ν_Z : Measure H).map L_h) :=
      (Measure.isProbabilityMeasure_map_iff L_h.continuous.aemeasurable).2 inferInstance
    have hzero_dBL :
        MeasureTheory.boundedLipDist ((ν_Y : Measure H).map L_h) ((ν_Z : Measure H).map L_h) =
          0 := by
      have hprob_Yj : ∀ j, IsProbabilityMeasure
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ)) :=
        fun j ↦ isProbabilityMeasure_map_any _ _
      have hprob_Zj : ∀ j, IsProbabilityMeasure
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ)) :=
        fun j ↦ isProbabilityMeasure_map_any _ _
      have hconst_lim : Tendsto (fun _ : ℕ ↦
          MeasureTheory.boundedLipDist ((ν_Y : Measure H).map L_h) ((ν_Z : Measure H).map L_h))
          atTop (𝓝 0) := by
        have hmaj_lim : Tendsto (fun j : ℕ ↦
            MeasureTheory.boundedLipDist
              ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
              ((ν_Y : Measure H).map L_h) +
            (MeasureTheory.boundedLipDist
              ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
              ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ)) +
            MeasureTheory.boundedLipDist
              ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ))
              ((ν_Z : Measure H).map L_h))) atTop (𝓝 0) := by
          simpa only [add_zero] using hY_dBL.add (hmid_dBL.add hZ_dBL)
        refine squeeze_zero (fun _ ↦ MeasureTheory.boundedLipDist_nonneg _ _) (fun j ↦ ?_) hmaj_lim
        calc MeasureTheory.boundedLipDist ((ν_Y : Measure H).map L_h) ((ν_Z : Measure H).map L_h)
            ≤ MeasureTheory.boundedLipDist ((ν_Y : Measure H).map L_h)
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ)) +
              MeasureTheory.boundedLipDist
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
                ((ν_Z : Measure H).map L_h) :=
              MeasureTheory.boundedLipDist_triangle _ _ _
          _ ≤ MeasureTheory.boundedLipDist
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
                ((ν_Y : Measure H).map L_h) +
              (MeasureTheory.boundedLipDist
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ)) +
              MeasureTheory.boundedLipDist
                ((P (θ_seq (l j))).map (fun ω ↦ ⟪X (θ_seq (l j)) ω, h⟫_ℝ))
                ((ν_Z : Measure H).map L_h)) := by
              rw [MeasureTheory.boundedLipDist_comm ((ν_Y : Measure H).map L_h)]
              exact add_le_add_right (MeasureTheory.boundedLipDist_triangle _ _ _) _
      exact tendsto_nhds_unique tendsto_const_nhds hconst_lim
    have hmap_eq : (ν_Y : Measure H).map L_h = (ν_Z : Measure H).map L_h :=
      MeasureTheory.eq_of_boundedLipDist_eq_zero hzero_dBL
    have hcf : ∀ ρ : Measure H, charFun ρ h = charFun (ρ.map L_h) (1 : ℝ) := fun ρ ↦ by
      rw [charFun_apply, charFun_apply_real,
        integral_map L_h.continuous.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [hLh_eq x]
    rw [hcf (ν_Y : Measure H), hcf (ν_Z : Measure H), hmap_eq]
  have hν_pm : ν_Y = ν_Z := ProbabilityMeasure.toMeasure_injective hν_eq
  subst hν_pm
  have hY_dBL_H := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hY_l
  have hZ_dBL_H := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hZ_l
  have hdBL_zero : Tendsto (fun j : ℕ ↦
      dBL (P (θ_seq (l j))) (X_seq (l j) (θ_seq (l j))) (X (θ_seq (l j)))) atTop (𝓝 0) := by
    have hmaj_H : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j)))) (ν_Y : Measure H) +
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (X (θ_seq (l j)))) (ν_Y : Measure H)) atTop (𝓝 0) := by
      simpa only [Measure.coe_toProbabilityMeasure, add_zero] using hY_dBL_H.add hZ_dBL_H
    refine squeeze_zero (fun _ ↦ dBL_nonneg _ _ _) (fun j ↦ ?_) hmaj_H
    calc MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j))))
            ((P (θ_seq (l j))).map (X (θ_seq (l j))))
        ≤ MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j)))) (ν_Y : Measure H) +
          MeasureTheory.boundedLipDist
            (ν_Y : Measure H) ((P (θ_seq (l j))).map (X (θ_seq (l j)))) :=
          MeasureTheory.boundedLipDist_triangle _ _ _
      _ = MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (X_seq (l j) (θ_seq (l j)))) (ν_Y : Measure H) +
          MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (X (θ_seq (l j)))) (ν_Y : Measure H) := by
          rw [MeasureTheory.boundedLipDist_comm (ν_Y : Measure H)]
  obtain ⟨j₀, hj₀⟩ := ((Metric.tendsto_nhds.mp hdBL_zero) (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _ _)] at hj₀
  have hge := hk_ge (k' (k'' j₀))
  change ε ≤ dBL (P (θ_seq (l j₀))) (X_seq (l j₀) (θ_seq (l j₀))) (X (θ_seq (l j₀))) at hge
  linarith

/-! ## 2. Constructive Hilbert Tightness & Proposition 19: Uniform Hilbertian CLT -/

private lemma hasSum_inner_basis_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (x : H) :
    HasSum (fun k : ℕ ↦ ⟪x, e k⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_comm x (e _), ← sq, real_inner_self_eq_norm_sq] using
    e.hasSum_inner_mul_inner x x

private lemma norm_basisHeadProj_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (K : ℕ) (x : H) :
    ‖basisHeadProj e K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ‖basisHeadProj e K x‖ ^ 2 = ∑ i : Fin K, ⟪x, e i⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((basisHeadProj e K x).ofLp i) ^ 2 = _
    rw [basisHeadProj_apply_ofLp]
  have h2 : ∑ i : Fin K, ⟪x, e i⟫_ℝ ^ 2 = ∑ k ∈ Finset.range K, ⟪x, e k⟫_ℝ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ⟪x, e k⟫_ℝ ^ 2) K]
  have hsum : HasSum (fun k : ℕ ↦ ⟪x, e k⟫_ℝ ^ 2) (‖x‖ ^ 2) := hasSum_inner_basis_sq e x
  rw [h1, h2]
  exact (Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _) hsum.summable).trans_eq
    hsum.tsum_eq

theorem norm_sub_headProj_sq_eq_tsum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (K : ℕ) (x : H) :
    ‖x - basisHeadIncl e K (basisHeadProj e K x)‖ ^ 2 =
      ∑' k : ℕ, ⟪x, e (K + k)⟫_ℝ ^ 2 := by
  let y : H := x - basisHeadIncl e K (basisHeadProj e K x)
  have hy_inner : ∀ j : ℕ, ⟪y, e j⟫_ℝ = if K ≤ j then ⟪x, e j⟫_ℝ else 0 := fun j ↦ by
    dsimp only [y]
    rw [inner_sub_left, basisHeadIncl_apply, sum_inner]
    by_cases hj : j < K
    · have hnot : ¬ K ≤ j := not_le.mpr hj
      simp only [hnot, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin K)
        (fun i _ hij ↦ by
          rw [basisHeadProj_apply_ofLp, inner_smul_left, RCLike.conj_to_real,
            orthonormal_iff_ite.1 e.orthonormal]
          have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
          simp [hne])
        (fun hnot' ↦ (hnot' (Finset.mem_univ _)).elim)]
      have he1 : ⟪e ↑(⟨j, hj⟩ : Fin K), e j⟫_ℝ = 1 := by
        change ⟪e j, e j⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow]
      rw [basisHeadProj_apply_ofLp, inner_smul_left, RCLike.conj_to_real, he1,
        mul_one, sub_self]
    · have hge : K ≤ j := not_lt.mp hj
      simp only [hge, ↓reduceIte]
      have hzero : ∑ i : Fin K, ⟪(basisHeadProj e K x).ofLp i • e i, e j⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.1 e.orthonormal]
          have hne : (i : ℕ) ≠ j := by omega
          simp [hne]
      rw [hzero, sub_zero]
  have hhead0 : ∑ i ∈ Finset.range K, ⟪y, e i⟫_ℝ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot : ¬ K ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      rw [hy_inner i]; simp [hnot]
  have hsum_y : HasSum (fun j : ℕ ↦ ⟪y, e j⟫_ℝ ^ 2)
      (‖y‖ ^ 2 + ∑ i ∈ Finset.range K, ⟪y, e i⟫_ℝ ^ 2) := by
    rw [hhead0, add_zero]
    exact hasSum_inner_basis_sq e y
  have hshift := (hasSum_nat_add_iff K (f := fun j : ℕ ↦ ⟪y, e j⟫_ℝ ^ 2)).mpr hsum_y
  have htail_congr : (fun k : ℕ ↦ ⟪y, e (k + K)⟫_ℝ ^ 2) = fun k : ℕ ↦ ⟪x, e (K + k)⟫_ℝ ^ 2 := by
    ext k
    rw [Nat.add_comm k K, hy_inner (K + k)]
    simp
  rw [htail_congr] at hshift
  exact hshift.tsum_eq.symm

theorem integral_norm_sub_headProj_sq_eq {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : Measure Ω₀} [IsProbabilityMeasure Q] {W : Ω₀ → H}
    (hW : MemLp W 2 Q) (hm : ∫ ω, W ω ∂Q = 0)
    (e : HilbertBasis ℕ ℝ H) (K : ℕ) :
    ∫ ω, ‖W ω - basisHeadIncl e K (basisHeadProj e K (W ω))‖ ^ 2 ∂Q =
      ∑' k : ℕ, ⟪covOp Q W (e (K + k)), e (K + k)⟫_ℝ := by
  let P_K : H →L[ℝ] H := basisHeadIncl e K ∘L basisHeadProj e K
  have hrem_lp : MemLp (fun ω ↦ W ω - P_K (W ω)) 2 Q := hW.sub (P_K.comp_memLp' hW)
  have hrem_int : Integrable (fun ω ↦ ‖W ω - P_K (W ω)‖ ^ 2) Q :=
    hrem_lp.integrable_norm_pow (by norm_num)
  have hlin_eq : ∫⁻ ω, ENNReal.ofReal (‖W ω - P_K (W ω)‖ ^ 2) ∂Q =
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (⟪W ω, e (K + k)⟫_ℝ ^ 2) ∂Q := by
    have hpt : ∀ ω, ENNReal.ofReal (‖W ω - P_K (W ω)‖ ^ 2) =
        ∑' k : ℕ, ENNReal.ofReal (⟪W ω, e (K + k)⟫_ℝ ^ 2) := fun ω ↦ by
      have hsum_ω : Summable (fun k : ℕ ↦ ⟪W ω, e (K + k)⟫_ℝ ^ 2) := by
        have h1 := (summable_nat_add_iff K).mpr (hasSum_inner_basis_sq e (W ω)).summable
        exact h1.congr fun k ↦ by rw [Nat.add_comm k K]
      change ENNReal.ofReal (‖W ω - basisHeadIncl e K (basisHeadProj e K (W ω))‖ ^ 2) = _
      rw [norm_sub_headProj_sq_eq_tsum e K (W ω),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_ω]
    simp_rw [hpt]
    refine lintegral_tsum fun k ↦ ?_
    have hcont_k : Continuous (fun x : H ↦ ⟪x, e (K + k)⟫_ℝ ^ 2) :=
      (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := e (K + k)))).pow 2
    exact (hcont_k.comp_aestronglyMeasurable hW.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hlhs_fin : ∫⁻ ω, ENNReal.ofReal (‖W ω - P_K (W ω)‖ ^ 2) ∂Q ≠ ⊤ := by
    have h := hrem_int.hasFiniteIntegral
    unfold HasFiniteIntegral at h
    have heq : ∫⁻ ω, ENNReal.ofReal (‖W ω - P_K (W ω)‖ ^ 2) ∂Q =
        ∫⁻ ω, ‖‖W ω - P_K (W ω)‖ ^ 2‖ₑ ∂Q := by
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact h.ne
  have hcov_term : ∀ k : ℕ,
      (∫⁻ ω, ENNReal.ofReal (⟪W ω, e (K + k)⟫_ℝ ^ 2) ∂Q).toReal =
        ⟪covOp Q W (e (K + k)), e (K + k)⟫_ℝ := fun k ↦ by
    have hk_lp : MemLp (fun ω ↦ ⟪W ω, e (K + k)⟫_ℝ) 2 Q := by
      have hrew : (fun ω ↦ ⟪W ω, e (K + k)⟫_ℝ) = ⇑(innerSL ℝ (e (K + k))) ∘ W := by
        ext ω; exact real_inner_comm _ _
      rw [hrew]; exact (innerSL ℝ (e (K + k))).comp_memLp' hW
    have hk_int : Integrable (fun ω ↦ ⟪W ω, e (K + k)⟫_ℝ ^ 2) Q := hk_lp.integrable_sq
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hk_int.aestronglyMeasurable, covOp, inner_crossCovOp hW hW, hm]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [sq]
  have hlhs_real :
      ∫ ω, ‖W ω - P_K (W ω)‖ ^ 2 ∂Q =
        (∫⁻ ω, ENNReal.ofReal (‖W ω - P_K (W ω)‖ ^ 2) ∂Q).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hrem_int.aestronglyMeasurable
  change ∫ ω, ‖W ω - P_K (W ω)‖ ^ 2 ∂Q = _
  rw [hlhs_real, hlin_eq]
  have htsum_fin : (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (⟪W ω, e (K + k)⟫_ℝ ^ 2) ∂Q) ≠ ⊤ :=
    hlin_eq ▸ hlhs_fin
  rw [ENNReal.tsum_toReal_eq fun k ↦ ne_top_of_tsum_ne_top htsum_fin k]
  exact tsum_congr hcov_term

theorem isTightMeasureFamily_of_trace_and_tail {A H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H) (μ : A → Measure H) [∀ α, IsProbabilityMeasure (μ α)]
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂) {τ : ℕ → ℝ} (_hτ_nn : ∀ K, 0 ≤ τ K)
    (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hint_sq : ∀ α, Integrable (fun x : H ↦ ‖x‖ ^ 2) (μ α))
    (hbd_sq : ∀ α, ∫ x : H, ‖x‖ ^ 2 ∂(μ α) ≤ M₂)
    (hbd_tail : ∀ α K,
      ∫ x : H, ‖x - basisHeadIncl e K (basisHeadProj e K x)‖ ^ 2 ∂(μ α) ≤ τ K) :
    IsTightMeasureFamily μ := by
  intro ε hε
  by_cases hA : Nonempty A
  · have : Nonempty A := hA
    let R₀ : ℝ := Real.sqrt (3 * (M₂ + 1) / ε)
    have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
    have hR₀_sq : R₀ ^ 2 = 3 * (M₂ + 1) / ε := Real.sq_sqrt (by positivity)
    let η_m : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let δ_m : ℕ → ℝ := fun m ↦ (ε / 3) * ((1 / 2 : ℝ) ^ (m + 1))
    have hη_pos : ∀ m, 0 < η_m m := fun m ↦ Nat.one_div_pos_of_nat (n := m)
    have hδ_pos : ∀ m, 0 < δ_m m := fun m ↦ by dsimp only [δ_m]; positivity
    have hex_K : ∀ m : ℕ, ∃ K : ℕ, τ K < δ_m m * (η_m m) ^ 2 := fun m ↦
      (hτ_lim.eventually (gt_mem_nhds (mul_pos (hδ_pos m) (sq_pos_of_pos (hη_pos m))))).exists
    choose K_m hK_m using hex_K
    let P_head : ℕ → H →L[ℝ] H := fun K ↦ basisHeadIncl e K ∘L basisHeadProj e K
    let K_set : Set H :=
      Metric.closedBall (0 : H) R₀ ∩ ⋂ m : ℕ, {x : H | ‖x - P_head (K_m m) x‖ ≤ η_m m}
    have hK_closed : IsClosed K_set :=
      Metric.isClosed_closedBall.inter <| isClosed_iInter fun m ↦
        isClosed_le (continuous_id.sub (P_head (K_m m)).continuous).norm continuous_const
    have hK_tb : TotallyBounded K_set := by
      rw [Metric.totallyBounded_iff]
      intro r hr
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (3 / r)
      have hη_lt : η_m m < r / 3 := by
        dsimp only [η_m]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        have h1 : 3 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm_gt
        linarith
      let B_fin : Set (EuclideanSpace ℝ (Fin (K_m m))) := Metric.closedBall 0 R₀
      have hB_comp : IsCompact (basisHeadIncl e (K_m m) '' B_fin) :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (K_m m))) R₀).image
          (basisHeadIncl e (K_m m)).continuous
      obtain ⟨t, ht_fin, ht_cov⟩ :=
        Metric.totallyBounded_iff.mp hB_comp.totallyBounded (r / 3) (by positivity)
      refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
      have hx_ball : x ∈ Metric.closedBall (0 : H) R₀ := hx.1
      have hx_tail : ‖x - P_head (K_m m) x‖ ≤ η_m m := Set.mem_iInter.mp hx.2 m
      rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
      have hproj_mem : basisHeadProj e (K_m m) x ∈ B_fin := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq := (norm_basisHeadProj_sq_le e (K_m m) x).trans
          (pow_le_pow_left₀ (norm_nonneg x) hx_ball 2)
        nlinarith [norm_nonneg (basisHeadProj e (K_m m) x), hR₀_pos]
      have hPh_mem : P_head (K_m m) x ∈ basisHeadIncl e (K_m m) '' B_fin :=
        ⟨basisHeadProj e (K_m m) x, hproj_mem, rfl⟩
      have hcov_x := ht_cov hPh_mem
      simp only [Set.mem_iUnion, exists_prop] at hcov_x ⊢
      obtain ⟨c, hct, hdist_c⟩ := hcov_x
      refine ⟨c, hct, ?_⟩
      rw [Metric.mem_ball] at hdist_c ⊢
      calc dist x c
          ≤ dist x (P_head (K_m m) x) + dist (P_head (K_m m) x) c := dist_triangle _ _ _
        _ = ‖x - P_head (K_m m) x‖ + dist (P_head (K_m m) x) c := by rw [dist_eq_norm]
        _ < r / 3 + r / 3 := add_lt_add (hx_tail.trans_lt hη_lt) hdist_c
        _ < r := by linarith
    have hK_comp : IsCompact K_set :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
    refine ⟨K_set, hK_comp, ?_⟩
    have hpt_α : ∀ α : A, (μ α).real K_setᶜ ≤ 2 * ε / 3 := fun α ↦ by
      have hcompl : K_setᶜ =
          (Metric.closedBall (0 : H) R₀)ᶜ ∪
            ⋃ m : ℕ, {x : H | η_m m < ‖x - P_head (K_m m) x‖} := by
        ext x
        simp only [K_set, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, Set.mem_iInter,
          not_forall, Set.mem_ofPred_eq, not_le, Set.mem_union, Set.mem_iUnion]
      have hball_le : μ α (Metric.closedBall (0 : H) R₀)ᶜ ≤ ENNReal.ofReal (ε / 3) := by
        have hsub : (Metric.closedBall (0 : H) R₀)ᶜ ⊆ {x : H | R₀ ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦ by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
          change R₀ ^ 2 ≤ ‖x‖ ^ 2
          nlinarith
        have hreal : (μ α).real (Metric.closedBall (0 : H) R₀)ᶜ ≤ ε / 3 := by
          calc (μ α).real (Metric.closedBall (0 : H) R₀)ᶜ
              ≤ (μ α).real {x : H | R₀ ^ 2 ≤ ‖x‖ ^ 2} := measureReal_mono hsub
            _ ≤ (∫ x : H, ‖x‖ ^ 2 ∂(μ α)) / R₀ ^ 2 :=
                real_markov_ineq (fun _ ↦ sq_nonneg _) (hint_sq α) (sq_pos_of_pos hR₀_pos)
            _ ≤ M₂ / (3 * (M₂ + 1) / ε) := by
                rw [hR₀_sq]; exact div_le_div_of_nonneg_right (hbd_sq α) (by positivity)
            _ ≤ ε / 3 := by
                rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < 3 * (M₂ + 1))]
                nlinarith
        rw [← ofReal_measureReal_eq (μ α) _]
        exact ENNReal.ofReal_le_ofReal hreal
      have htail_m : ∀ m : ℕ,
          μ α {x : H | η_m m < ‖x - P_head (K_m m) x‖} ≤ ENNReal.ofReal (δ_m m) := fun m ↦ by
        have hrem_int : Integrable (fun x : H ↦ ‖x - P_head (K_m m) x‖ ^ 2) (μ α) := by
          have hid_lp : MemLp (id : H → H) 2 (μ α) :=
            (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (hint_sq α)
          exact (hid_lp.sub ((P_head (K_m m)).comp_memLp' hid_lp)).integrable_norm_pow
            (by norm_num)
        have hsub : {x : H | η_m m < ‖x - P_head (K_m m) x‖} ⊆
            {x : H | (η_m m) ^ 2 ≤ ‖x - P_head (K_m m) x‖ ^ 2} := fun x hx ↦ by
          change η_m m < _ at hx; change (η_m m) ^ 2 ≤ _
          nlinarith [hη_pos m]
        have hreal : (μ α).real {x : H | η_m m < ‖x - P_head (K_m m) x‖} ≤ δ_m m := by
          calc (μ α).real {x : H | η_m m < ‖x - P_head (K_m m) x‖}
              ≤ (μ α).real {x : H | (η_m m) ^ 2 ≤ ‖x - P_head (K_m m) x‖ ^ 2} :=
                measureReal_mono hsub
            _ ≤ (∫ x : H, ‖x - P_head (K_m m) x‖ ^ 2 ∂(μ α)) / (η_m m) ^ 2 :=
                real_markov_ineq (fun _ ↦ sq_nonneg _) hrem_int (sq_pos_of_pos (hη_pos m))
            _ ≤ τ (K_m m) / (η_m m) ^ 2 :=
                div_le_div_of_nonneg_right (hbd_tail α (K_m m)) (sq_nonneg _)
            _ ≤ δ_m m := (div_le_iff₀ (sq_pos_of_pos (hη_pos m))).mpr (hK_m m).le
        rw [← ofReal_measureReal_eq (μ α) _]
        exact ENNReal.ofReal_le_ofReal hreal
      have hsum_δ : HasSum δ_m (ε / 3) := by
        have h1 : δ_m = fun m : ℕ ↦ (ε / 3) * ((1 / 2 : ℝ) ^ (m + 1)) := rfl
        rw [h1]
        have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) 1 :=
          (hasSum_geometric_two' (1 : ℝ)).congr_fun fun m ↦ by
            rw [one_div, pow_succ, inv_pow, div_eq_inv_mul, mul_comm]
        simpa only [mul_one] using hgeom.mul_left (ε / 3)
      have htsum_enn : (∑' m : ℕ, ENNReal.ofReal (δ_m m)) = ENNReal.ofReal (ε / 3) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (hδ_pos m).le) hsum_δ.summable,
          hsum_δ.tsum_eq]
      have henn_le : μ α K_setᶜ ≤ ENNReal.ofReal (2 * ε / 3) := by
        calc μ α K_setᶜ
            ≤ μ α (Metric.closedBall (0 : H) R₀)ᶜ +
                μ α (⋃ m : ℕ, {x : H | η_m m < ‖x - P_head (K_m m) x‖}) := by
              rw [hcompl]; exact measure_union_le _ _
          _ ≤ ENNReal.ofReal (ε / 3) + ∑' m : ℕ, μ α {x : H | η_m m < ‖x - P_head (K_m m) x‖} :=
              add_le_add hball_le (measure_iUnion_le _)
          _ ≤ ENNReal.ofReal (ε / 3) + ∑' m : ℕ, ENNReal.ofReal (δ_m m) :=
              add_le_add_right (tsum_le_tsum htail_m) _
          _ = ENNReal.ofReal (2 * ε / 3) := by
              rw [htsum_enn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨α, rfl⟩; exact hpt_α α)).trans_lt
      (by linarith)
  · have : IsEmpty A := not_nonempty_iff.mp hA
    refine ⟨∅, isCompact_empty, ?_⟩
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact hε

private lemma gaussianReal_boundedLipDist_le_sqrt_sub (w₁ w₂ : ℝ≥0) :
    MeasureTheory.boundedLipDist (gaussianReal 0 w₁) (gaussianReal 0 w₂) ≤
      |Real.sqrt (w₁ : ℝ) - Real.sqrt (w₂ : ℝ)| *
        ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
  have hmap : ∀ w : ℝ≥0,
      (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (w : ℝ) * z) = gaussianReal 0 w := fun w ↦ by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt (w : ℝ))
    have hmul0 : Real.sqrt (w : ℝ) * 0 = 0 := mul_zero _
    have hvar : NNReal.mk (Real.sqrt (w : ℝ) ^ 2) (sq_nonneg _) * 1 = w := by
      ext; simp [Real.sq_sqrt w.coe_nonneg]
    simpa only [hmul0, hvar] using h
  have habs_int : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
    have h1 : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) := memLp_id_gaussianReal (1 : ℝ≥0)
    simpa only [Real.norm_eq_abs, id_eq] using (h1.integrable le_rfl).norm
  have hdist_eq : (fun z : ℝ ↦ dist (Real.sqrt (w₁ : ℝ) * z) (Real.sqrt (w₂ : ℝ) * z)) =
      fun z : ℝ ↦ |Real.sqrt (w₁ : ℝ) - Real.sqrt (w₂ : ℝ)| * |z| := by
    ext z; rw [Real.dist_eq, ← sub_mul, abs_mul]
  rw [← hmap w₁, ← hmap w₂]
  refine (MeasureTheory.boundedLipDist_map_le_integral_dist
    (measurable_const_mul (Real.sqrt (w₁ : ℝ))) (measurable_const_mul (Real.sqrt (w₂ : ℝ)))
    ?_).trans_eq ?_
  · rw [hdist_eq]; exact habs_int.const_mul _
  · rw [hdist_eq, integral_const_mul]

private lemma prop19_marginal_inner_clt {Θ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H} {X_seq : ℕ → Θ → Ω → H}
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    {η K_mom : ℝ} (hη : 0 < η) (_hK : 0 < K_mom)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (2 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hindep : ∀ θ, iIndepFun (fun i ↦ X_seq i θ) (P θ))
    (hident : ∀ i θ, IdentDistrib (X_seq i θ) (X θ) (P θ) (P θ))
    (h : H) (θ_seq : ℕ → Θ) :
    Tendsto (fun n : ℕ ↦ MeasureTheory.boundedLipDist
      ((P (θ_seq n)).map
        (fun ω ↦ ⟪((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i (θ_seq n) ω, h⟫_ℝ))
      (gaussianReal 0 (Real.toNNReal ⟪covOp (P (θ_seq n)) (X (θ_seq n)) h, h⟫_ℝ)))
      atTop (𝓝 0) := by
  let S_seq : ℕ → Θ → Ω → H :=
    fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω
  have hX_asm : ∀ θ, AEStronglyMeasurable (X θ) (P θ) :=
    fun θ ↦ (hident 0 θ).aemeasurable_snd.aestronglyMeasurable
  have hXseq_asm : ∀ i θ, AEStronglyMeasurable (X_seq i θ) (P θ) :=
    fun i θ ↦ (hident i θ).aemeasurable_fst.aestronglyMeasurable
  have hX_sq_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ 2) (P θ) := fun θ ↦
    ((integrable_const (1 : ℝ)).fun_add (h_int θ)).mono' (((hX_asm θ).norm).pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_sq_le_one_add_rpow (X θ ω) (by linarith))
  have hX_lp2 : ∀ θ, MemLp (X θ) 2 (P θ) := fun θ ↦
    (memLp_two_iff_integrable_sq_norm (hX_asm θ)).mpr (hX_sq_int θ)
  have hX_sq_bd : ∀ θ, ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
    calc ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ
        ≤ ∫ ω, (1 + ‖X θ ω‖ ^ (2 + η)) ∂P θ :=
          integral_mono (hX_sq_int θ) ((integrable_const (1 : ℝ)).fun_add (h_int θ))
            (fun ω ↦ norm_sq_le_one_add_rpow (X θ ω) (by linarith))
      _ = 1 + ∫ ω, ‖X θ ω‖ ^ (2 + η) ∂P θ := by
          rw [integral_add (integrable_const (1 : ℝ)) (h_int θ),
            integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ 1 + K_mom := by linarith [h_mom θ]
  have hXseq_lp2 : ∀ i θ, MemLp (X_seq i θ) 2 (P θ) :=
    fun i θ ↦ (hident i θ).symm.memLp_snd (hX_lp2 θ)
  have hC_pos : ∀ θ, (covOp (P θ) (X θ)).IsPositive := fun θ ↦ by
    rw [covOp_eq_centeredCovarianceOperator (hX_lp2 θ)]
    exact isPositive_centeredCovarianceOperator ((P θ).map (X θ))
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n : ℕ in atTop,
      ε ≤ MeasureTheory.boundedLipDist
        ((P (θ_seq n)).map (fun ω ↦ ⟪S_seq n (θ_seq n) ω, h⟫_ℝ))
        (gaussianReal 0 (Real.toNNReal ⟪covOp (P (θ_seq n)) (X (θ_seq n)) h, h⟫_ℝ)) := by
    refine hfreq.mono fun n hn ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)] at hn
  obtain ⟨m, hm_mono, hm_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  let v_seq : ℕ → ℝ := fun j ↦ ⟪covOp (P (θ_seq (m j))) (X (θ_seq (m j))) h, h⟫_ℝ
  have hv_nn : ∀ j, 0 ≤ v_seq j := fun j ↦ by
    simpa using (hC_pos (θ_seq (m j))).re_inner_nonneg_left h
  have hv_ub : ∀ j, v_seq j ≤ (1 + K_mom) * ‖h‖ ^ 2 := fun j ↦ by
    dsimp only [v_seq]
    rw [covOp, inner_crossCovOp (hX_lp2 _) (hX_lp2 _) h h, hmean (θ_seq (m j))]
    simp only [sub_zero]
    calc ∫ ω, ⟪X (θ_seq (m j)) ω, h⟫_ℝ * ⟪X (θ_seq (m j)) ω, h⟫_ℝ ∂P (θ_seq (m j))
        ≤ ∫ ω, ‖X (θ_seq (m j)) ω‖ ^ 2 * ‖h‖ ^ 2 ∂P (θ_seq (m j)) := by
          have hlp_h : MemLp (fun ω ↦ ⟪X (θ_seq (m j)) ω, h⟫_ℝ) 2 (P (θ_seq (m j))) := by
            have hrew : (fun ω ↦ ⟪X (θ_seq (m j)) ω, h⟫_ℝ) =
                ⇑(innerSL ℝ h) ∘ X (θ_seq (m j)) := by ext ω; exact real_inner_comm h _
            rw [hrew]; exact (innerSL ℝ h).comp_memLp' (hX_lp2 _)
          have hmul_int : Integrable
              (fun ω ↦ ⟪X (θ_seq (m j)) ω, h⟫_ℝ * ⟪X (θ_seq (m j)) ω, h⟫_ℝ)
              (P (θ_seq (m j))) := by
            simpa only [sq] using hlp_h.integrable_sq
          refine integral_mono hmul_int
            ((hX_sq_int _).mul_const (‖h‖ ^ 2)) fun ω ↦ ?_
          have hcs := abs_real_inner_le_norm (X (θ_seq (m j)) ω) h
          have hsq : ⟪X (θ_seq (m j)) ω, h⟫_ℝ ^ 2 ≤ (‖X (θ_seq (m j)) ω‖ * ‖h‖) ^ 2 :=
            sq_le_sq.mpr (by
              rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
          nlinarith
      _ = (∫ ω, ‖X (θ_seq (m j)) ω‖ ^ 2 ∂P (θ_seq (m j))) * ‖h‖ ^ 2 :=
          integral_mul_const _ _
      _ ≤ (1 + K_mom) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hX_sq_bd _) (sq_nonneg _)
  obtain ⟨v_lim, hv_mem, m', hm'_mono, hv_conv⟩ :=
    isCompact_Icc.tendsto_subseq (x := v_seq) fun j ↦ ⟨hv_nn j, hv_ub j⟩
  let v : ℝ≥0 := Real.toNNReal v_lim
  have hv_coe : (v : ℝ) = v_lim := Real.coe_toNNReal v_lim hv_mem.1
  let l : ℕ → ℕ := fun j ↦ m (m' (j + 1))
  have hl_ge1 : ∀ j, 1 ≤ l j := fun j ↦ by
    have h1 : j + 1 ≤ m' (j + 1) := hm'_mono.id_le _
    have h2 : m' (j + 1) ≤ m (m' (j + 1)) := hm_mono.id_le _
    exact (Nat.le_add_left 1 j).trans (h1.trans h2)
  have hl_top : Tendsto l atTop atTop :=
    hm_mono.tendsto_atTop.comp (hm'_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hv_l_conv : Tendsto (fun j : ℕ ↦ v_seq (m' (j + 1))) atTop (𝓝 (v : ℝ)) := by
    rw [hv_coe]; exact hv_conv.comp (tendsto_add_atTop_nat 1)
  have hgauss_dBL : Tendsto (fun j : ℕ ↦
      MeasureTheory.boundedLipDist
        (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1)))))
        (gaussianReal 0 v)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ MeasureTheory.boundedLipDist_nonneg _ _)
      (fun j ↦ gaussianReal_boundedLipDist_le_sqrt_sub _ _) ?_
    have hsqrt : Tendsto (fun j : ℕ ↦
        |Real.sqrt ((Real.toNNReal (v_seq (m' (j + 1))) : ℝ)) - Real.sqrt (v : ℝ)|)
        atTop (𝓝 0) := by
      have h1 : ∀ j, (Real.toNNReal (v_seq (m' (j + 1))) : ℝ) = v_seq (m' (j + 1)) :=
        fun j ↦ Real.coe_toNNReal _ (hv_nn _)
      simp_rw [h1]
      simpa only [sub_self, abs_zero, Function.comp_apply] using
        (((Real.continuous_sqrt.tendsto (v : ℝ)).comp hv_l_conv).sub
          (tendsto_const_nhds (x := Real.sqrt (v : ℝ)))).abs
    simpa only [zero_mul] using hsqrt.mul_const _
  let Y_arr : ℕ → ℕ → Ω → ℝ :=
    fun j i ω ↦ (Real.sqrt (l j : ℝ))⁻¹ * ⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ
  have hY_dom : ∀ j i ω, |Y_arr j i ω| ^ (2 + η) ≤
      ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) *
        ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η) := fun j i ω ↦ by
    have hl_pos : (0 : ℝ) < l j := Nat.cast_pos.mpr (hl_ge1 j)
    dsimp only [Y_arr]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hl_pos)),
      Real.mul_rpow (by positivity) (abs_nonneg _)]
    have hsqrt_pow : ((Real.sqrt (l j : ℝ))⁻¹) ^ (2 + η) = (l j : ℝ) ^ (-(2 + η) / 2) := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hl_pos.le, ← Real.rpow_neg hl_pos.le]
      congr 1; ring
    have hcs : |⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ| ^ (2 + η) ≤
        ‖h‖ ^ (2 + η) * ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η) := by
      calc |⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ| ^ (2 + η)
          ≤ (‖X_seq i (θ_seq (l j)) ω‖ * ‖h‖) ^ (2 + η) :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) (by positivity)
        _ = ‖h‖ ^ (2 + η) * ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η) := by
            rw [mul_comm, Real.mul_rpow (norm_nonneg h) (norm_nonneg _)]
    rw [hsqrt_pow]
    calc (l j : ℝ) ^ (-(2 + η) / 2) * |⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ| ^ (2 + η)
        ≤ (l j : ℝ) ^ (-(2 + η) / 2) *
            (‖h‖ ^ (2 + η) * ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η)) :=
          mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hl_pos.le _)
      _ = ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) *
            ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η) := by ring
  have hY_asm : ∀ j, ∀ i < l j, AEStronglyMeasurable (Y_arr j i) (P (θ_seq (l j))) :=
    fun j i _ ↦ aestronglyMeasurable_const.mul
      ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
        (hXseq_asm i (θ_seq (l j))))
  have hrpow_abs : Continuous (fun y : ℝ ↦ |y| ^ (2 + η)) :=
    (Real.continuous_rpow_const (by positivity)).comp continuous_abs
  have hrpow_norm : Continuous (fun x : H ↦ ‖x‖ ^ (2 + η)) :=
    (Real.continuous_rpow_const (by positivity)).comp continuous_norm
  have hY_int : ∀ j, ∀ i < l j,
      Integrable (fun ω ↦ |Y_arr j i ω| ^ (2 + η)) (P (θ_seq (l j))) := fun j i hi ↦ by
    have hid_pow : Integrable (fun ω ↦ ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η))
        (P (θ_seq (l j))) :=
      ((hident i (θ_seq (l j))).comp hrpow_norm.measurable).integrable_iff.mpr
        (h_int (θ_seq (l j)))
    exact (hid_pow.const_mul _).mono'
      (hrpow_abs.comp_aestronglyMeasurable (hY_asm j i hi))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hY_dom j i ω)
  have hlyap : Tendsto (fun j ↦ ∑ i ∈ Finset.range (l j),
      ∫ ω, |Y_arr j i ω| ^ (2 + η) ∂P (θ_seq (l j))) atTop (𝓝 0) := by
    have hdom_lim : Tendsto (fun j : ℕ ↦
        (l j : ℝ) ^ (-η / 2) * (‖h‖ ^ (2 + η) * K_mom)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(η / 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (half_pos hη)
      have h2 : Tendsto (fun j : ℕ ↦ (l j : ℝ) ^ (-η / 2)) atTop (𝓝 0) := by
        have heq : -(η / 2) = -η / 2 := by ring
        rw [← heq]
        exact h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hl_top)
      simpa only [zero_mul] using h2.mul_const _
    refine squeeze_zero
      (fun j ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun j ↦ ?_) hdom_lim
    have hl_pos : (0 : ℝ) < l j := Nat.cast_pos.mpr (hl_ge1 j)
    have hterm : ∀ i ∈ Finset.range (l j),
        ∫ ω, |Y_arr j i ω| ^ (2 + η) ∂P (θ_seq (l j)) ≤
          ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) * K_mom := fun i hi ↦ by
      have hid_pow := (hident i (θ_seq (l j))).comp hrpow_norm.measurable
      have hint_i : Integrable (fun ω ↦ ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η))
          (P (θ_seq (l j))) := hid_pow.integrable_iff.mpr (h_int (θ_seq (l j)))
      calc ∫ ω, |Y_arr j i ω| ^ (2 + η) ∂P (θ_seq (l j))
          ≤ ∫ ω, ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) *
              ‖X_seq i (θ_seq (l j)) ω‖ ^ (2 + η) ∂P (θ_seq (l j)) :=
            integral_mono (hY_int j i (Finset.mem_range.mp hi))
              (hint_i.const_mul _) (hY_dom j i)
        _ = ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) *
              ∫ ω, ‖X (θ_seq (l j)) ω‖ ^ (2 + η) ∂P (θ_seq (l j)) := by
            have hid_eq := hid_pow.integral_eq
            dsimp only [Function.comp_def] at hid_eq
            rw [integral_const_mul, hid_eq]
        _ ≤ ((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) * K_mom :=
            mul_le_mul_of_nonneg_left (h_mom _) (by positivity)
    calc ∑ i ∈ Finset.range (l j), ∫ ω, |Y_arr j i ω| ^ (2 + η) ∂P (θ_seq (l j))
        ≤ ∑ _ ∈ Finset.range (l j), (((l j : ℝ) ^ (-(2 + η) / 2) * ‖h‖ ^ (2 + η)) * K_mom) :=
          Finset.sum_le_sum hterm
      _ = (l j : ℝ) ^ (1 : ℝ) * (l j : ℝ) ^ (-(2 + η) / 2) * (‖h‖ ^ (2 + η) * K_mom) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_one]
          ring
      _ = (l j : ℝ) ^ (-η / 2) * (‖h‖ ^ (2 + η) * K_mom) := by
          rw [← Real.rpow_add hl_pos]
          congr 2; ring
  have hY_indep : ∀ j, iIndepFun ((Finset.range (l j)).restrict (Y_arr j)) (P (θ_seq (l j))) :=
    fun j ↦ (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective
      (hindep (θ_seq (l j)))).comp
      (fun _ x ↦ (Real.sqrt (l j : ℝ))⁻¹ * ⟪x, h⟫_ℝ)
      (fun _ ↦ measurable_const.mul (continuous_id.inner continuous_const).measurable)
  have hY_mean : ∀ j, ∀ i < l j, ∫ ω, Y_arr j i ω ∂P (θ_seq (l j)) = 0 := fun j i _ ↦ by
    dsimp only [Y_arr]
    have hrew : ∀ ω, ⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ =
        (innerSL ℝ h) (X_seq i (θ_seq (l j)) ω) := fun ω ↦ real_inner_comm h _
    simp_rw [hrew]
    rw [integral_const_mul,
      (innerSL ℝ h).integral_comp_comm ((hXseq_lp2 i _).integrable one_le_two),
      (hident i (θ_seq (l j))).integral_eq, hmean _, map_zero, mul_zero]
  have hY_var : Tendsto (fun j ↦ ∑ i ∈ Finset.range (l j),
      ∫ ω, Y_arr j i ω ^ 2 ∂P (θ_seq (l j))) atTop (𝓝 (v : ℝ)) := by
    refine hv_l_conv.congr fun j ↦ ?_
    have hl_pos : (0 : ℝ) < l j := Nat.cast_pos.mpr (hl_ge1 j)
    have hterm : ∀ i ∈ Finset.range (l j),
        ∫ ω, Y_arr j i ω ^ 2 ∂P (θ_seq (l j)) = (l j : ℝ)⁻¹ * v_seq (m' (j + 1)) :=
      fun i _ ↦ by
        have hpt : ∀ ω, Y_arr j i ω ^ 2 =
            (l j : ℝ)⁻¹ * ⟪X_seq i (θ_seq (l j)) ω, h⟫_ℝ ^ 2 := fun ω ↦ by
          dsimp only [Y_arr]; rw [mul_pow, inv_pow, Real.sq_sqrt hl_pos.le]
        simp_rw [hpt]
        rw [integral_const_mul]
        congr 1
        have hcont_h : Continuous (fun x : H ↦ ⟪x, h⟫_ℝ ^ 2) :=
          (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := h))).pow 2
        have hid_h := ((hident i (θ_seq (l j))).comp hcont_h.measurable).integral_eq
        dsimp only [Function.comp_def] at hid_h
        rw [hid_h]
        dsimp only [v_seq, l]
        rw [covOp, inner_crossCovOp (hX_lp2 _) (hX_lp2 _) h h, hmean _]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp [sq]
    symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_inv_cancel_left₀ hl_pos.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov
    (P := fun j ↦ P (θ_seq (l j))) (P' := gaussianReal 0 v) (Z := (id : ℝ → ℝ))
    hη hY_asm hY_int hlyap hY_indep hY_mean hY_var (HasLaw.id (μ := gaussianReal 0 v))
  have hclt_dBL : Tendsto (fun j : ℕ ↦
      MeasureTheory.boundedLipDist
        ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
        (gaussianReal 0 v)) atTop (𝓝 0) := by
    have h1 := MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp hclt.tendsto
    refine h1.congr fun j ↦ ?_
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    congr 2; ext ω
    dsimp only [Y_arr, S_seq]
    rw [← Finset.mul_sum, inner_smul_left, RCLike.conj_to_real, sum_inner]
  have hsum_dBL : Tendsto (fun j : ℕ ↦
      MeasureTheory.boundedLipDist
        ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
        (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1)))))) atTop (𝓝 0) := by
    have hmaj_sum : Tendsto (fun j : ℕ ↦
        MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
          (gaussianReal 0 v) +
        MeasureTheory.boundedLipDist
          (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1)))))
          (gaussianReal 0 v)) atTop (𝓝 0) := by
      simpa only [add_zero] using hclt_dBL.add hgauss_dBL
    refine squeeze_zero (fun _ ↦ MeasureTheory.boundedLipDist_nonneg _ _) (fun j ↦ ?_) hmaj_sum
    have : IsProbabilityMeasure
        ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ)) :=
      isProbabilityMeasure_map_any _ _
    calc MeasureTheory.boundedLipDist
          ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
          (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1)))))
        ≤ MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
            (gaussianReal 0 v) +
          MeasureTheory.boundedLipDist
            (gaussianReal 0 v)
            (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1))))) :=
          MeasureTheory.boundedLipDist_triangle _ _ _
      _ = MeasureTheory.boundedLipDist
            ((P (θ_seq (l j))).map (fun ω ↦ ⟪S_seq (l j) (θ_seq (l j)) ω, h⟫_ℝ))
            (gaussianReal 0 v) +
          MeasureTheory.boundedLipDist
            (gaussianReal 0 (Real.toNNReal (v_seq (m' (j + 1)))))
            (gaussianReal 0 v) := by
          rw [MeasureTheory.boundedLipDist_comm (gaussianReal 0 v)]
  obtain ⟨j₀, hj₀⟩ := ((Metric.tendsto_nhds.mp hsum_dBL) (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)] at hj₀
  have hge := hm_ge (m' (j₀ + 1))
  change ε ≤ MeasureTheory.boundedLipDist
    ((P (θ_seq (l j₀))).map (fun ω ↦ ⟪S_seq (l j₀) (θ_seq (l j₀)) ω, h⟫_ℝ))
    (gaussianReal 0 (Real.toNNReal (v_seq (m' (j₀ + 1))))) at hge
  linarith

/-- **Proposition 19 (`prop:uniform-clt`, `article.tex:2762–2805`, measure/law form)**: let
$(X_\theta)_{\theta \in \Theta}$ be mean-zero random variables in a separable complete real Hilbert
space $H$ with $\mathbb{E}_\theta[\lVert X_\theta \rVert^{2+\eta}] \le K_{\mathrm{mom}}$
($K_{\mathrm{mom}}, \eta > 0$) and covariance operators $\mathscr{C}_\theta =
\mathrm{covOp}\;(P_\theta)\;(X_\theta)$. Suppose $(X_{i, \theta})_{i \in \mathbb{N}}$ is i.i.d.
with the same distribution as $X_\theta$ under $P_\theta$ for each $\theta \in \Theta$, and for
some orthonormal basis `e : HilbertBasis ℕ ℝ H` the uniform covariance tail condition Eq. (15)
(`article.tex:2767`) holds:
\[
  \lim_{K \to \infty} \sup_{\theta \in \Theta}
    \sum_{k=0}^\infty \langle \mathscr{C}_\theta e_{K+k}, e_{K+k} \rangle = 0.
\]
Then the scaled sums $S_{n, \theta} = n^{-1/2} \sum_{i=0}^{n-1} X_{i, \theta}$ converge uniformly in
distribution (`boundedLipDist`) to $\mathcal{N}(0, \mathscr{C}_\theta) =
\mathrm{hilbertGaussian}\;0\;\mathscr{C}_\theta$. -/
theorem prop19_uniform_hilbert_clt_law {Θ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H} {X_seq : ℕ → Θ → Ω → H}
    (e : HilbertBasis ℕ ℝ H)
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    {η K_mom : ℝ} (hη : 0 < η) (hK : 0 < K_mom)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (2 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hindep : ∀ θ, iIndepFun (fun i ↦ X_seq i θ) (P θ))
    (hident : ∀ i θ, IdentDistrib (X_seq i θ) (X θ) (P θ) (P θ))
    (htail : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ⟪covOp (P θ) (X θ) (e (K + k)), e (K + k)⟫_ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω))
        (hilbertGaussian 0 (covOp (P θ) (X θ))))) atTop (𝓝 0) := by
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have hX_asm : ∀ θ, AEStronglyMeasurable (X θ) (P θ) :=
      fun θ ↦ (hident 0 θ).aemeasurable_snd.aestronglyMeasurable
    have hX_sq_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ 2) (P θ) := fun θ ↦
      ((integrable_const (1 : ℝ)).fun_add (h_int θ)).mono' (((hX_asm θ).norm).pow 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact norm_sq_le_one_add_rpow (X θ ω) (by linarith))
    have hX_lp2 : ∀ θ, MemLp (X θ) 2 (P θ) := fun θ ↦
      (memLp_two_iff_integrable_sq_norm (hX_asm θ)).mpr (hX_sq_int θ)
    have hX_sq_bd : ∀ θ, ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun θ ↦ by
      calc ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ
          ≤ ∫ ω, (1 + ‖X θ ω‖ ^ (2 + η)) ∂P θ :=
            integral_mono (hX_sq_int θ) ((integrable_const (1 : ℝ)).fun_add (h_int θ))
              (fun ω ↦ norm_sq_le_one_add_rpow (X θ ω) (by linarith))
        _ = 1 + ∫ ω, ‖X θ ω‖ ^ (2 + η) ∂P θ := by
            rw [integral_add (integrable_const (1 : ℝ)) (h_int θ),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ 1 + K_mom := by linarith [h_mom θ]
    have hXseq_lp2 : ∀ i θ, MemLp (X_seq i θ) 2 (P θ) :=
      fun i θ ↦ (hident i θ).symm.memLp_snd (hX_lp2 θ)
    have hC_pos : ∀ θ, (covOp (P θ) (X θ)).IsPositive := fun θ ↦ by
      rw [covOp_eq_centeredCovarianceOperator (hX_lp2 θ)]
      exact isPositive_centeredCovarianceOperator ((P θ).map (X θ))
    have hC_tc : ∀ θ, covOp (P θ) (X θ) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := fun θ ↦ by
      rw [covOp_eq_centeredCovarianceOperator (hX_lp2 θ)]
      exact centeredCovarianceOperator_mem_traceClass
        ((memLp_map_measure_iff aestronglyMeasurable_id (hX_lp2 θ).aemeasurable).2 (hX_lp2 θ))
    let τ : ℕ → ℝ := fun K ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ⟪covOp (P θ) (X θ) (e (K + k)), e (K + k)⟫_ℝ)
    have htail_θ_le : ∀ θ K,
        ∑' k : ℕ, ⟪covOp (P θ) (X θ) (e (K + k)), e (K + k)⟫_ℝ ≤ 1 + K_mom := fun θ K ↦ by
      rw [← integral_norm_sub_headProj_sq_eq (hX_lp2 θ) (hmean θ) e K]
      have hproj_le : ∀ x : H, ‖x - basisHeadIncl e K (basisHeadProj e K x)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        fun x ↦ by
          rw [norm_sub_headProj_sq_eq_tsum e K x]
          have hsum_x : HasSum (fun j : ℕ ↦ ⟪x, e j⟫_ℝ ^ 2)
              ((‖x‖ ^ 2 - ∑ i ∈ Finset.range K, ⟪x, e i⟫_ℝ ^ 2) +
                ∑ i ∈ Finset.range K, ⟪x, e i⟫_ℝ ^ 2) := by
            rw [sub_add_cancel]
            exact hasSum_inner_basis_sq e x
          have hshift := (hasSum_nat_add_iff K (f := fun j : ℕ ↦ ⟪x, e j⟫_ℝ ^ 2)).mpr hsum_x
          have hcongr : (fun k : ℕ ↦ ⟪x, e (k + K)⟫_ℝ ^ 2) = fun k : ℕ ↦ ⟪x, e (K + k)⟫_ℝ ^ 2 := by
            ext k; rw [Nat.add_comm]
          rw [hcongr] at hshift
          have heq := hshift.tsum_eq
          have hhead_nn : 0 ≤ ∑ i ∈ Finset.range K, ⟪x, e i⟫_ℝ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
      let P_K : H →L[ℝ] H := basisHeadIncl e K ∘L basisHeadProj e K
      exact (integral_mono
        (((hX_lp2 θ).sub (P_K.comp_memLp' (hX_lp2 θ))).integrable_norm_pow (by norm_num))
        (hX_sq_int θ) fun ω ↦ hproj_le (X θ ω)).trans (hX_sq_bd θ)
    have hτ_bdd : ∀ K, BddAbove (Set.range fun θ : Θ ↦
        ∑' k : ℕ, ⟪covOp (P θ) (X θ) (e (K + k)), e (K + k)⟫_ℝ) :=
      fun K ↦ ⟨1 + K_mom, by rintro _ ⟨θ, rfl⟩; exact htail_θ_le θ K⟩
    have hτ_nn : ∀ K, 0 ≤ τ K := fun K ↦
      Real.sSup_nonneg (by
        rintro _ ⟨θ, rfl⟩
        exact tsum_nonneg fun k ↦ by simpa using (hC_pos θ).re_inner_nonneg_left (e (K + k)))
    let S_seq : ℕ → Θ → Ω → H :=
      fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω
    let P' : Θ → Measure (Ω × H) :=
      fun θ ↦ (P θ).prod (hilbertGaussian 0 (covOp (P θ) (X θ)))
    let S'_seq : ℕ → Θ → Ω × H → H := fun n θ p ↦ S_seq n θ p.1
    let Z' : Θ → Ω × H → H := fun _ p ↦ p.2
    have hS_lp2 : ∀ n θ, MemLp (S_seq n θ) 2 (P θ) := fun n θ ↦
      (memLp_finsetSum (Finset.range n) fun i _ ↦ hXseq_lp2 i θ).const_smul _
    have hfst_map : ∀ θ, (P' θ).map Prod.fst = P θ := fun θ ↦ by
      change ((P θ).prod (hilbertGaussian 0 (covOp (P θ) (X θ)))).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hmap_S' : ∀ n θ, (P' θ).map (S'_seq n θ) = (P θ).map (S_seq n θ) := fun n θ ↦ by
      have h1 : S'_seq n θ = S_seq n θ ∘ Prod.fst := rfl
      have hae : AEMeasurable (S_seq n θ) ((P' θ).map Prod.fst) := by
        rw [hfst_map θ]; exact (hS_lp2 n θ).aemeasurable
      rw [h1, ← AEMeasurable.map_map_of_aemeasurable hae measurable_fst.aemeasurable, hfst_map θ]
    have hmap_Z' : ∀ θ, (P' θ).map (Z' θ) = hilbertGaussian 0 (covOp (P θ) (X θ)) := fun θ ↦ by
      change ((P θ).prod (hilbertGaussian 0 (covOp (P θ) (X θ)))).map Prod.snd = _
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hdBL_eq : ∀ n θ, dBL (P' θ) (S'_seq n θ) (Z' θ) =
        MeasureTheory.boundedLipDist ((P θ).map (S_seq n θ))
          (hilbertGaussian 0 (covOp (P θ) (X θ))) := fun n θ ↦ by
      rw [dBL, hmap_S', hmap_Z']
    suffices hmain : UniformlyConvergesInDistrib P' S'_seq Z' by
      refine hmain.congr fun n ↦ ?_
      congr 1; ext r; constructor
      · rintro ⟨θ, rfl⟩; exact ⟨θ, (hdBL_eq n θ).symm⟩
      · rintro ⟨θ, rfl⟩; exact ⟨θ, hdBL_eq n θ⟩
    have hS'_aem : ∀ n θ, AEMeasurable (S'_seq n θ) (P' θ) := fun n θ ↦ by
      change AEMeasurable (S_seq n θ ∘ Prod.fst) (P' θ)
      have hae : AEMeasurable (S_seq n θ) ((P' θ).map Prod.fst) := by
        rw [hfst_map θ]; exact (hS_lp2 n θ).aemeasurable
      exact hae.comp_measurable measurable_fst
    have hZ'_aem : ∀ θ, AEMeasurable (Z' θ) (P' θ) := fun _ ↦ measurable_snd.aemeasurable
    have hS_mean : ∀ n θ, ∫ ω, S_seq n θ ω ∂P θ = 0 := fun n θ ↦ by
      dsimp only [S_seq]
      rw [integral_smul, integral_finsetSum (Finset.range n) fun i _ ↦
        (hXseq_lp2 i θ).integrable one_le_two]
      have h0 : ∑ i ∈ Finset.range n, ∫ ω, X_seq i θ ω ∂P θ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hident i θ).integral_eq, hmean θ]
      rw [h0, smul_zero]
    have hS_sq_bd : ∀ n θ, ∫ ω, ‖S_seq n θ ω‖ ^ 2 ∂P θ ≤ 1 + K_mom := fun n θ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · dsimp only [S_seq]; simp; linarith
      · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have hpt : ∀ ω, ‖S_seq n θ ω‖ ^ 2 =
            (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, X_seq i θ ω‖ ^ 2 := fun ω ↦ by
          dsimp only [S_seq]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_r)),
            mul_pow, inv_pow, Real.sq_sqrt hn_r.le]
        simp_rw [hpt]
        rw [integral_const_mul, lemma8_hilbert_expected_sq_norm_sum_range
          (fun i _ ↦ hXseq_lp2 i θ)
          (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective (hindep θ))
          (fun i _ ↦ by rw [(hident i θ).integral_eq, hmean θ])]
        have hid_sq : ∀ i ∈ Finset.range n,
            ∫ ω, ‖X_seq i θ ω‖ ^ 2 ∂P θ = ∫ ω, ‖X θ ω‖ ^ 2 ∂P θ := fun i _ ↦
          ((hident i θ).comp (continuous_norm.pow 2).measurable).integral_eq
        rw [Finset.sum_congr rfl hid_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_r.ne']
        exact hX_sq_bd θ
    have hS_cov : ∀ {n : ℕ} (_ : 1 ≤ n) (θ : Θ),
        covOp (P θ) (S_seq n θ) = covOp (P θ) (X θ) := fun {n} hn1 θ ↦ by
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      ext u; apply ext_inner_right ℝ; intro v
      rw [covOp, inner_crossCovOp (hS_lp2 n θ) (hS_lp2 n θ) v u,
        covOp, inner_crossCovOp (hX_lp2 θ) (hX_lp2 θ) v u, hS_mean n θ, hmean θ]
      simp only [sub_zero]
      have hpol : ∀ x : H, ⟪x, v⟫_ℝ * ⟪x, u⟫_ℝ =
          ((⟪x, v + u⟫_ℝ ^ 2 - ⟪x, v - u⟫_ℝ ^ 2) : ℝ) / 4 := fun x ↦ by
        rw [inner_add_right, inner_sub_right]; ring
      have hinner_S_sq : ∀ w : H,
          ∫ ω, ⟪S_seq n θ ω, w⟫_ℝ ^ 2 ∂P θ = ∫ ω, ⟪X θ ω, w⟫_ℝ ^ 2 ∂P θ := fun w ↦ by
        let Y_w : ℕ → Ω → ℝ := fun i ω ↦ ⟪X_seq i θ ω, w⟫_ℝ
        have hYw_lp2 : ∀ i < n, MemLp (Y_w i) 2 (P θ) := fun i _ ↦ by
          have hrew : Y_w i = ⇑(innerSL ℝ w) ∘ X_seq i θ := by
            ext ω; exact real_inner_comm w _
          rw [hrew]; exact (innerSL ℝ w).comp_memLp' (hXseq_lp2 i θ)
        have hYw_indep : iIndepFun ((Finset.range n).restrict Y_w) (P θ) :=
          (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective (hindep θ)).comp
            (fun _ x ↦ ⟪x, w⟫_ℝ)
            (fun _ ↦ (continuous_id.inner continuous_const).measurable)
        have hYw_mean : ∀ i < n, ∫ ω, Y_w i ω ∂P θ = 0 := fun i _ ↦ by
          have hrew : ∀ ω, Y_w i ω = (innerSL ℝ w) (X_seq i θ ω) := fun ω ↦ real_inner_comm w _
          simp_rw [hrew]
          rw [(innerSL ℝ w).integral_comp_comm ((hXseq_lp2 i θ).integrable one_le_two),
            (hident i θ).integral_eq, hmean θ, map_zero]
        have hpt : ∀ ω, ⟪S_seq n θ ω, w⟫_ℝ ^ 2 =
            (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, Y_w i ω‖ ^ 2 := fun ω ↦ by
          dsimp only [S_seq, Y_w]
          rw [inner_smul_left, RCLike.conj_to_real, sum_inner, mul_pow, inv_pow,
            Real.sq_sqrt hn_r.le, Real.norm_eq_abs, sq_abs]
        simp_rw [hpt]
        rw [integral_const_mul,
          lemma8_hilbert_expected_sq_norm_sum_range hYw_lp2 hYw_indep hYw_mean]
        have hid_w : ∀ i ∈ Finset.range n,
            ∫ ω, ‖Y_w i ω‖ ^ 2 ∂P θ = ∫ ω, ⟪X θ ω, w⟫_ℝ ^ 2 ∂P θ := fun i _ ↦ by
          simp_rw [Real.norm_eq_abs, sq_abs]
          have hcont_w : Continuous (fun x : H ↦ ⟪x, w⟫_ℝ ^ 2) :=
            (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := w))).pow 2
          exact ((hident i θ).comp hcont_w.measurable).integral_eq
        rw [Finset.sum_congr rfl hid_w, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_r.ne']
      have hint_S : ∀ w : H, Integrable (fun ω ↦ ⟪S_seq n θ ω, w⟫_ℝ ^ 2) (P θ) := fun w ↦ by
        have hrew : (fun ω ↦ ⟪S_seq n θ ω, w⟫_ℝ) = ⇑(innerSL ℝ w) ∘ S_seq n θ := by
          ext ω; exact real_inner_comm w _
        have hlp : MemLp (fun ω ↦ ⟪S_seq n θ ω, w⟫_ℝ) 2 (P θ) := by
          rw [hrew]; exact (innerSL ℝ w).comp_memLp' (hS_lp2 n θ)
        exact hlp.integrable_sq
      have hint_X : ∀ w : H, Integrable (fun ω ↦ ⟪X θ ω, w⟫_ℝ ^ 2) (P θ) := fun w ↦ by
        have hrew : (fun ω ↦ ⟪X θ ω, w⟫_ℝ) = ⇑(innerSL ℝ w) ∘ X θ := by
          ext ω; exact real_inner_comm w _
        have hlp : MemLp (fun ω ↦ ⟪X θ ω, w⟫_ℝ) 2 (P θ) := by
          rw [hrew]; exact (innerSL ℝ w).comp_memLp' (hX_lp2 θ)
        exact hlp.integrable_sq
      simp_rw [hpol, integral_div,
        integral_sub (hint_S (v + u)) (hint_S (v - u)),
        integral_sub (hint_X (v + u)) (hint_X (v - u)),
        hinner_S_sq (v + u), hinner_S_sq (v - u)]
    have htight_all_S : IsTightMeasureFamily
        (fun p : ℕ × Θ ↦ (P p.2).map (S_seq p.1 p.2)) := by
      have : ∀ p : ℕ × Θ, IsProbabilityMeasure ((P p.2).map (S_seq p.1 p.2)) :=
        fun p ↦ (Measure.isProbabilityMeasure_map_iff (hS_lp2 p.1 p.2).aemeasurable).2
          inferInstance
      refine isTightMeasureFamily_of_trace_and_tail e _ (by positivity : 0 ≤ 1 + K_mom)
        hτ_nn htail ?_ ?_ ?_
      · intro p
        exact (integrable_map_measure
          (((continuous_pow 2).comp continuous_norm).aestronglyMeasurable)
          (hS_lp2 p.1 p.2).aemeasurable).mpr ((hS_lp2 p.1 p.2).integrable_norm_pow (by norm_num))
      · intro p
        have hmap_sq := integral_map (hS_lp2 p.1 p.2).aemeasurable
          (((continuous_pow 2).comp continuous_norm).aestronglyMeasurable)
        dsimp only [Function.comp_def] at hmap_sq
        rw [hmap_sq]
        exact hS_sq_bd p.1 p.2
      · intro p K
        let P_K : H →L[ℝ] H := basisHeadIncl e K ∘L basisHeadProj e K
        have hmap_tail := integral_map (hS_lp2 p.1 p.2).aemeasurable
          (((continuous_pow 2).comp (continuous_id.sub P_K.continuous).norm).aestronglyMeasurable)
        simp only [Function.comp_def, Pi.sub_apply, id_eq, P_K,
          ContinuousLinearMap.comp_apply] at hmap_tail
        rw [hmap_tail]
        rcases Nat.eq_zero_or_pos p.1 with hp0 | hp_pos
        · dsimp only [S_seq]; rw [hp0]; simp [hτ_nn K]
        · rw [integral_norm_sub_headProj_sq_eq (hS_lp2 p.1 p.2) (hS_mean p.1 p.2) e K,
            hS_cov hp_pos p.2]
          exact le_csSup (hτ_bdd K) ⟨p.2, rfl⟩
    have hseq_tight_S' : IsSequentiallyTight P' S'_seq := by
      intro θ_seq
      simp_rw [hmap_S']
      rw [isTightMeasureFamily_iff_isTightMeasureSet]
      refine ((isTightMeasureFamily_iff_isTightMeasureSet _).1 htight_all_S).subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨(n, θ_seq n), rfl⟩
    have htight_Z' : IsUniformlyTight P' Z' := by
      unfold IsUniformlyTight
      simp_rw [hmap_Z']
      refine isTightMeasureFamily_of_trace_and_tail e _ (by positivity : 0 ≤ 1 + K_mom)
        hτ_nn htail ?_ ?_ ?_
      · intro θ
        exact (IsGaussian.memLp_two_id
          (μ := hilbertGaussian 0 (covOp (P θ) (X θ)))).integrable_norm_pow (by norm_num)
      · intro θ
        let μ_θ := hilbertGaussian (0 : H) (covOp (P θ) (X θ))
        have hμ_lp : MemLp (id : H → H) 2 μ_θ := IsGaussian.memLp_two_id (μ := μ_θ)
        have hrem0 := integral_norm_sub_headProj_sq_eq hμ_lp
          (integral_hilbertGaussian (0 : H) (covOp (P θ) (X θ))) e 0
        have hP0 : ∀ x : H, basisHeadIncl e 0 (basisHeadProj e 0 x) = 0 := fun x ↦ by
          simp [basisHeadIncl_apply]
        have hX0 := integral_norm_sub_headProj_sq_eq (hX_lp2 θ) (hmean θ) e 0
        have hcov_μ : covOp μ_θ (id : H → H) = covOp (P θ) (X θ) := by
          rw [covOp_eq_centeredCovarianceOperator hμ_lp, Measure.map_id,
            centeredCovarianceOperator_hilbertGaussian 0 (hC_pos θ) (hC_tc θ)]
        simp_rw [hP0, sub_zero, id_eq] at hrem0
        simp_rw [hP0, sub_zero] at hX0
        rw [hrem0, hcov_μ, ← hX0]
        exact hX_sq_bd θ
      · intro θ K
        let μ_θ := hilbertGaussian (0 : H) (covOp (P θ) (X θ))
        have hμ_lp : MemLp (id : H → H) 2 μ_θ := IsGaussian.memLp_two_id (μ := μ_θ)
        have hcov_μ : covOp μ_θ (id : H → H) = covOp (P θ) (X θ) := by
          rw [covOp_eq_centeredCovarianceOperator hμ_lp, Measure.map_id,
            centeredCovarianceOperator_hilbertGaussian 0 (hC_pos θ) (hC_tc θ)]
        have hremK := integral_norm_sub_headProj_sq_eq hμ_lp
          (integral_hilbertGaussian (0 : H) (covOp (P θ) (X θ))) e K
        simp only [id_eq] at hremK
        rw [hremK, hcov_μ]
        exact le_csSup (hτ_bdd K) ⟨θ, rfl⟩
    refine prop18_hilbert_uniform_conv_distrib_of_inner_and_tight P' hS'_aem hZ'_aem ?_
      hseq_tight_S' htight_Z'
    intro h
    rw [prop8_uniform_conv_distrib_seq_iff]
    intro θ_seq
    have hZ_inner_law : ∀ θ : Θ,
        ((P' θ).map (fun p : Ω × H ↦ ⟪Z' θ p, h⟫_ℝ)) =
          gaussianReal 0 (Real.toNNReal ⟪covOp (P θ) (X θ) h, h⟫_ℝ) := fun θ ↦ by
      let L_h : H →L[ℝ] ℝ := innerSL ℝ h
      have h1 : (P' θ).map (fun p : Ω × H ↦ ⟪Z' θ p, h⟫_ℝ) =
          (hilbertGaussian 0 (covOp (P θ) (X θ))).map L_h := by
        rw [← hmap_Z' θ, Measure.map_map L_h.measurable measurable_snd]
        congr 1; ext p; exact real_inner_comm h p.2
      rw [h1, IsGaussian.map_eq_gaussianReal L_h]
      let μ_θ := hilbertGaussian (0 : H) (covOp (P θ) (X θ))
      have hμ_lp : MemLp (id : H → H) 2 μ_θ := IsGaussian.memLp_two_id (μ := μ_θ)
      have hmean_L : μ_θ[L_h] = 0 := by
        rw [L_h.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ_θ)),
          integral_hilbertGaussian, map_zero]
      have hvar_L : Var[L_h; μ_θ] = ⟪covOp (P θ) (X θ) h, h⟫_ℝ := by
        have hmem_h : MemLp (fun z : H ↦ ⟪h, z⟫_ℝ) 2 μ_θ := by
          simpa [L_h] using L_h.comp_memLp' hμ_lp
        change Var[fun z : H ↦ ⟪h, z⟫_ℝ; μ_θ] = _
        rw [← covariance_self hmem_h.aemeasurable,
          ← covarianceBilin_apply_eq_cov hμ_lp,
          ← inner_centeredCovarianceOperator,
          centeredCovarianceOperator_hilbertGaussian (0 : H) (hC_pos θ) (hC_tc θ)]
      rw [hmean_L, hvar_L]
    have hS_inner_law : ∀ n θ,
        (P' θ).map (fun p : Ω × H ↦ ⟪S'_seq n θ p, h⟫_ℝ) =
          (P θ).map (fun ω ↦ ⟪S_seq n θ ω, h⟫_ℝ) := fun n θ ↦ by
      let L_h : H →L[ℝ] ℝ := innerSL ℝ h
      have h1 : (fun p : Ω × H ↦ ⟪S'_seq n θ p, h⟫_ℝ) = L_h ∘ S'_seq n θ := by
        ext p; exact real_inner_comm h _
      have h2 : (fun ω : Ω ↦ ⟪S_seq n θ ω, h⟫_ℝ) = L_h ∘ S_seq n θ := by
        ext ω; exact real_inner_comm h _
      rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable L_h.continuous.aemeasurable
        (hS'_aem n θ), hmap_S', AEMeasurable.map_map_of_aemeasurable
        L_h.continuous.aemeasurable (hS_lp2 n θ).aemeasurable]
    refine (prop19_marginal_inner_clt P hmean hη hK h_int h_mom hindep hident h θ_seq).congr
      fun n ↦ ?_
    rw [dBL, hS_inner_law, hZ_inner_law]
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : ∀ n : ℕ, (Set.range fun θ : Θ ↦
        MeasureTheory.boundedLipDist
          ((P θ).map (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω))
          (hilbertGaussian 0 (covOp (P θ) (X θ)))) = ∅ :=
      fun _ ↦ Set.range_eq_empty _
    simp_rw [hempty, Real.sSup_empty]
    exact tendsto_const_nhds

/-- **Proposition 19 (`prop:uniform-clt`, `article.tex:2762–2805`, random-variable form)**:
under the hypotheses of `prop19_uniform_hilbert_clt_law`, for any target random variables
$(Z_\theta)_{\theta \in \Theta}$ such that $(P_\theta)_\# Z_\theta =
\mathcal{N}(0, \mathscr{C}_\theta) = \mathrm{hilbertGaussian}\;0\;(\mathrm{covOp}\;(P_\theta)\;
(X_\theta))$, one has
\[
  \frac{1}{\sqrt{n}} \sum_{i=0}^{n-1} X_{i, \theta}
    \overset{\mathcal{D}}{\rightrightarrows} Z_\theta.
\] -/
theorem prop19_uniform_hilbert_clt {Θ Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X Z : Θ → Ω → H} {X_seq : ℕ → Θ → Ω → H}
    (e : HilbertBasis ℕ ℝ H)
    (hmean : ∀ θ, ∫ ω, X θ ω ∂P θ = 0)
    {η K_mom : ℝ} (hη : 0 < η) (hK : 0 < K_mom)
    (h_int : ∀ θ, Integrable (fun ω ↦ ‖X θ ω‖ ^ (2 + η)) (P θ))
    (h_mom : ∀ θ, ∫ ω, ‖X θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hindep : ∀ θ, iIndepFun (fun i ↦ X_seq i θ) (P θ))
    (hident : ∀ i θ, IdentDistrib (X_seq i θ) (X θ) (P θ) (P θ))
    (htail : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ⟪covOp (P θ) (X θ) (e (K + k)), e (K + k)⟫_ℝ)) atTop (𝓝 0))
    (hZ : ∀ θ, (P θ).map (Z θ) = hilbertGaussian 0 (covOp (P θ) (X θ))) :
    UniformlyConvergesInDistrib P
      (fun n θ ω ↦ ((Real.sqrt (n : ℝ))⁻¹) • ∑ i ∈ Finset.range n, X_seq i θ ω)
      Z := by
  have hlaw := prop19_uniform_hilbert_clt_law P e hmean hη hK h_int h_mom hindep hident htail
  unfold UniformlyConvergesInDistrib
  refine hlaw.congr fun n ↦ ?_
  congr 1; ext r; constructor <;> rintro ⟨θ, rfl⟩ <;> exact ⟨θ, by simp [dBL, hZ θ]⟩

end Papers.arxiv_2101_07108
