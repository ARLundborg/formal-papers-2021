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

public import Papers.arxiv_2101_07108.MultivariateGaussianNullPlanting

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Multivariate Simple Gaussian Conditional Independence Power Bound (Theorem 7)

Formalization of **Theorem 7**
(`thm:gaussian-conditional-independence-simple-multivariate-power-bound`, `article.tex:1809–1872`)
in Appendix A.1 of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in
Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), together with
**`thm7_literal_binom_n_radicand_neg_counterexample`**.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-- **Theorem 7 (`thm:gaussian-conditional-independence-simple-multivariate-power-bound`,
`article.tex:1809–1816`)**: Let $Q_0 = \mathrm{mvSimpleAltLaw}\;d_X\;d_Y\;d_Z\;\rho$ be the
mean-zero Gaussian distribution on $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times
\mathbb{R}^{d_Z}$ with identity marginal covariances, $\mathrm{Cov}(X, Z) = \mathrm{Cov}(Y, Z) = 0$,
and rectangular diagonal cross-covariance $\mathrm{Cov}(X, Y) = R$ with entries $\rho_i \in [0, 1)$
($r = \min(d_X, d_Y) > 0$). Assume $d_Z \ge r$ and let $d = \lfloor d_Z / r \rfloor$. For any
measurable test $\psi$ of size $\le \alpha$ over $\{P_0^{\otimes n} : P_0 \in \mathcal{P}_0^{Q_0}\}$
(even restricted to non-singular Gaussian nulls `mvNonsingularGaussianClass`), its power against
$Q_0^{\otimes n}$ satisfies
\[
  \beta \le \alpha + \frac{1}{2}\sqrt{-1 + \prod_{i=1}^r
    \left((1 + \rho_i)^n \sum_{k=0}^d \frac{\binom{d}{k}}{2^d (1 + (3 - 4k/d)\rho_i)^n}\right)}.
\]
(Note: `article.tex:1813, 1869` contains a minor typo `\binom{n}{k}` for `\binom{d}{k}`; see
`thm7_literal_binom_n_radicand_neg_counterexample` below.) -/
theorem thm7_gaussian_multivariate_power_bound (n dX dY dZ : ℕ)
    (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    {ψ : (Fin n → MVObs dX dY dZ) → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
        (mvSimpleAltLaw dX dY dZ ρ),
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) ψ ≤
      α + (1 / 2 : ℝ) * Real.sqrt
        (-1 + ∏ i : Fin (min dX dY), simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)) := by
  let r := min dX dY
  let d := dZ / r
  have hd : 0 < d := Nat.div_pos hrZ hr
  let RotSpace := Thm7RotSpace dX dY dZ hr hrZ
  let Φ_mv := thm7ObsEquiv dX dY dZ hr hrZ
  let Qrot := thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1
  let R_mv := thm7Ratio dX dY dZ hr hrZ hρ0 hρ1
  let Prot_mv := thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1
  let Pnull_mv := thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1
  let Φ_n : (Fin n → RotSpace) ≃ᵐ (Fin n → MVObs dX dY dZ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ Φ_mv
  let Qrot_n : Measure (Fin n → RotSpace) := iidSampleLaw n Qrot
  let f_mix : (Fin n → RotSpace) → ℝ :=
    fun v ↦ ((2 : ℝ) ^ (d * r))⁻¹ * ∑ τ : Fin r → Fin d → Bool, ∏ t : Fin n, R_mv τ (v t)
  have hf_mix_nonneg : ∀ v, 0 ≤ f_mix v := fun v ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦
      Finset.prod_nonneg fun t _ ↦ thm7Ratio_nonneg dX dY dZ hr hrZ hρ0 hρ1 τ (v t))
  have hf_mix_meas : Measurable f_mix :=
    measurable_const.mul (Finset.measurable_sum _ fun τ _ ↦
      Finset.measurable_prod _ fun t _ ↦
        (measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).comp (measurable_pi_apply t))
  let Pmix_rot : Measure (Fin n → RotSpace) :=
    Qrot_n.withDensity (fun v ↦ ENNReal.ofReal (f_mix v))
  let Pmix : Measure (Fin n → MVObs dX dY dZ) := Pmix_rot.map Φ_n
  have hProt_prob : ∀ τ, IsProbabilityMeasure (Prot_mv τ) :=
    fun τ ↦ isProbabilityMeasure_thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ
  have hProt_n : ∀ τ : Fin r → Fin d → Bool,
      Qrot_n.withDensity (fun v ↦ ENNReal.ofReal (∏ t : Fin n, R_mv τ (v t))) =
        iidSampleLaw n (Prot_mv τ) := by
    intro τ
    have := hProt_prob τ
    dsimp only [Qrot_n]
    rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
    symm; apply Measure.pi_eq; intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hprod_ind : (fun v : Fin n → RotSpace ↦
        (Set.univ.pi s).indicator (fun v' ↦ ENNReal.ofReal (∏ t : Fin n, R_mv τ (v' t))) v) =
        fun v ↦ ∏ t : Fin n, (s t).indicator (fun w ↦ ENNReal.ofReal (R_mv τ w)) (v t) := by
      ext v
      by_cases hv : v ∈ Set.univ.pi s
      · simp only [hv, Set.indicator_of_mem]
        rw [ENNReal.ofReal_prod_of_nonneg fun t _ ↦
          thm7Ratio_nonneg dX dY dZ hr hrZ hρ0 hρ1 τ (v t)]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hvt : v t ∈ s t := hv t (Set.mem_univ t)
        simp only [hvt, Set.indicator_of_mem]; rfl
      · rw [Set.indicator_of_notMem hv]
        simp only [Set.mem_univ_pi, not_forall] at hv
        rcases hv with ⟨t₀, ht₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
    simp_rw [hprod_ind]
    rw [TauCeti.lintegral_fintype_prod_eq_prod₀ _
      (fun t ↦ ((measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).ennreal_ofReal.indicator
        (hs t)).aemeasurable)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [lintegral_indicator (hs t), ← withDensity_apply _ (hs t)]
    dsimp only [Prot_mv, Qrot]; rw [thm7RotNullLaw_eq]
  have hPmix_eq_sum : Pmix =
      ∑ τ : Fin r → Fin d → Bool,
        ENNReal.ofReal (((2 : ℝ) ^ (d * r))⁻¹) • iidSampleLaw n (Pnull_mv τ) := by
    have hrot_sum : Pmix_rot =
        ∑ τ : Fin r → Fin d → Bool,
          ENNReal.ofReal (((2 : ℝ) ^ (d * r))⁻¹) • iidSampleLaw n (Prot_mv τ) := by
      ext A hA
      rw [withDensity_apply _ hA]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      have hrew : (fun v : Fin n → RotSpace ↦ ENNReal.ofReal (f_mix v)) =
          fun v ↦ ∑ τ : Fin r → Fin d → Bool,
            ENNReal.ofReal (((2 : ℝ) ^ (d * r))⁻¹) *
              ENNReal.ofReal (∏ t : Fin n, R_mv τ (v t)) := by
        ext v; dsimp only [f_mix]
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ Finset.prod_nonneg fun t _ ↦
            thm7Ratio_nonneg dX dY dZ hr hrZ hρ0 hρ1 τ (v t),
          Finset.mul_sum]
      simp_rw [hrew]
      rw [lintegral_finsetSum Finset.univ
        (f := fun (τ : Fin r → Fin d → Bool) (v : Fin n → RotSpace) ↦
          ENNReal.ofReal (((2 : ℝ) ^ (d * r))⁻¹) * ENNReal.ofReal (∏ t : Fin n, R_mv τ (v t)))
        fun τ _ ↦ measurable_const.mul ((Finset.measurable_prod _ fun t _ ↦
          (measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).comp
            (measurable_pi_apply t)).ennreal_ofReal)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [lintegral_const_mul (ENNReal.ofReal (((2 : ℝ) ^ (d * r))⁻¹))
        (f := fun v : Fin n → RotSpace ↦ ENNReal.ofReal (∏ t : Fin n, R_mv τ (v t)))
        ((Finset.measurable_prod _ fun t _ ↦
          (measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).comp
            (measurable_pi_apply t)).ennreal_ofReal),
        ← withDensity_apply _ hA, hProt_n τ]
    dsimp only [Pmix]
    rw [hrot_sum]
    ext A hA
    rw [Measure.map_apply Φ_n.measurable hA]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have := hProt_prob τ
    have : IsProbabilityMeasure (Pnull_mv τ) := by
      dsimp only [Pnull_mv]; rw [thm7NullLaw_eq]
      exact (Measure.isProbabilityMeasure_map_iff Φ_mv.measurable.aemeasurable).2 (hProt_prob τ)
    have hpi_map : (iidSampleLaw n (Prot_mv τ)).map Φ_n = iidSampleLaw n (Pnull_mv τ) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨Φ_mv.measurable, (thm7NullLaw_eq dX dY dZ hr hrZ hρ0 hρ1 τ).symm⟩).map_eq
    rw [← hpi_map, Measure.map_apply Φ_n.measurable hA]
  have hPnull_prob : ∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
      (mvSimpleAltLaw dX dY dZ ρ), IsProbabilityMeasure (iidSampleLaw n P₀) := by
    intro P₀ hP₀
    rw [mem_marginalMatchedNullClass] at hP₀
    rcases (mem_mvNonsingularGaussianClass dX dY dZ).1 hP₀.1.1 with ⟨m₀, S₀, _, rfl⟩
    have : IsProbabilityMeasure ((multivariateGaussian m₀ S₀).map (equivMVObs dX dY dZ)) :=
      (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    infer_instance
  have hPmix_hull : Pmix ∈
      tvClosedConvexHull
        (iidSampleLaw n ''
          marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
            (mvSimpleAltLaw dX dY dZ ρ)) := by
    apply measureConvexHull_subset_tvClosedConvexHull
    · rintro _ ⟨P₀, hP₀, rfl⟩; exact hPnull_prob P₀ hP₀
    · rw [mem_measureConvexHull_iff]
      let eBool := Fintype.equivFin (Fin r → Fin d → Bool)
      have hcard : Fintype.card (Fin r → Fin d → Bool) = 2 ^ (d * r) := by
        simp [pow_mul]
      refine ⟨Fintype.card (Fin r → Fin d → Bool), Fintype.card_pos,
        fun _ ↦ ((2 : ℝ) ^ (d * r))⁻¹,
        fun idx ↦ iidSampleLaw n (Pnull_mv (eBool.symm idx)),
        fun _ ↦ by positivity,
        by simp [hcard],
        fun idx ↦ ⟨Pnull_mv (eBool.symm idx),
          thm7_nullLaw_mem_marginalMatchedNullClass dX dY dZ hr hrZ hρ0 hρ1 _, rfl⟩, ?_⟩
      rw [hPmix_eq_sum, ← eBool.sum_comp]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hQ_prob : IsProbabilityMeasure (mvSimpleAltLaw dX dY dZ ρ) := by
    rw [← thm7_rotAltLaw_map_eq dX dY dZ hr hrZ hρ0 hρ1]
    exact (Measure.isProbabilityMeasure_map_iff Φ_mv.measurable.aemeasurable).2 inferInstance
  have hQ_n_map : Qrot_n.map Φ_n = iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ) := by
    dsimp only [Qrot_n]
    rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
    exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      ⟨Φ_mv.measurable, thm7_rotAltLaw_map_eq dX dY dZ hr hrZ hρ0 hρ1⟩).map_eq
  have : IsProbabilityMeasure Pmix_rot := by
    have h1 : IsProbabilityMeasure Pmix := (mem_tvClosedConvexHull_iff.1 hPmix_hull).1
    refine ⟨?_⟩
    have : Pmix Set.univ = 1 := measure_univ
    rwa [Measure.map_apply Φ_n.measurable MeasurableSet.univ, Set.preimage_univ] at this
  have hdTV_eq : dTV Pmix (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) = dTV Pmix_rot Qrot_n := by
    rw [← hQ_n_map]
    exact dTV_map_measurableEquiv Pmix_rot Qrot_n Φ_n
  let f1 : ∀ i : Fin r, (Fin n → ℝ × ℝ × (Fin d → ℝ)) → ℝ := fun i u ↦
    ((2 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool, ∏ t : Fin n,
      blockRatio d (ρ i) (hρ0 i) (hρ1 i) σ (u t)
  let projBlocks : (Fin n → RotSpace) → (Fin r → Fin n → ℝ × ℝ × (Fin d → ℝ)) :=
    fun v i t ↦ (v t).1 i
  have hprojBlocks_mp : MeasurePreserving projBlocks Qrot_n
      (Measure.pi fun i : Fin r ↦ iidSampleLaw n (blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))) := by
    dsimp only [Qrot_n, Qrot]
    rw [iidSampleLaw_eq_pi, thm7RotAltLaw_eq]
    have hfst : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : Fin n ↦ thm7RotBlocksLaw dX dY dZ hρ0 hρ1).prod
          (Measure.pi fun _ : Fin n ↦ thm7RemLaw dX dY dZ hr hrZ))
        (Measure.pi fun _ : Fin n ↦ thm7RotBlocksLaw dX dY dZ hρ0 hρ1) :=
      ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hmp1 := hfst.comp
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow
        (Fin r → ℝ × ℝ × (Fin d → ℝ)) (Thm7RemIdx dX dY dZ hr hrZ → ℝ) (Fin n)
        (fun _ ↦ thm7RotBlocksLaw dX dY dZ hρ0 hρ1)
        (fun _ ↦ thm7RemLaw dX dY dZ hr hrZ))
    have hmp2 : MeasurePreserving
        (MeasurableEquiv.curry (Fin n) (Fin r) (ℝ × ℝ × (Fin d → ℝ))).symm
        (Measure.pi fun _ : Fin n ↦ thm7RotBlocksLaw dX dY dZ hρ0 hρ1)
        (Measure.pi fun p : Fin n × Fin r ↦
          blockRotLaw d (ρ p.2) (hρ0 p.2) (hρ1 p.2)) := by
      rw [thm7RotBlocksLaw_eq]
      exact (TauCeti.measurePreserving_curry
        (fun (_ : Fin n) (i : Fin r) ↦ blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))).symm
    have hmp3 := MeasureTheory.measurePreserving_piCongrLeft
      (fun p : Fin r × Fin n ↦ blockRotLaw d (ρ p.1) (hρ0 p.1) (hρ1 p.1))
      (Equiv.prodComm (Fin n) (Fin r))
    have hmp4 : MeasurePreserving
        (MeasurableEquiv.curry (Fin r) (Fin n) (ℝ × ℝ × (Fin d → ℝ)))
        (Measure.pi fun p : Fin r × Fin n ↦ blockRotLaw d (ρ p.1) (hρ0 p.1) (hρ1 p.1))
        (Measure.pi fun i : Fin r ↦ iidSampleLaw n (blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))) := by
      simp_rw [iidSampleLaw_eq_pi]
      exact TauCeti.measurePreserving_curry
        (fun (i : Fin r) (_ : Fin n) ↦ blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))
    have htot := hmp4.comp (hmp3.comp (hmp2.comp hmp1))
    have hfun_eq : (⇑(MeasurableEquiv.curry (Fin r) (Fin n) (ℝ × ℝ × (Fin d → ℝ))) ∘
        ⇑(MeasurableEquiv.piCongrLeft
          (fun _ : Fin r × Fin n ↦ ℝ × ℝ × (Fin d → ℝ)) (Equiv.prodComm (Fin n) (Fin r))) ∘
        ⇑(MeasurableEquiv.curry (Fin n) (Fin r) (ℝ × ℝ × (Fin d → ℝ))).symm ∘
        (Prod.fst ∘ ⇑(MeasurableEquiv.arrowProdEquivProdArrow
          (Fin r → ℝ × ℝ × (Fin d → ℝ)) (Thm7RemIdx dX dY dZ hr hrZ → ℝ) (Fin n)))) =
        projBlocks := by
      funext v i t
      simpa [projBlocks, MeasurableEquiv.curry_apply, MeasurableEquiv.curry_symm_apply,
        MeasurableEquiv.arrowProdEquivProdArrow] using
        MeasurableEquiv.piCongrLeft_apply_apply (Equiv.prodComm (Fin n) (Fin r))
          (β := fun _ ↦ ℝ × ℝ × (Fin d → ℝ))
          ((MeasurableEquiv.curry (Fin n) (Fin r) (ℝ × ℝ × (Fin d → ℝ))).symm fun c ↦ (v c).1)
          (t, i)
    rwa [hfun_eq] at htot
  have hf_mix_factor : ∀ v : Fin n → RotSpace, f_mix v = ∏ i : Fin r, f1 i (projBlocks v i) := by
    intro v; dsimp only [f_mix, f1, projBlocks, R_mv]
    simp_rw [thm7Ratio_eq]
    rw [Finset.prod_mul_distrib]
    have hpow : (∏ _i : Fin r, ((2 : ℝ) ^ d)⁻¹) = ((2 : ℝ) ^ (d * r))⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
    rw [hpow, Fintype.prod_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_comm
  have hf_sq_factor : (fun v : Fin n → RotSpace ↦ f_mix v ^ 2) =
      (fun b : Fin r → Fin n → ℝ × ℝ × (Fin d → ℝ) ↦ ∏ i : Fin r, (f1 i (b i)) ^ 2) ∘
        projBlocks := by
    funext v; simp only [Function.comp_apply, hf_mix_factor v, Finset.prod_pow]
  have h1d_int := fun i : Fin r ↦ block_mixture_sq_integral n hd (hρ0 i) (hρ1 i)
  have hprod_int : Integrable
      (fun b : Fin r → Fin n → ℝ × ℝ × (Fin d → ℝ) ↦ ∏ i : Fin r, (f1 i (b i)) ^ 2)
      (Measure.pi fun i : Fin r ↦ iidSampleLaw n (blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))) :=
    MeasureTheory.Integrable.fintype_prod fun i ↦ (h1d_int i).1
  have hf2_int : Integrable (fun v ↦ f_mix v ^ 2) Qrot_n := by
    rw [hf_sq_factor]; exact hprojBlocks_mp.integrable_comp_of_integrable hprod_int
  have hf2_val : ∫ v, f_mix v ^ 2 ∂Qrot_n =
      ∏ i : Fin r, simpleGaussianChiSqPlusOne n d (ρ i) := by
    have hf1_meas : ∀ i : Fin r, Measurable (f1 i) := fun i ↦
      measurable_const.mul (Finset.measurable_sum _ fun σ _ ↦
        Finset.measurable_prod _ fun t _ ↦
          (measurable_blockRatio d (ρ i) (hρ0 i) (hρ1 i) σ).comp (measurable_pi_apply t))
    have hprod_meas : Measurable
        (fun b : Fin r → Fin n → ℝ × ℝ × (Fin d → ℝ) ↦ ∏ i : Fin r, (f1 i (b i)) ^ 2) :=
      Finset.measurable_prod _ fun i _ ↦
        ((hf1_meas i).comp (measurable_pi_apply i)).pow_const 2
    have hmap_int : ∫ v, (∏ i : Fin r, (f1 i (projBlocks v i)) ^ 2) ∂Qrot_n =
        ∫ b, (∏ i : Fin r, (f1 i (b i)) ^ 2)
          ∂(Measure.pi fun i : Fin r ↦ iidSampleLaw n (blockRotLaw d (ρ i) (hρ0 i) (hρ1 i))) := by
      rw [← hprojBlocks_mp.map_eq]
      exact (integral_map hprojBlocks_mp.measurable.aemeasurable
        hprod_meas.aestronglyMeasurable).symm
    simp_rw [hf_mix_factor, ← Finset.prod_pow]
    rw [hmap_int,
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun (i : Fin r) (u : Fin n → ℝ × ℝ × (Fin d → ℝ)) ↦ (f1 i u) ^ 2)]
    exact Finset.prod_congr rfl fun i _ ↦ (h1d_int i).2
  have htv_sq := lemma2_tv_sq_le_chiSq Pmix_rot Qrot_n hf_mix_meas hf_mix_nonneg rfl hf2_int
  rw [hf2_val] at htv_sq
  have htv_le : dTV Pmix_rot Qrot_n ≤
      (1 / 2 : ℝ) * Real.sqrt (-1 + ∏ i : Fin r, simpleGaussianChiSqPlusOne n d (ρ i)) := by
    have h1 : dTV Pmix_rot Qrot_n ^ 2 ≤
        ((1 / 2 : ℝ) * Real.sqrt
          (-1 + ∏ i : Fin r, simpleGaussianChiSqPlusOne n d (ρ i))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [sq_nonneg (dTV Pmix_rot Qrot_n)])]
      linarith
    exact le_of_sq_le_sq h1 (by positivity)
  have : IsProbabilityMeasure (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) := by
    rw [← hQ_n_map]
    exact (Measure.isProbabilityMeasure_map_iff Φ_n.measurable.aemeasurable).2 inferInstance
  have hl1 := lemma1_power_le_size_add_tv
    (Pset := iidSampleLaw n '' marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
      (mvSimpleAltLaw dX dY dZ ρ))
    (by rintro _ ⟨P₀, hP₀, rfl⟩; exact hPnull_prob P₀ hP₀) hψ
    (by rintro _ ⟨P₀, hP₀, rfl⟩; exact hsize P₀ hP₀) hPmix_hull
    (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ))
  rw [hdTV_eq] at hl1; linarith

/-- **Theorem 7 over `mvGaussianClass` (`article.tex:1809–1816`)**: Immediate specialization of
`thm7_gaussian_multivariate_power_bound` when the test size $\le \alpha$ holds over all
(possibly singular) Gaussian nulls in `marginalMatchedNullClass (mvGaussianClass dX dY dZ) ...`. -/
theorem thm7_gaussian_multivariate_power_bound_semidef (n dX dY dZ : ℕ)
    (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    {ψ : (Fin n → MVObs dX dY dZ) → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass (mvGaussianClass dX dY dZ)
        (mvSimpleAltLaw dX dY dZ ρ),
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) ψ ≤
      α + (1 / 2 : ℝ) * Real.sqrt
        (-1 + ∏ i : Fin (min dX dY), simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)) :=
  thm7_gaussian_multivariate_power_bound n dX dY dZ hr hrZ hρ0 hρ1 hψ fun P₀ hP₀ ↦ by
    rw [mem_marginalMatchedNullClass] at hP₀
    exact hsize P₀ (mem_marginalMatchedNullClass.2
      ⟨⟨mvNonsingularGaussianClass_subset_mvGaussianClass dX dY dZ hP₀.1.1, hP₀.1.2⟩, hP₀.2⟩)

/-- **Theorem 7, Asymptotic Limit (`article.tex:1815`)**: For fixed sample size $n$, dimensions
$d_X, d_Y$ ($r = \min(d_X, d_Y) > 0$), and correlations $\rho_i \in [0, 1)$, the Theorem 7 upper
bound on power converges to the nominal size $\alpha$ as $d_Z \to \infty$. -/
theorem thm7_power_bound_tendsto_size (n dX dY : ℕ) (hr : 0 < min dX dY)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) (α : ℝ) :
    Tendsto
      (fun dZ : ℕ ↦ α + (1 / 2 : ℝ) * Real.sqrt
        (-1 + ∏ i : Fin (min dX dY), simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)))
      atTop (𝓝 α) := by
  have hdiv_top : Tendsto (fun dZ : ℕ ↦ dZ / min dX dY) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦
      ⟨b * min dX dY, fun _ hdZ ↦ (Nat.le_div_iff_mul_le hr).2 hdZ⟩
  have hprod : Tendsto (fun dZ : ℕ ↦ ∏ i : Fin (min dX dY),
      simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)) atTop (𝓝 1) := by
    simpa using (tendsto_finsetProd Finset.univ fun i _ ↦
      (tendsto_simpleGaussianChiSqPlusOne_one n (hρ0 i) (hρ1 i)).comp hdiv_top)
  have hrad : Tendsto (fun dZ : ℕ ↦ -1 + ∏ i : Fin (min dX dY),
      simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hprod
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hrad.sqrt)

/-- **Counterexample to the literal `\binom{n}{k}` typo in Theorem 7 (`article.tex:1813, 1869`)**:
At $n = 1$, $d = 2$ ($d_X = d_Y = 1, r = 1, d_Z = 2$), and $\rho_1 = 1/2 \in (0, 1)$, writing
$\binom{n}{k}$ instead of $\binom{d}{k}$ in the summand gives $\frac{2}{5} < 1$, making the
square-root radicand $-1 + \frac{2}{5} = -\frac{3}{5} < 0$, whereas the intended $\binom{d}{k}$
formula (`simpleGaussianChiSqPlusOne 1 2 (1 / 2)`) evaluates to $\frac{7}{5} > 1$ with positive
radicand $\frac{2}{5} > 0$. -/
theorem thm7_literal_binom_n_radicand_neg_counterexample :
    let n : ℕ := 1
    let d : ℕ := 2
    let ρ : ℝ := 1 / 2
    let litProd : ℝ :=
      (1 + ρ) ^ n * ∑ k ∈ Finset.range (d + 1),
        (Nat.choose n k : ℝ) / ((2 : ℝ) ^ d * (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n)
    litProd = 2 / 5 ∧ -1 + litProd = -3 / 5 ∧ -1 + litProd < 0 ∧
      simpleGaussianChiSqPlusOne n d ρ = 7 / 5 ∧
      -1 + simpleGaussianChiSqPlusOne n d ρ = 2 / 5 := by
  simp only [simpleGaussianChiSqPlusOne_eq, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num

end Papers.arxiv_2101_07108
