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

public import Papers.arxiv_2101_07108.MultivariateGaussianPowerBound

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Finite-Dimensional Gaussian Conditional Independence Reduction and Power Bound (Lemma 3)

Formalization of **Lemma 3**
(`lem:gaussian-conditional-independence-reduction-to-simple-distribution`, `article.tex:1876–1924`)
in Appendix A.1 of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in
Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), together with:

* `not_isCondIndepLaw_mvSimpleAltLaw_of_ne_zero`: any simple multivariate Gaussian law with
  $|\rho_i| < 1$ and at least one $\rho_{i_0} \neq 0$ violates conditional independence;
* `lemma3_exists_triangular_reduction` and `lemma3_reduction_to_simple_gaussian` (plus
  `lemma3_reduction_to_simple_gaussian_semidef` over `mvGaussianClass`);
* `finiteDim_gaussian_power_bound`: combined Theorem 7 + Lemma 3 minimax power bound against any
  non-singular Gaussian alternative on $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times
  \mathbb{R}^{d_Z}$;
* `lemma3_all_pos_corr_counterexample`: machine-checked counterexample to the literal $\rho_i \in
  (0, 1)$ for all $i = 1, \dots, r$ wording in Lemma 3 (`article.tex:1878`), exhibiting a
  non-singular alternative on $\mathbb{R}^2 \times \mathbb{R}^2 \times \mathbb{R}$ whose canonical
  conditional correlations are $(1/2, 0)$ and cannot be mapped from any simple alternative with
  $\rho_1, \rho_2 > 0$.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## Conditional Dependence of Nonzero Simple Gaussian Alternatives -/

private theorem posSemidef_conj {m n : Type*} [Finite m] [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (A : Matrix m n ℝ) :
    (A * S * Aᵀ).PosSemidef := by
  cases nonempty_fintype m
  have hsym : Sᵀ = S := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.1.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
      Matrix.mul_assoc]
  · have hdot : star x ⬝ᵥ ((A * S * Aᵀ) *ᵥ x) = star (Aᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ x)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec]
      congr 1; simpa using Matrix.vecMul_transpose Aᵀ x
    rw [hdot]; exact hS.2 (Aᵀ *ᵥ x)

private theorem not_isCondIndepLaw_simpleAltLaw_of_ne_zero (dZ : ℕ)
    {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0) :
    ¬ IsCondIndepLaw (simpleAltLaw dZ ρ) := by
  intro hCI_simple
  have hS_simple_psd : (simpleAltCovMatrix dZ ρ).PosSemidef := by
    let ρ1 : Fin (min 1 1) → ℝ := fun _ ↦ ρ
    have hρ1 : ∀ i, |ρ1 i| < 1 := fun _ ↦ hρ
    have hpd := (posDef_mvSimpleAltCovMatrix 1 1 dZ hρ1).posSemidef
    let sel : Fin 2 ⊕ Fin dZ → MVJointIdx 1 1 dZ :=
      Sum.elim ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0)] Sum.inr
    let P_sel : Matrix (Fin 2 ⊕ Fin dZ) (MVJointIdx 1 1 dZ) ℝ :=
      (1 : Matrix (MVJointIdx 1 1 dZ) (MVJointIdx 1 1 dZ) ℝ).submatrix sel id
    have hsub : P_sel * mvSimpleAltCovMatrix 1 1 dZ ρ1 * P_selᵀ = simpleAltCovMatrix dZ ρ := by
      have h1 : P_sel * mvSimpleAltCovMatrix 1 1 dZ ρ1 * P_selᵀ =
          (mvSimpleAltCovMatrix 1 1 dZ ρ1).submatrix sel sel := by
        ext a b; simp [P_sel, Matrix.mul_apply, Matrix.one_apply]
      rw [h1]; ext a b
      rcases a with a₂ | k₁ <;> rcases b with b₂ | k₂
      · fin_cases a₂ <;> fin_cases b₂ <;>
          simp [sel, ρ1, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
      · fin_cases a₂ <;> simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
      · fin_cases b₂ <;> simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
      · simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
    rw [← hsub]
    exact posSemidef_conj hpd P_sel
  let vPlus : ℝ≥0 := NNReal.mk (1 + ρ) (by linarith [(abs_lt.1 hρ).1])
  let vMinus : ℝ≥0 := NNReal.mk (1 - ρ) (by linarith [(abs_lt.1 hρ).2])
  let μZ0 : Measure (Fin dZ → ℝ) := Measure.pi fun _ : Fin dZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let Qrot0 : Measure (ℝ × ℝ × (Fin dZ → ℝ)) :=
    (gaussianReal 0 vPlus).prod ((gaussianReal 0 vMinus).prod μZ0)
  let Φ0 : (ℝ × ℝ × (Fin dZ → ℝ)) ≃ᵐ (ℝ × ℝ × EuclideanSpace ℝ (Fin dZ)) := blockRotEquiv dZ
  have hQrot0_map : Qrot0.map Φ0 = simpleAltLaw dZ ρ := by
    let L_Q : Matrix (Fin 2 ⊕ Fin dZ) (Fin 2 ⊕ Fin dZ) ℝ := blockAltFactor dZ ρ
    have hLQ_sq : L_Q * L_Qᵀ = simpleAltCovMatrix dZ ρ := by
      dsimp only [L_Q]; rw [blockAltFactor_eq, simpleAltCovMatrix_eq,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_one]
      congr 1
      have hdiag : Real.sqrt ((1 + ρ) / 2) * Real.sqrt ((1 + ρ) / 2) +
          Real.sqrt ((1 - ρ) / 2) * Real.sqrt ((1 - ρ) / 2) = 1 := by
        rw [Real.mul_self_sqrt (by linarith [(abs_lt.1 hρ).1]),
          Real.mul_self_sqrt (by linarith [(abs_lt.1 hρ).2])]; ring
      have hoff : Real.sqrt ((1 + ρ) / 2) * Real.sqrt ((1 + ρ) / 2) +
          -(Real.sqrt ((1 - ρ) / 2) * Real.sqrt ((1 - ρ) / 2)) = ρ := by
        rw [Real.mul_self_sqrt (by linarith [(abs_lt.1 hρ).1]),
          Real.mul_self_sqrt (by linarith [(abs_lt.1 hρ).2])]; ring
      ext a b; fin_cases a <;> fin_cases b
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
    have h1_psd : (1 : Matrix (Fin 2 ⊕ Fin dZ) (Fin 2 ⊕ Fin dZ) ℝ).PosSemidef :=
      Matrix.PosDef.one.posSemidef
    have hAlt_eq : multivariateGaussian 0 (simpleAltCovMatrix dZ ρ) =
        (multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin dZ) (Fin 2 ⊕ Fin dZ) ℝ)).map
          (fun x ↦ L_Q.toEuclideanLin x + 0) := by
      rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd L_Q 0,
        map_zero, add_zero, Matrix.mul_one, hLQ_sq]
    have hLQ_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ) ↦
        L_Q.toEuclideanLin x + 0 :=
      L_Q.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
    have htoLp_meas :
        Measurable (WithLp.toLp 2 : (Fin 2 ⊕ Fin dZ → ℝ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ)) :=
      (PiLp.continuous_toLp 2 _).measurable
    rw [simpleAltLaw_eq, hAlt_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (equivSimpleObs dZ).continuous.measurable hLQ_meas,
      Measure.map_map ((equivSimpleObs dZ).continuous.measurable.comp hLQ_meas) htoLp_meas]
    let splitPi : (Fin 2 ⊕ Fin dZ → ℝ) → ℝ × ℝ × (Fin dZ → ℝ) := fun ξ ↦
      (Real.sqrt (1 + ρ) * ξ (Sum.inl 0), Real.sqrt (1 - ρ) * ξ (Sum.inl 1),
        fun j ↦ ξ (Sum.inr j))
    have hsplit_meas : Measurable splitPi :=
      Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
        (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
          (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
    have hQrot_pi : Qrot0 =
        (Measure.pi fun _ : Fin 2 ⊕ Fin dZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map splitPi :=
      prod_gaussianReal_pi_eq_map dZ (a₁ := 1 + ρ) (a₂ := 1 - ρ)
        (by linarith [(abs_lt.1 hρ).1]) (by linarith [(abs_lt.1 hρ).2])
    rw [hQrot_pi, Measure.map_map Φ0.measurable hsplit_meas]
    congr 1; funext ξ
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h0 : (Real.sqrt (1 + ρ) * ξ (Sum.inl 0) + Real.sqrt (1 - ρ) * ξ (Sum.inl 1)) /
          Real.sqrt 2 =
          Real.sqrt ((1 + ρ) / 2) * ξ (Sum.inl 0) +
            Real.sqrt ((1 - ρ) / 2) * ξ (Sum.inl 1) := by
        rw [Real.sqrt_div (by linarith [(abs_lt.1 hρ).1]),
          Real.sqrt_div (by linarith [(abs_lt.1 hρ).2])]; ring
      simpa [Φ0, splitPi, L_Q, blockAltFactor_eq, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        dotProduct, Fin.sum_univ_two] using h0
    · have h1 : (Real.sqrt (1 + ρ) * ξ (Sum.inl 0) - Real.sqrt (1 - ρ) * ξ (Sum.inl 1)) /
          Real.sqrt 2 =
          Real.sqrt ((1 + ρ) / 2) * ξ (Sum.inl 0) +
            -Real.sqrt ((1 - ρ) / 2) * ξ (Sum.inl 1) := by
        rw [Real.sqrt_div (by linarith [(abs_lt.1 hρ).1]),
          Real.sqrt_div (by linarith [(abs_lt.1 hρ).2])]; ring
      simpa [Φ0, splitPi, L_Q, blockAltFactor_eq, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        dotProduct, Fin.sum_univ_two] using h1
    · apply WithLp.ofLp_injective; ext j
      simp [Φ0, splitPi, L_Q, blockAltFactor_eq, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  rw [← hQrot0_map] at hCI_simple
  let Xr : ℝ × ℝ × (Fin dZ → ℝ) → ℝ := fun w ↦ (w.1 + w.2.1) / Real.sqrt 2
  let Yr : ℝ × ℝ × (Fin dZ → ℝ) → ℝ := fun w ↦ (w.1 - w.2.1) / Real.sqrt 2
  let Zr : ℝ × ℝ × (Fin dZ → ℝ) → EuclideanSpace ℝ (Fin dZ) := fun w ↦ WithLp.toLp 2 w.2.2
  have hXr_eq : Prod.fst ∘ ⇑Φ0 = Xr := by funext w; simp [Φ0, Xr]
  have hYr_eq : (Prod.fst ∘ Prod.snd) ∘ ⇑Φ0 = Yr := by funext w; simp [Φ0, Yr]
  have hZr_eq : (Prod.snd ∘ Prod.snd) ∘ ⇑Φ0 = Zr := by funext w; simp [Φ0, Zr]
  have hXr_meas : Measurable Xr :=
    (measurable_fst.add (measurable_fst.comp measurable_snd)).div_const _
  have hYr_meas : Measurable Yr :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const _
  have hZr_meas : Measurable Zr :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_snd.comp measurable_snd)
  have hCI_rot : CondIndepRV Qrot0 Xr Yr Zr := by
    have h := (isCondIndepLaw_map_iff
      (measurable_fst.comp Φ0.measurable)
      ((measurable_fst.comp measurable_snd).comp Φ0.measurable)
      ((measurable_snd.comp measurable_snd).comp Φ0.measurable)).1 hCI_simple
    rwa [hXr_eq, hYr_eq, hZr_eq] at h
  have hUV_indep_Z : IndepFun (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) Zr Qrot0 := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    let ν1 : Measure (ℝ × ℝ) := (gaussianReal 0 vPlus).prod (gaussianReal 0 vMinus)
    have hmap_m : Measurable (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h1 : Qrot0 ((fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' A ∩ Zr ⁻¹' B) =
        ν1 A * μZ0 (WithLp.toLp 2 ⁻¹' B) := by
      let m₁ : Measure (ℝ × ℝ) :=
        (Qrot0.restrict (Set.univ ×ˢ (Set.univ ×ˢ (WithLp.toLp 2 ⁻¹' B)))).map
          (fun w ↦ (w.1, w.2.1))
      let m₂ : Measure (ℝ × ℝ) := (μZ0 (WithLp.toLp 2 ⁻¹' B)) • ν1
      have hm : m₁ = m₂ := by
        have : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
        have : IsFiniteMeasure m₂ := ⟨by simp [m₂]⟩
        apply Measure.ext_prod; intro A₁ A₂ hA₁ hA₂
        simp only [m₁, m₂, Measure.map_apply hmap_m (hA₁.prod hA₂),
          Measure.restrict_apply (hmap_m (hA₁.prod hA₂)), smul_apply, smul_eq_mul,
          ν1, Measure.prod_prod]
        have hpre : (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' (A₁ ×ˢ A₂) ∩
            (Set.univ ×ˢ (Set.univ ×ˢ (WithLp.toLp 2 ⁻¹' B))) =
            A₁ ×ˢ (A₂ ×ˢ (WithLp.toLp 2 ⁻¹' B)) := by
          ext ⟨u₁, u₂, z⟩; simp [and_assoc]
        dsimp only [Qrot0]
        rw [hpre, Measure.prod_prod, Measure.prod_prod]; ring
      have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m A) hm
      simp only [m₁, m₂, Measure.map_apply hmap_m hA, Measure.restrict_apply (hmap_m hA),
        smul_apply, smul_eq_mul] at hval
      have hpre : (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' A ∩
          (Set.univ ×ˢ (Set.univ ×ˢ (WithLp.toLp 2 ⁻¹' B))) =
          (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' A ∩ Zr ⁻¹' B := by
        ext ⟨u₁, u₂, z⟩; simp [Zr]
      rwa [hpre, mul_comm] at hval
    have h2 : Qrot0 ((fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' A) = ν1 A := by
      let m₁ : Measure (ℝ × ℝ) := Qrot0.map (fun w ↦ (w.1, w.2.1))
      have hm : m₁ = ν1 := by
        have : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
        apply Measure.ext_prod; intro A₁ A₂ hA₁ hA₂
        rw [Measure.map_apply hmap_m (hA₁.prod hA₂)]
        have hpre : (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) ⁻¹' (A₁ ×ˢ A₂) =
            A₁ ×ˢ (A₂ ×ˢ Set.univ) := by ext ⟨u₁, u₂, z⟩; simp
        dsimp only [Qrot0, ν1]
        rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
      have happ := congrArg (fun m : Measure (ℝ × ℝ) ↦ m A) hm
      rwa [Measure.map_apply hmap_m hA] at happ
    have h3 : Qrot0 (Zr ⁻¹' B) = μZ0 (WithLp.toLp 2 ⁻¹' B) := by
      have hpre : Zr ⁻¹' B = Set.univ ×ˢ (Set.univ ×ˢ (WithLp.toLp 2 ⁻¹' B)) := by
        ext ⟨u₁, u₂, z⟩; simp [Zr]
      dsimp only [Qrot0]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    rw [h1, h2, h3]
  have hXY_indep : IndepFun Xr Yr Qrot0 := by
    have hCI_fun := (condIndepRV_iff_condIndepFun hXr_meas hYr_meas hZr_meas).1 hCI_rot
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hAB := (condIndepFun_iff_condExp_inter_preimage_eq_mul hXr_meas hYr_meas).1
      hCI_fun A B hA hB
    have hind_A : IndepFun ((Xr ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) Zr Qrot0 := by
      have heq : ((Xr ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) =
          (fun p : ℝ × ℝ ↦ (A.indicator fun _ ↦ (1 : ℝ)) ((p.1 + p.2) / Real.sqrt 2)) ∘
            (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) := by
        ext w; by_cases hw : Xr w ∈ A <;> simp [Xr, hw]
      rw [heq]
      exact hUV_indep_Z.comp
        ((measurable_const.indicator hA).comp
          ((measurable_fst.add measurable_snd).div_const _))
        measurable_id
    have hind_B : IndepFun ((Yr ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) Zr Qrot0 := by
      have heq : ((Yr ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) =
          (fun p : ℝ × ℝ ↦ (B.indicator fun _ ↦ (1 : ℝ)) ((p.1 - p.2) / Real.sqrt 2)) ∘
            (fun w : ℝ × ℝ × (Fin dZ → ℝ) ↦ (w.1, w.2.1)) := by
        ext w; by_cases hw : Yr w ∈ B <;> simp [Yr, hw]
      rw [heq]
      exact hUV_indep_Z.comp
        ((measurable_const.indicator hB).comp
          ((measurable_fst.sub measurable_snd).div_const _))
        measurable_id
    have hce_A : (Qrot0⟦Xr ⁻¹' A | MeasurableSpace.comap Zr inferInstance⟧) =ᵐ[Qrot0]
        fun _ ↦ Qrot0.real (Xr ⁻¹' A) := by
      have h1 := condExp_indep_eq (measurable_const.indicator (hXr_meas hA)).comap_le
        hZr_meas.comap_le
        (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)) hind_A
      simpa [integral_indicator_const, hXr_meas hA] using h1
    have hce_B : (Qrot0⟦Yr ⁻¹' B | MeasurableSpace.comap Zr inferInstance⟧) =ᵐ[Qrot0]
        fun _ ↦ Qrot0.real (Yr ⁻¹' B) := by
      have h1 := condExp_indep_eq (measurable_const.indicator (hYr_meas hB)).comap_le
        hZr_meas.comap_le
        (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)) hind_B
      simpa [integral_indicator_const, hYr_meas hB] using h1
    have hce_AB : (Qrot0⟦Xr ⁻¹' A ∩ Yr ⁻¹' B | MeasurableSpace.comap Zr inferInstance⟧) =ᵐ[Qrot0]
        fun _ ↦ Qrot0.real (Xr ⁻¹' A) * Qrot0.real (Yr ⁻¹' B) := by
      filter_upwards [hAB, hce_A, hce_B] with w h1 h2 h3
      rw [h1, h2, h3]
    have hint := integral_congr_ae hce_AB
    rw [integral_condExp hZr_meas.comap_le,
      integral_indicator_const _ ((hXr_meas hA).inter (hYr_meas hB)), smul_eq_mul, mul_one,
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hint
    have hint' := congrArg ENNReal.ofReal hint
    rwa [Measure.real, Measure.real, Measure.real,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top Qrot0 _),
      ENNReal.ofReal_toReal (measure_ne_top Qrot0 _),
      ENNReal.ofReal_toReal (measure_ne_top Qrot0 _)] at hint'
  have hXr_law : Qrot0.map Xr = gaussianReal 0 1 := by
    have h1 : Qrot0.map Xr = (simpleAltLaw dZ ρ).map Prod.fst := by
      rw [← hQrot0_map, Measure.map_map measurable_fst Φ0.measurable, hXr_eq]
    rw [h1, simpleAltLaw_eq,
      Measure.map_map measurable_fst (equivSimpleObs dZ).continuous.measurable]
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ))) hS_simple_psd (i := Sum.inl 0)
    have heq : (Prod.fst ∘ equivSimpleObs dZ) =
        fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ) ↦ x (Sum.inl 0) := by funext x; simp
    have hdiag : (simpleAltCovMatrix dZ ρ (Sum.inl 0) (Sum.inl 0)).toNNReal = 1 := by
      simp [simpleAltCovMatrix_eq]
    rw [heq, hmp.map_eq, hdiag]; rfl
  have hYr_law : Qrot0.map Yr = gaussianReal 0 1 := by
    have h1 : Qrot0.map Yr = (simpleAltLaw dZ ρ).map (Prod.fst ∘ Prod.snd) := by
      rw [← hQrot0_map, Measure.map_map (measurable_fst.comp measurable_snd) Φ0.measurable, hYr_eq]
    rw [h1, simpleAltLaw_eq,
      Measure.map_map (measurable_fst.comp measurable_snd)
        (equivSimpleObs dZ).continuous.measurable]
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ))) hS_simple_psd (i := Sum.inl 1)
    have heq : ((Prod.fst ∘ Prod.snd) ∘ equivSimpleObs dZ) =
        fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ) ↦ x (Sum.inl 1) := by funext x; simp
    have hdiag : (simpleAltCovMatrix dZ ρ (Sum.inl 1) (Sum.inl 1)).toNNReal = 1 := by
      simp [simpleAltCovMatrix_eq]
    rw [heq, hmp.map_eq, hdiag]; rfl
  have hU1_law : Qrot0.map Prod.fst = gaussianReal 0 vPlus := by
    dsimp only [Qrot0]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsum_law1 : Qrot0.map (Xr + Yr) = gaussianReal (0 + 0) (1 + 1) :=
    ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hXY_indep
      ⟨hXr_meas.aemeasurable, hXr_law⟩ ⟨hYr_meas.aemeasurable, hYr_law⟩
  have hsum_eq : (Xr + Yr) = fun w ↦ Real.sqrt 2 * w.1 := by
    funext w; dsimp only [Pi.add_apply, Xr, Yr]
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp [h2ne]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hsum_law2 : Qrot0.map (fun w ↦ Real.sqrt 2 * w.1) =
      gaussianReal (Real.sqrt 2 * 0) (NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * vPlus) :=
    (ProbabilityTheory.gaussianReal_const_mul
      ⟨measurable_fst.aemeasurable, hU1_law⟩ (Real.sqrt 2)).map_eq
  rw [hsum_eq, hsum_law2, ProbabilityTheory.gaussianReal_ext_iff] at hsum_law1
  have hvar_eq : ((NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * vPlus : ℝ≥0) : ℝ) =
      ((1 + 1 : ℝ≥0) : ℝ) := congrArg NNReal.toReal hsum_law1.2
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add, NNReal.coe_one,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hvar_eq
  change 2 * (1 + ρ) = 1 + 1 at hvar_eq
  exact hρ_ne (by linarith)

/-- Whenever $|\rho_j| < 1$ for all $j$ and some $\rho_{i_0} \neq 0$, `mvSimpleAltLaw dX dY dZ ρ`
does not satisfy `IsCondIndepLaw` (and thus lies in `altClass`). -/
theorem not_isCondIndepLaw_mvSimpleAltLaw_of_ne_zero (dX dY dZ : ℕ)
    {ρ : Fin (min dX dY) → ℝ} (hρ : ∀ i, |ρ i| < 1)
    {i₀ : Fin (min dX dY)} (hi₀ : ρ i₀ ≠ 0) :
    ¬ IsCondIndepLaw (mvSimpleAltLaw dX dY dZ ρ) := by
  intro hCI
  rw [mvSimpleAltLaw_eq] at hCI
  let iX : Fin dX := ⟨i₀.1, (Nat.lt_min.1 i₀.2).1⟩
  let iY : Fin dY := ⟨i₀.1, (Nat.lt_min.1 i₀.2).2⟩
  let Qmv := multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY dZ ρ)
  have hS_psd : (mvSimpleAltCovMatrix dX dY dZ ρ).PosSemidef :=
    (posDef_mvSimpleAltCovMatrix dX dY dZ hρ).posSemidef
  have hX_meas : Measurable (fun v : EuclideanSpace ℝ (MVJointIdx dX dY dZ) ↦
      (equivMVObs dX dY dZ v).1) :=
    measurable_fst.comp (equivMVObs dX dY dZ).continuous.measurable
  have hY_meas : Measurable (fun v : EuclideanSpace ℝ (MVJointIdx dX dY dZ) ↦
      (equivMVObs dX dY dZ v).2.1) :=
    (measurable_fst.comp measurable_snd).comp (equivMVObs dX dY dZ).continuous.measurable
  have hZ_meas : Measurable (fun v : EuclideanSpace ℝ (MVJointIdx dX dY dZ) ↦
      (equivMVObs dX dY dZ v).2.2) :=
    (measurable_snd.comp measurable_snd).comp (equivMVObs dX dY dZ).continuous.measurable
  have hCI_mv : CondIndepRV Qmv
      (fun v ↦ (equivMVObs dX dY dZ v).1)
      (fun v ↦ (equivMVObs dX dY dZ v).2.1)
      (fun v ↦ (equivMVObs dX dY dZ v).2.2) :=
    (isCondIndepLaw_map_iff hX_meas hY_meas hZ_meas).1 hCI
  let sel : Fin 2 ⊕ Fin dZ → MVJointIdx dX dY dZ :=
    Sum.elim ![Sum.inl (Sum.inl iX), Sum.inl (Sum.inr iY)] Sum.inr
  have hsub_cov : (mvSimpleAltCovMatrix dX dY dZ ρ).submatrix sel sel =
      simpleAltCovMatrix dZ (ρ i₀) := by
    ext a b
    rcases a with a₂ | k₁ <;> rcases b with b₂ | k₂
    · fin_cases a₂ <;> fin_cases b₂ <;>
        simp [sel, iX, iY, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
    · fin_cases a₂ <;> simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
    · fin_cases b₂ <;> simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
    · simp [sel, mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
  have hmap_sub := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) hS_psd sel
  have h0_sub : (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) (sel k)) =
      (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ)) := by
    apply WithLp.ofLp_injective; ext; rfl
  rw [h0_sub, hsub_cov] at hmap_sub
  have hmap_simple :
      Qmv.map (fun v ↦ ((equivMVObs dX dY dZ v).1 iX, (equivMVObs dX dY dZ v).2.1 iY,
        (equivMVObs dX dY dZ v).2.2)) = simpleAltLaw dZ (ρ i₀) := by
    let fsel : EuclideanSpace ℝ (MVJointIdx dX dY dZ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin dZ) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ x (sel k)
    have hfsel : Measurable fsel :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun k ↦ (PiLp.continuous_apply 2 _ (sel k)).measurable)
    change Qmv.map _ = simpleAltLaw dZ (ρ i₀)
    rw [simpleAltLaw_eq, ← hmap_sub]
    change Qmv.map _ = (Qmv.map fsel).map (equivSimpleObs dZ)
    rw [Measure.map_map (equivSimpleObs dZ).continuous.measurable hfsel]
    congr 1; funext v; simp [fsel, sel]
  have hCI_simple : IsCondIndepLaw (simpleAltLaw dZ (ρ i₀)) := by
    rw [← hmap_simple]
    have h1 := condIndepRV_prod_self_comp hX_meas hY_meas hZ_meas hCI_mv
      (φX := fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dZ) ↦ p.1 iX)
      (φY := fun p : EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ) ↦ p.1 iY)
      ((PiLp.continuous_apply 2 (fun _ : Fin dX ↦ ℝ) iX).measurable.comp measurable_fst)
      ((PiLp.continuous_apply 2 (fun _ : Fin dY ↦ ℝ) iY).measurable.comp measurable_fst)
      (MeasurableEquiv.refl _)
    exact (isCondIndepLaw_map_iff
      ((PiLp.continuous_apply 2 (fun _ : Fin dX ↦ ℝ) iX).measurable.comp hX_meas)
      ((PiLp.continuous_apply 2 (fun _ : Fin dY ↦ ℝ) iY).measurable.comp hY_meas)
      hZ_meas).2 h1
  exact not_isCondIndepLaw_simpleAltLaw_of_ne_zero dZ (hρ i₀) hi₀ hCI_simple

/-! ## Positive-Definite Matrix & Block-Triangular Affine Reduction Helpers -/

private theorem posDef_toBlocks₁₁ {m n : Type*} [Finite m] [Finite n]
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosDef) :
    M.toBlocks₁₁.PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j
    have hsym : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1.eq]
    simpa [Matrix.toBlocks₁₁] using congrFun (congrFun hsym (Sum.inl i)) (Sum.inl j)
  · have hne : (Sum.elim x (0 : n → ℝ) : m ⊕ n → ℝ) ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos := hM.2 hne
    simp only [star_trivial] at hpos ⊢
    have hdot : dotProduct (Sum.elim x (0 : n → ℝ)) (M *ᵥ Sum.elim x (0 : n → ℝ)) =
        dotProduct x (M.toBlocks₁₁ *ᵥ x) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rwa [← hdot]

private theorem posDef_toBlocks₂₂ {m n : Type*} [Finite m] [Finite n]
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosDef) :
    M.toBlocks₂₂.PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun {y} hy ↦ ?_⟩
  · ext i j
    have hsym : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1.eq]
    simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hsym (Sum.inr i)) (Sum.inr j)
  · have hne : (Sum.elim (0 : m → ℝ) y : m ⊕ n → ℝ) ≠ 0 := fun h0 ↦
      hy (funext fun j ↦ congrFun h0 (Sum.inr j))
    have hpos := hM.2 hne
    simp only [star_trivial] at hpos ⊢
    have hdot : dotProduct (Sum.elim (0 : m → ℝ) y) (M *ᵥ Sum.elim (0 : m → ℝ) y) =
        dotProduct y (M.toBlocks₂₂ *ᵥ y) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rwa [← hdot]

private theorem posDef_conj_of_isUnit_det {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) {E : Matrix m m ℝ} (hE : IsUnit E.det) :
    (E * M * Eᵀ).PosDef := by
  have hsymM : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymM,
      Matrix.mul_assoc]
  · have hEt_det : IsUnit Eᵀ.det := by rwa [Matrix.det_transpose]
    have hne : Eᵀ *ᵥ x ≠ 0 := by
      intro h0
      have h1 : Eᵀ⁻¹ *ᵥ (Eᵀ *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEt_det, Matrix.one_mulVec] at h1
      exact hx h1
    have hpos := hM.2 hne
    simp only [star_trivial] at hpos ⊢
    have hdot : dotProduct x ((E * M * Eᵀ) *ᵥ x) = dotProduct (Eᵀ *ᵥ x) (M *ᵥ (Eᵀ *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec]
      congr 1; simpa using Matrix.vecMul_transpose Eᵀ x
    rwa [hdot]

private theorem schurComplement_posDef {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosDef) :
    (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁).PosDef := by
  cases nonempty_fintype m
  classical
  have hD : M.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hM
  have hD_unit : IsUnit M.toBlocks₂₂.det := isUnit_iff_ne_zero.2 hD.det_pos.ne'
  have hsymM : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1.eq]
  have hsymD : M.toBlocks₂₂ᵀ = M.toBlocks₂₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hD.1.eq]
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    ext i j
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      congrFun (congrFun hsymM (Sum.inl j)) (Sum.inr i)
  let E : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    Matrix.fromBlocks 1 (-(M.toBlocks₁₂ * M.toBlocks₂₂⁻¹)) 0 1
  have hE_det : IsUnit E.det := by
    dsimp only [E]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hEME : E * M * Eᵀ =
      Matrix.fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁)
        0 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    dsimp only [E]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hDinv_t : (M.toBlocks₂₂⁻¹)ᵀ = M.toBlocks₂₂⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsymD]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_mul, hDinv_t, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · rw [Matrix.mul_assoc M.toBlocks₁₂ M.toBlocks₂₂⁻¹ M.toBlocks₂₂,
        Matrix.nonsing_inv_mul _ hD_unit, Matrix.mul_one, add_neg_cancel, Matrix.zero_mul,
        neg_zero, add_zero, sub_eq_add_neg]
    · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD_unit, Matrix.mul_one, add_neg_cancel]
    · rw [h21, ← Matrix.mul_assoc M.toBlocks₂₂, Matrix.mul_nonsing_inv _ hD_unit,
        Matrix.one_mul, add_neg_cancel]
  have hpd := posDef_toBlocks₁₁ (posDef_conj_of_isUnit_det hM hE_det)
  rwa [hEME, Matrix.toBlocks_fromBlocks₁₁] at hpd

/-- Block-triangular linear factor $A = \begin{pmatrix} D & M \\ 0 & B \end{pmatrix}$ with
$D = \begin{pmatrix} D_X & 0 \\ 0 & D_Y \end{pmatrix}$ in the reduction of Lemma 3
(`article.tex:1883–1888`). -/
def mvTriangularMatrix {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ) :
    Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks DX 0 0 DY) M 0 B

@[simp]
theorem mvTriangularMatrix_eq {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ) :
    mvTriangularMatrix DX DY M B =
      Matrix.fromBlocks (Matrix.fromBlocks DX 0 0 DY) M 0 B := by
  rfl

/-- Block-triangular affine transformation $f(v) = A v + \mu$ on `MVObs dX dY dZ`
(`article.tex:1881–1888`). -/
noncomputable def mvTriangularAffineMap {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
    (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) (p : MVObs dX dY dZ) : MVObs dX dY dZ :=
  equivMVObs dX dY dZ
    ((mvTriangularMatrix DX DY M B).toEuclideanLin ((equivMVObs dX dY dZ).symm p) + μ)

@[simp]
theorem mvTriangularAffineMap_apply {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
    (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) (p : MVObs dX dY dZ) :
    mvTriangularAffineMap DX DY M B μ p =
      equivMVObs dX dY dZ
        ((mvTriangularMatrix DX DY M B).toEuclideanLin ((equivMVObs dX dY dZ).symm p) + μ) := by
  rfl

theorem measurable_mvTriangularAffineMap {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
    (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) :
    Measurable (mvTriangularAffineMap DX DY M B μ) := by
  unfold mvTriangularAffineMap
  exact (equivMVObs dX dY dZ).continuous.measurable.comp
    (((mvTriangularMatrix DX DY M B).toEuclideanLin.toContinuousLinearMap.continuous.comp
      (equivMVObs dX dY dZ).symm.continuous).measurable.add measurable_const)

/-- When $B$ is invertible, `mvTriangularAffineMap DX DY M B μ` preserves `IsCondIndepLaw` on any
probability measure on `MVObs dX dY dZ` (`article.tex:1890–1904`). -/
theorem isCondIndepLaw_map_mvTriangularAffineMap {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) {B : Matrix (Fin dZ) (Fin dZ) ℝ}
    (hB : IsUnit B.det) (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
    {P : Measure (MVObs dX dY dZ)} [IsProbabilityMeasure P] (hCI : IsCondIndepLaw P) :
    IsCondIndepLaw (P.map (mvTriangularAffineMap DX DY M B μ)) := by
  let MX : Matrix (Fin dX) (Fin dZ) ℝ := Matrix.of fun i k ↦ M (Sum.inl i) k
  let MY : Matrix (Fin dY) (Fin dZ) ℝ := Matrix.of fun j k ↦ M (Sum.inr j) k
  let μX : EuclideanSpace ℝ (Fin dX) := (equivMVObs dX dY dZ μ).1
  let μY : EuclideanSpace ℝ (Fin dY) := (equivMVObs dX dY dZ μ).2.1
  let μZ : EuclideanSpace ℝ (Fin dZ) := (equivMVObs dX dY dZ μ).2.2
  let φX : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dZ) →
      EuclideanSpace ℝ (Fin dX) :=
    fun q ↦ DX.toEuclideanLin q.1 + MX.toEuclideanLin q.2 + μX
  let φY : EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ) →
      EuclideanSpace ℝ (Fin dY) :=
    fun q ↦ DY.toEuclideanLin q.1 + MY.toEuclideanLin q.2 + μY
  let eZ : EuclideanSpace ℝ (Fin dZ) ≃ᵐ EuclideanSpace ℝ (Fin dZ) :=
    { toFun := fun z ↦ B.toEuclideanLin z + μZ
      invFun := fun z' ↦ (B⁻¹).toEuclideanLin (z' - μZ)
      left_inv := fun z ↦ by
        have h1 : (B⁻¹).toEuclideanLin (B.toEuclideanLin z) = z := by
          apply WithLp.ofLp_injective
          change B⁻¹ *ᵥ (B *ᵥ WithLp.ofLp z) = WithLp.ofLp z
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
        simp [h1]
      right_inv := fun z' ↦ by
        have h1 : B.toEuclideanLin ((B⁻¹).toEuclideanLin (z' - μZ)) = z' - μZ := by
          apply WithLp.ofLp_injective
          change B *ᵥ (B⁻¹ *ᵥ WithLp.ofLp (z' - μZ)) = WithLp.ofLp (z' - μZ)
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
        dsimp only; rw [h1, sub_add_cancel]
      measurable_toFun :=
        B.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
      measurable_invFun :=
        (B⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (measurable_id.sub measurable_const) }
  have hφX_meas : Measurable φX :=
    ((DX.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add
      (MX.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)).measurable.add
      measurable_const
  have hφY_meas : Measurable φY :=
    ((DY.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add
      (MY.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)).measurable.add
      measurable_const
  have hfun_eq : mvTriangularAffineMap DX DY M B μ =
      fun p : MVObs dX dY dZ ↦ (φX (p.1, p.2.2), φY (p.2.1, p.2.2), eZ p.2.2) := by
    funext ⟨x, y, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply WithLp.ofLp_injective; ext idx)
    · simp [φX, MX, μX, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    · simp [φY, MY, μY, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    · simp [eZ, μZ, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  rw [hfun_eq]
  exact isCondIndepLaw_map_triangular hCI hφX_meas hφY_meas eZ

theorem map_multivariateGaussian_mvTriangularAffineMap {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
    (μ m : EuclideanSpace ℝ (MVJointIdx dX dY dZ))
    {S : Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ} (hS : S.PosSemidef) :
    ((multivariateGaussian m S).map (equivMVObs dX dY dZ)).map
        (mvTriangularAffineMap DX DY M B μ) =
      (multivariateGaussian ((mvTriangularMatrix DX DY M B).toEuclideanLin m + μ)
        (mvTriangularMatrix DX DY M B * S * (mvTriangularMatrix DX DY M B)ᵀ)).map
        (equivMVObs dX dY dZ) := by
  let A := mvTriangularMatrix DX DY M B
  have hf_meas := measurable_mvTriangularAffineMap DX DY M B μ
  have haff_meas : Measurable fun x : EuclideanSpace ℝ (MVJointIdx dX dY dZ) ↦
      A.toEuclideanLin x + μ :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  rw [Measure.map_map hf_meas (equivMVObs dX dY dZ).continuous.measurable,
    ← TauCeti.Probability.map_affine_multivariateGaussian m hS A μ,
    Measure.map_map (equivMVObs dX dY dZ).continuous.measurable haff_meas]
  congr 1; funext v
  simp only [Function.comp_apply, mvTriangularAffineMap_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem map_snd_snd_mvTriangularAffineMap {dX dY dZ : ℕ}
    (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
    (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
    (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) (P : Measure (MVObs dX dY dZ)) :
    (P.map (mvTriangularAffineMap DX DY M B μ)).map (fun p ↦ p.2.2) =
      (P.map (fun p ↦ p.2.2)).map
        (fun z ↦ B.toEuclideanLin z + (equivMVObs dX dY dZ μ).2.2) := by
  have hpZ : Measurable (fun p : MVObs dX dY dZ ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hfZ : Measurable fun z : EuclideanSpace ℝ (Fin dZ) ↦
      B.toEuclideanLin z + (equivMVObs dX dY dZ μ).2.2 :=
    B.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  rw [Measure.map_map hpZ (measurable_mvTriangularAffineMap DX DY M B μ),
    Measure.map_map hfZ hpZ]
  congr 1; funext ⟨x, y, z⟩
  apply WithLp.ofLp_injective; ext k
  simp [Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]

/-! ## Lemma 3: Reduction to Simple Multivariate Gaussian Alternative -/

/-- **Algebraic Core of Lemma 3 (`article.tex:1881–1924`)**: Every non-singular Gaussian
alternative $Q_0 \in \mathrm{altClass}\;(\mathrm{mvNonsingularGaussianClass}\;d_X\;d_Y\;d_Z)$ is
the pushforward of a canonical simple multivariate Gaussian alternative
`mvSimpleAltLaw dX dY dZ ρ` with ordered conditional canonical correlations
$\rho_i \in [0, 1)$ and $\exists i, \rho_i > 0$ along an invertible block-triangular affine
transformation `mvTriangularAffineMap DX DY M B μ`, which simultaneously maps
`marginalMatchedNullClass` of `mvSimpleAltLaw dX dY dZ ρ` into `marginalMatchedNullClass` of
$Q_0$ for both `mvNonsingularGaussianClass` and `mvGaussianClass`. -/
theorem lemma3_exists_triangular_reduction {dX dY dZ : ℕ}
    {Q₀ : Measure (MVObs dX dY dZ)}
    (hQ₀ : Q₀ ∈ altClass (mvNonsingularGaussianClass dX dY dZ)) :
    ∃ (ρ : Fin (min dX dY) → ℝ)
      (DX : Matrix (Fin dX) (Fin dX) ℝ) (DY : Matrix (Fin dY) (Fin dY) ℝ)
      (M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ) (B : Matrix (Fin dZ) (Fin dZ) ℝ)
      (μ : EuclideanSpace ℝ (MVJointIdx dX dY dZ)),
      (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1) ∧ Antitone ρ ∧ (∃ i, 0 < ρ i) ∧
      IsUnit DX.det ∧ IsUnit DY.det ∧ IsUnit B.det ∧
      (mvSimpleAltLaw dX dY dZ ρ).map (mvTriangularAffineMap DX DY M B μ) = Q₀ ∧
      (∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
          (mvSimpleAltLaw dX dY dZ ρ),
        P₀.map (mvTriangularAffineMap DX DY M B μ) ∈
          marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ) Q₀) ∧
      (∀ P₀ ∈ marginalMatchedNullClass (mvGaussianClass dX dY dZ)
          (mvSimpleAltLaw dX dY dZ ρ),
        P₀.map (mvTriangularAffineMap DX DY M B μ) ∈
          marginalMatchedNullClass (mvGaussianClass dX dY dZ) Q₀) := by
  rw [mem_altClass, mem_mvNonsingularGaussianClass] at hQ₀
  rcases hQ₀ with ⟨⟨μ, S_Q, hS_Q, hQ₀_eq⟩, hQ₀_not_ci⟩
  have hsymS : S_Qᵀ = S_Q := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_Q.1.eq]
  have hS21 : S_Q.toBlocks₂₁ = S_Q.toBlocks₁₂ᵀ := by
    ext k s
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      congrFun (congrFun hsymS (Sum.inl s)) (Sum.inr k)
  let S_cond : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ :=
    S_Q.toBlocks₁₁ - S_Q.toBlocks₁₂ * S_Q.toBlocks₂₂⁻¹ * S_Q.toBlocks₂₁
  have hS_cond : S_cond.PosDef := schurComplement_posDef hS_Q
  have hsym_cond : S_condᵀ = S_cond := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_cond.1.eq]
  have hcond21 : S_cond.toBlocks₂₁ = S_cond.toBlocks₁₂ᵀ := by
    ext j i
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      congrFun (congrFun hsym_cond (Sum.inl i)) (Sum.inr j)
  have hS_Z : S_Q.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hS_Q
  have hS_XZ : S_cond.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hS_cond
  have hS_YZ : S_cond.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hS_cond
  obtain ⟨CX, hCX⟩ := hS_XZ.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨CY, hCY⟩ := hS_YZ.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨CZ, hCZ⟩ := hS_Z.exists_generalLinearGroup_mul_transpose_eq
  let SX : Matrix (Fin dX) (Fin dX) ℝ := CX
  let SY : Matrix (Fin dY) (Fin dY) ℝ := CY
  let SZ : Matrix (Fin dZ) (Fin dZ) ℝ := CZ
  have hSX_det : IsUnit SX.det := (Matrix.isUnit_iff_isUnit_det SX).1 CX.isUnit
  have hSY_det : IsUnit SY.det := (Matrix.isUnit_iff_isUnit_det SY).1 CY.isUnit
  have hSZ_det : IsUnit SZ.det := (Matrix.isUnit_iff_isUnit_det SZ).1 CZ.isUnit
  have hSXinv_det : IsUnit SX⁻¹.det :=
    isUnit_iff_exists_inv.2 ⟨SX.det,
      by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hSX_det, Matrix.det_one]⟩
  have hSYinv_det : IsUnit SY⁻¹.det :=
    isUnit_iff_exists_inv.2 ⟨SY.det,
      by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hSY_det, Matrix.det_one]⟩
  let K : Matrix (Fin dX) (Fin dY) ℝ := SX⁻¹ * S_cond.toBlocks₁₂ * (SY⁻¹)ᵀ
  obtain ⟨D, hDU, hDV, hDs0, hDs_anti, hK⟩ := Matrix.exists_fullSVD K
  have hU_mul : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin dX) ℝ).1 hDU
  have hU_tmul : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin dX) ℝ).1 hDU
  have hV_mul : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin dY) ℝ).1 hDV
  have hV_tmul : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin dY) ℝ).1 hDV
  have hDU_det : IsUnit D.U.det :=
    isUnit_iff_exists_inv.2 ⟨D.Uᵀ.det, by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]⟩
  have hDV_det : IsUnit D.V.det :=
    isUnit_iff_exists_inv.2 ⟨D.Vᵀ.det, by rw [← Matrix.det_mul, hV_mul, Matrix.det_one]⟩
  have hDs1 : ∀ i : Fin (min dX dY), D.s i < 1 := by
    intro i
    let W : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ :=
      Matrix.fromBlocks (D.Uᵀ * SX⁻¹) 0 0 (D.Vᵀ * SY⁻¹)
    have hW_det : IsUnit W.det := by
      dsimp only [W]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, Matrix.det_transpose]
      exact (hDU_det.mul hSXinv_det).mul (hDV_det.mul hSYinv_det)
    have hW_conj : W * S_cond * Wᵀ = Matrix.fromBlocks 1 D.sigmaMatrix D.sigmaMatrixᵀ 1 := by
      have h1 : (D.Uᵀ * SX⁻¹) * S_cond.toBlocks₁₁ * (D.Uᵀ * SX⁻¹)ᵀ = 1 := by
        rw [← hCX, Matrix.transpose_mul]
        calc (D.Uᵀ * SX⁻¹) * (SX * SXᵀ) * ((SX⁻¹)ᵀ * D.U)
            = D.Uᵀ * (SX⁻¹ * SX) * (SXᵀ * (SX⁻¹)ᵀ) * D.U := by simp only [Matrix.mul_assoc]
          _ = D.Uᵀ * 1 * 1 * D.U := by
              rw [Matrix.nonsing_inv_mul _ hSX_det, ← Matrix.transpose_mul,
                Matrix.nonsing_inv_mul _ hSX_det, Matrix.transpose_one]
          _ = 1 := by rw [Matrix.mul_one, Matrix.mul_one, hU_tmul]
      have h2 : (D.Vᵀ * SY⁻¹) * S_cond.toBlocks₂₂ * (D.Vᵀ * SY⁻¹)ᵀ = 1 := by
        rw [← hCY, Matrix.transpose_mul]
        calc (D.Vᵀ * SY⁻¹) * (SY * SYᵀ) * ((SY⁻¹)ᵀ * D.V)
            = D.Vᵀ * (SY⁻¹ * SY) * (SYᵀ * (SY⁻¹)ᵀ) * D.V := by simp only [Matrix.mul_assoc]
          _ = D.Vᵀ * 1 * 1 * D.V := by
              rw [Matrix.nonsing_inv_mul _ hSY_det, ← Matrix.transpose_mul,
                Matrix.nonsing_inv_mul _ hSY_det, Matrix.transpose_one]
          _ = 1 := by rw [Matrix.mul_one, Matrix.mul_one, hV_tmul]
      have h12 : (D.Uᵀ * SX⁻¹) * S_cond.toBlocks₁₂ * (D.Vᵀ * SY⁻¹)ᵀ = D.sigmaMatrix := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hk : (D.Uᵀ * SX⁻¹) * S_cond.toBlocks₁₂ * ((SY⁻¹)ᵀ * D.V) = D.Uᵀ * K * D.V := by
          simp only [K, Matrix.mul_assoc]
        rw [hk, hK, Matrix.FullSVD.eval_def]
        calc D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
            = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
          _ = D.sigmaMatrix := by rw [hU_tmul, hV_tmul, Matrix.one_mul, Matrix.mul_one]
      have h21' : (D.Vᵀ * SY⁻¹) * S_cond.toBlocks₂₁ * (D.Uᵀ * SX⁻¹)ᵀ = D.sigmaMatrixᵀ := by
        rw [hcond21, ← h12]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks S_cond]
      dsimp only [W]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [h1, h2, h12, h21']
    have hpd_std : (Matrix.fromBlocks (1 : Matrix (Fin dX) (Fin dX) ℝ)
        D.sigmaMatrix D.sigmaMatrixᵀ (1 : Matrix (Fin dY) (Fin dY) ℝ)).PosDef := by
      rw [← hW_conj]
      exact posDef_conj_of_isUnit_det hS_cond hW_det
    let iX : Fin dX := ⟨i.1, (Nat.lt_min.1 i.2).1⟩
    let iY : Fin dY := ⟨i.1, (Nat.lt_min.1 i.2).2⟩
    let w : Fin dX ⊕ Fin dY → ℝ := Sum.elim (Pi.single iX 1) (-Pi.single iY 1)
    have hw_ne : w ≠ 0 := by
      intro h0
      have : w (Sum.inl iX) = 0 := congrFun h0 (Sum.inl iX)
      simp [w] at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hpd_std).2 hw_ne
    simp only [star_trivial] at hpos
    have hval : dotProduct w
        ((Matrix.fromBlocks (1 : Matrix (Fin dX) (Fin dX) ℝ)
          D.sigmaMatrix D.sigmaMatrixᵀ (1 : Matrix (Fin dY) (Fin dY) ℝ)) *ᵥ w) =
        2 * (1 - D.s i) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec, dotProduct,
        Fintype.sum_sum_type, Pi.add_apply, Pi.neg_apply]
      rw [Finset.sum_eq_single iX, Finset.sum_eq_single iY]
      · have hmv1 : (D.sigmaMatrix *ᵥ -Pi.single iY 1) iX = -D.s i := by
          simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
          rw [Finset.sum_eq_single iY]
          · simp [Matrix.FullSVD.sigmaMatrix_apply, iX, iY]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmv2 : (D.sigmaMatrixᵀ *ᵥ Pi.single iX 1) iY = D.s i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single iX]
          · simp [Matrix.FullSVD.sigmaMatrix_apply, iX, iY]
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hval_s : 1 + -D.s i + -(D.s i + -1) = 2 * (1 - D.s i) := by ring
        simpa [hmv1, hmv2] using hval_s
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at hpos
    linarith
  let DX : Matrix (Fin dX) (Fin dX) ℝ := SX * D.U
  let DY : Matrix (Fin dY) (Fin dY) ℝ := SY * D.V
  let B : Matrix (Fin dZ) (Fin dZ) ℝ := SZ
  let M : Matrix (Fin dX ⊕ Fin dY) (Fin dZ) ℝ := S_Q.toBlocks₁₂ * (SZ⁻¹)ᵀ
  have hDX_det : IsUnit DX.det := by
    dsimp only [DX]; rw [Matrix.det_mul]; exact hSX_det.mul hDU_det
  have hDY_det : IsUnit DY.det := by
    dsimp only [DY]; rw [Matrix.det_mul]; exact hSY_det.mul hDV_det
  have hA_cov : mvTriangularMatrix DX DY M B * mvSimpleAltCovMatrix dX dY dZ D.s *
      (mvTriangularMatrix DX DY M B)ᵀ = S_Q := by
    let D_XY : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ := Matrix.fromBlocks DX 0 0 DY
    have hD_XY_cov : D_XY *
        Matrix.fromBlocks 1 (rectDiagMatrix dX dY D.s) (rectDiagMatrix dX dY D.s)ᵀ 1 * D_XYᵀ =
        S_cond := by
      rw [← fullSVD_sigmaMatrix_eq_rectDiagMatrix D]
      dsimp only [D_XY]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        add_zero, zero_add]
      have h11 : DX * DXᵀ = S_cond.toBlocks₁₁ := by
        dsimp only [DX]
        calc (SX * D.U) * (SX * D.U)ᵀ = SX * (D.U * D.Uᵀ) * SXᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = S_cond.toBlocks₁₁ := by rw [hU_mul, Matrix.mul_one, hCX]
      have h22 : DY * DYᵀ = S_cond.toBlocks₂₂ := by
        dsimp only [DY]
        calc (SY * D.V) * (SY * D.V)ᵀ = SY * (D.V * D.Vᵀ) * SYᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = S_cond.toBlocks₂₂ := by rw [hV_mul, Matrix.mul_one, hCY]
      have h12 : DX * D.sigmaMatrix * DYᵀ = S_cond.toBlocks₁₂ := by
        dsimp only [DX, DY]
        rw [Matrix.transpose_mul]
        have hev : (SX * D.U) * D.sigmaMatrix * (D.Vᵀ * SYᵀ) =
            SX * (D.U * D.sigmaMatrix * D.Vᵀ) * SYᵀ := by simp only [Matrix.mul_assoc]
        rw [hev, ← Matrix.FullSVD.eval_def, ← hK]
        calc SX * (SX⁻¹ * S_cond.toBlocks₁₂ * (SY⁻¹)ᵀ) * SYᵀ
            = (SX * SX⁻¹) * S_cond.toBlocks₁₂ * ((SY⁻¹)ᵀ * SYᵀ) := by simp only [Matrix.mul_assoc]
          _ = S_cond.toBlocks₁₂ := by
              rw [Matrix.mul_nonsing_inv _ hSX_det, ← Matrix.transpose_mul,
                Matrix.mul_nonsing_inv _ hSY_det, Matrix.transpose_one, Matrix.one_mul,
                Matrix.mul_one]
      have h21' : DY * D.sigmaMatrixᵀ * DXᵀ = S_cond.toBlocks₂₁ := by
        rw [hcond21, ← h12]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h11, h22, h12, h21', Matrix.fromBlocks_toBlocks]
    have hZ_inv : (SZ⁻¹)ᵀ * SZ⁻¹ = S_Q.toBlocks₂₂⁻¹ := by
      have hSZ_unit : IsUnit S_Q.toBlocks₂₂.det := isUnit_iff_ne_zero.2 hS_Z.det_pos.ne'
      have hmul : S_Q.toBlocks₂₂ * ((SZ⁻¹)ᵀ * SZ⁻¹) = 1 := by
        rw [← hCZ]
        calc (SZ * SZᵀ) * ((SZ⁻¹)ᵀ * SZ⁻¹) = SZ * (SZᵀ * (SZ⁻¹)ᵀ) * SZ⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hSZ_det, Matrix.transpose_one,
                Matrix.mul_one, Matrix.mul_nonsing_inv _ hSZ_det]
      calc (SZ⁻¹)ᵀ * SZ⁻¹ = (S_Q.toBlocks₂₂⁻¹ * S_Q.toBlocks₂₂) * ((SZ⁻¹)ᵀ * SZ⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hSZ_unit, Matrix.one_mul]
        _ = S_Q.toBlocks₂₂⁻¹ * (S_Q.toBlocks₂₂ * ((SZ⁻¹)ᵀ * SZ⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = S_Q.toBlocks₂₂⁻¹ := by rw [hmul, Matrix.mul_one]
    have hMM : M * Mᵀ = S_Q.toBlocks₁₂ * S_Q.toBlocks₂₂⁻¹ * S_Q.toBlocks₂₁ := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (S_Q.toBlocks₁₂ * (SZ⁻¹)ᵀ) * (SZ⁻¹ * S_Q.toBlocks₁₂ᵀ)
          = S_Q.toBlocks₁₂ * ((SZ⁻¹)ᵀ * SZ⁻¹) * S_Q.toBlocks₁₂ᵀ := by simp only [Matrix.mul_assoc]
        _ = S_Q.toBlocks₁₂ * S_Q.toBlocks₂₂⁻¹ * S_Q.toBlocks₂₁ := by rw [hZ_inv, hS21]
    have hMB : M * Bᵀ = S_Q.toBlocks₁₂ := by
      dsimp only [M, B]
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hSZ_det,
        Matrix.transpose_one, Matrix.mul_one]
    have hBM : B * Mᵀ = S_Q.toBlocks₂₁ := by
      have ht : B * Mᵀ = (M * Bᵀ)ᵀ := by
        dsimp only [M, B]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [ht, hMB, hS21]
    rw [mvTriangularMatrix_eq, mvSimpleAltCovMatrix_eq]
    change Matrix.fromBlocks D_XY M 0 B *
        Matrix.fromBlocks
          (Matrix.fromBlocks 1 (rectDiagMatrix dX dY D.s) (rectDiagMatrix dX dY D.s)ᵀ 1)
          0 0 1 *
        (Matrix.fromBlocks D_XY M 0 B)ᵀ = S_Q
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add]
    rw [hD_XY_cov, hMM, hMB, hBM, show B * Bᵀ = S_Q.toBlocks₂₂ from hCZ]
    have hadd : S_cond + S_Q.toBlocks₁₂ * S_Q.toBlocks₂₂⁻¹ * S_Q.toBlocks₂₁ = S_Q.toBlocks₁₁ :=
      sub_add_cancel _ _
    rw [hadd, Matrix.fromBlocks_toBlocks]
  have hD_abs : ∀ i, |D.s i| < 1 := fun i ↦
    abs_lt.2 ⟨by linarith [hDs0 i], hDs1 i⟩
  have hS_alt_psd : (mvSimpleAltCovMatrix dX dY dZ D.s).PosSemidef :=
    (posDef_mvSimpleAltCovMatrix dX dY dZ hD_abs).posSemidef
  have hmap_Q₀ :
      (mvSimpleAltLaw dX dY dZ D.s).map (mvTriangularAffineMap DX DY M B μ) = Q₀ := by
    rw [mvSimpleAltLaw_eq,
      map_multivariateGaussian_mvTriangularAffineMap DX DY M B μ 0 hS_alt_psd,
      map_zero, zero_add, hA_cov, hQ₀_eq]
  have hex_pos : ∃ i : Fin (min dX dY), 0 < D.s i := by
    by_contra hnone
    push Not at hnone
    have hzero : D.s = 0 := funext fun i ↦ le_antisymm (hnone i) (hDs0 i)
    have hCI0 : IsCondIndepLaw (mvSimpleAltLaw dX dY dZ D.s) := by
      rw [hzero]; exact isCondIndepLaw_mvSimpleAltLaw_zero dX dY dZ
    have : IsProbabilityMeasure (mvSimpleAltLaw dX dY dZ D.s) := by
      rw [mvSimpleAltLaw_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    have hCI_Q₀ : IsCondIndepLaw Q₀ := by
      rw [← hmap_Q₀]
      exact isCondIndepLaw_map_mvTriangularAffineMap DX DY M hSZ_det μ hCI0
    exact hQ₀_not_ci hCI_Q₀
  have hA_det : IsUnit (mvTriangularMatrix DX DY M B).det := by
    rw [mvTriangularMatrix_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    exact (hDX_det.mul hDY_det).mul hSZ_det
  refine ⟨D.s, DX, DY, M, B, μ, hDs0, hDs1, hDs_anti, hex_pos, hDX_det, hDY_det, hSZ_det,
    hmap_Q₀, ?_, ?_⟩
  · intro P₀ hP₀
    rw [mem_marginalMatchedNullClass] at hP₀ ⊢
    rcases (mem_mvNonsingularGaussianClass dX dY dZ).1 hP₀.1.1 with ⟨m₀, S₀, hS₀, rfl⟩
    have hP₀_prob :
        IsProbabilityMeasure ((multivariateGaussian m₀ S₀).map (equivMVObs dX dY dZ)) :=
      (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    refine ⟨⟨?_, isCondIndepLaw_map_mvTriangularAffineMap DX DY M hSZ_det μ hP₀.1.2⟩, ?_⟩
    · rw [mem_mvNonsingularGaussianClass]
      exact ⟨(mvTriangularMatrix DX DY M B).toEuclideanLin m₀ + μ,
        mvTriangularMatrix DX DY M B * S₀ * (mvTriangularMatrix DX DY M B)ᵀ,
        posDef_conj_of_isUnit_det hS₀ hA_det,
        map_multivariateGaussian_mvTriangularAffineMap DX DY M B μ m₀ hS₀.posSemidef⟩
    · rw [← hmap_Q₀,
        map_snd_snd_mvTriangularAffineMap DX DY M B μ
          ((multivariateGaussian m₀ S₀).map (equivMVObs dX dY dZ)),
        map_snd_snd_mvTriangularAffineMap DX DY M B μ (mvSimpleAltLaw dX dY dZ D.s),
        hP₀.2]
  · intro P₀ hP₀
    rw [mem_marginalMatchedNullClass] at hP₀ ⊢
    rcases (mem_mvGaussianClass dX dY dZ).1 hP₀.1.1 with ⟨m₀, S₀, hS₀, rfl⟩
    have hP₀_prob :
        IsProbabilityMeasure ((multivariateGaussian m₀ S₀).map (equivMVObs dX dY dZ)) :=
      (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    refine ⟨⟨?_, isCondIndepLaw_map_mvTriangularAffineMap DX DY M hSZ_det μ hP₀.1.2⟩, ?_⟩
    · rw [mem_mvGaussianClass]
      exact ⟨(mvTriangularMatrix DX DY M B).toEuclideanLin m₀ + μ,
        mvTriangularMatrix DX DY M B * S₀ * (mvTriangularMatrix DX DY M B)ᵀ,
        posSemidef_conj hS₀ (mvTriangularMatrix DX DY M B),
        map_multivariateGaussian_mvTriangularAffineMap DX DY M B μ m₀ hS₀⟩
    · rw [← hmap_Q₀,
        map_snd_snd_mvTriangularAffineMap DX DY M B μ
          ((multivariateGaussian m₀ S₀).map (equivMVObs dX dY dZ)),
        map_snd_snd_mvTriangularAffineMap DX DY M B μ (mvSimpleAltLaw dX dY dZ D.s),
        hP₀.2]

/-- **Lemma 3 (`lem:gaussian-conditional-independence-reduction-to-simple-distribution`,
`article.tex:1876–1879`)**: Let $Q_0 \in \mathrm{altClass}\;(\mathrm{mvNonsingularGaussianClass}\;
d_X\;d_Y\;d_Z)$ be a single-observation non-singular Gaussian alternative on
$\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times \mathbb{R}^{d_Z}$, and let $\psi$ be any
measurable $n$-sample test of size $\le \alpha$ over $\mathcal{P}_0^{Q_0}$ with power
$\beta = \mathbb{E}_{Q_0^{\otimes n}}[\psi]$. Then there exist canonical conditional correlations
$\rho_1, \dots, \rho_r \in [0, 1)$ with $\exists i, \rho_i > 0$ (where $r = \min(d_X, d_Y)$; see
`lemma3_all_pos_corr_counterexample` below for why some $\rho_i$ may be $0$ when the conditional
cross-covariance is rank-deficient) and a measurable $n$-sample test $\tilde{\psi}$ of size
$\le \alpha$ over $\mathcal{P}_0^{\tilde{Q}_0}$ (`\tilde{Q}_0 = mvSimpleAltLaw dX dY dZ ρ`) having
identical power $\mathbb{E}_{\tilde{Q}_0^{\otimes n}}[\tilde{\psi}] = \beta$. -/
theorem lemma3_reduction_to_simple_gaussian (n : ℕ) {dX dY dZ : ℕ}
    {Q₀ : Measure (MVObs dX dY dZ)}
    (hQ₀ : Q₀ ∈ altClass (mvNonsingularGaussianClass dX dY dZ))
    {ψ : (Fin n → MVObs dX dY dZ) → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    ∃ (ρ : Fin (min dX dY) → ℝ) (ψ_tilde : (Fin n → MVObs dX dY dZ) → ℝ),
      (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1) ∧ (∃ i, 0 < ρ i) ∧
      mvSimpleAltLaw dX dY dZ ρ ∈ altClass (mvNonsingularGaussianClass dX dY dZ) ∧
      IsTestFunction ψ_tilde ∧
      (∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
          (mvSimpleAltLaw dX dY dZ ρ),
        rejectionProb (iidSampleLaw n P₀) ψ_tilde ≤ α) ∧
      rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) ψ_tilde =
        rejectionProb (iidSampleLaw n Q₀) ψ := by
  obtain ⟨ρ, DX, DY, M, B, μ, hρ0, hρ1, _, ⟨i₀, hi₀⟩, _, _, _, hmap_Q₀, hnull_ns, _⟩ :=
    lemma3_exists_triangular_reduction hQ₀
  let f := mvTriangularAffineMap DX DY M B μ
  have hf_meas : Measurable f := measurable_mvTriangularAffineMap DX DY M B μ
  let F_n : (Fin n → MVObs dX dY dZ) → (Fin n → MVObs dX dY dZ) := fun w t ↦ f (w t)
  have hFn_meas : Measurable F_n :=
    measurable_pi_iff.2 fun t ↦ hf_meas.comp (measurable_pi_apply t)
  let ψ_tilde : (Fin n → MVObs dX dY dZ) → ℝ := ψ ∘ F_n
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  have hψ_tilde : IsTestFunction ψ_tilde :=
    (isTestFunction_iff ψ_tilde).2 ⟨hψ_iff.1.comp hFn_meas, fun w ↦ hψ_iff.2 (F_n w)⟩
  have hrej_eq : ∀ (P₀ : Measure (MVObs dX dY dZ)) [IsProbabilityMeasure P₀],
      rejectionProb (iidSampleLaw n P₀) ψ_tilde =
        rejectionProb (iidSampleLaw n (P₀.map f)) ψ := by
    intro P₀ _
    have : IsProbabilityMeasure (P₀.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).2 inferInstance
    have hmap_n : (iidSampleLaw n P₀).map F_n = iidSampleLaw n (P₀.map f) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hf_meas, rfl⟩).map_eq
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmap_n,
      integral_map hFn_meas.aemeasurable hψ_iff.1.aestronglyMeasurable]
    rfl
  have hρ_abs : ∀ i, |ρ i| < 1 := fun i ↦ abs_lt.2 ⟨by linarith [hρ0 i], hρ1 i⟩
  have hSimple_alt :
      mvSimpleAltLaw dX dY dZ ρ ∈ altClass (mvNonsingularGaussianClass dX dY dZ) := by
    rw [mem_altClass, mem_mvNonsingularGaussianClass]
    exact ⟨⟨0, mvSimpleAltCovMatrix dX dY dZ ρ, posDef_mvSimpleAltCovMatrix dX dY dZ hρ_abs,
      mvSimpleAltLaw_eq dX dY dZ ρ⟩,
      not_isCondIndepLaw_mvSimpleAltLaw_of_ne_zero dX dY dZ hρ_abs (ne_of_gt hi₀)⟩
  refine ⟨ρ, ψ_tilde, hρ0, hρ1, ⟨i₀, hi₀⟩, hSimple_alt, hψ_tilde, ?_, ?_⟩
  · intro P₀ hP₀
    have hP₀_mem := (mem_marginalMatchedNullClass.1 hP₀).1.1
    rcases (mem_mvNonsingularGaussianClass dX dY dZ).1 hP₀_mem with ⟨m₀, S₀, _, hP₀_eq⟩
    have : IsProbabilityMeasure P₀ := by
      rw [hP₀_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    rw [hrej_eq P₀]
    exact hsize (P₀.map f) (hnull_ns P₀ hP₀)
  · have : IsProbabilityMeasure (mvSimpleAltLaw dX dY dZ ρ) := by
      rw [mvSimpleAltLaw_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    rw [hrej_eq (mvSimpleAltLaw dX dY dZ ρ), hmap_Q₀]

/-- **Lemma 3 over `mvGaussianClass` (`article.tex:1876–1879`)**: Analogue of
`lemma3_reduction_to_simple_gaussian` when null test size $\le \alpha$ is controlled over all
(possibly singular) Gaussian nulls in `marginalMatchedNullClass (mvGaussianClass dX dY dZ) Q₀`. -/
theorem lemma3_reduction_to_simple_gaussian_semidef (n : ℕ) {dX dY dZ : ℕ}
    {Q₀ : Measure (MVObs dX dY dZ)}
    (hQ₀ : Q₀ ∈ altClass (mvNonsingularGaussianClass dX dY dZ))
    {ψ : (Fin n → MVObs dX dY dZ) → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass (mvGaussianClass dX dY dZ) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    ∃ (ρ : Fin (min dX dY) → ℝ) (ψ_tilde : (Fin n → MVObs dX dY dZ) → ℝ),
      (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1) ∧ (∃ i, 0 < ρ i) ∧
      IsTestFunction ψ_tilde ∧
      (∀ P₀ ∈ marginalMatchedNullClass (mvGaussianClass dX dY dZ)
          (mvSimpleAltLaw dX dY dZ ρ),
        rejectionProb (iidSampleLaw n P₀) ψ_tilde ≤ α) ∧
      rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) ψ_tilde =
        rejectionProb (iidSampleLaw n Q₀) ψ := by
  obtain ⟨ρ, DX, DY, M, B, μ, hρ0, hρ1, _, hex_pos, _, _, _, hmap_Q₀, _, hnull_sd⟩ :=
    lemma3_exists_triangular_reduction hQ₀
  let f := mvTriangularAffineMap DX DY M B μ
  have hf_meas : Measurable f := measurable_mvTriangularAffineMap DX DY M B μ
  let F_n : (Fin n → MVObs dX dY dZ) → (Fin n → MVObs dX dY dZ) := fun w t ↦ f (w t)
  have hFn_meas : Measurable F_n :=
    measurable_pi_iff.2 fun t ↦ hf_meas.comp (measurable_pi_apply t)
  let ψ_tilde : (Fin n → MVObs dX dY dZ) → ℝ := ψ ∘ F_n
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  have hψ_tilde : IsTestFunction ψ_tilde :=
    (isTestFunction_iff ψ_tilde).2 ⟨hψ_iff.1.comp hFn_meas, fun w ↦ hψ_iff.2 (F_n w)⟩
  have hrej_eq : ∀ (P₀ : Measure (MVObs dX dY dZ)) [IsProbabilityMeasure P₀],
      rejectionProb (iidSampleLaw n P₀) ψ_tilde =
        rejectionProb (iidSampleLaw n (P₀.map f)) ψ := by
    intro P₀ _
    have : IsProbabilityMeasure (P₀.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).2 inferInstance
    have hmap_n : (iidSampleLaw n P₀).map F_n = iidSampleLaw n (P₀.map f) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hf_meas, rfl⟩).map_eq
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmap_n,
      integral_map hFn_meas.aemeasurable hψ_iff.1.aestronglyMeasurable]
    rfl
  refine ⟨ρ, ψ_tilde, hρ0, hρ1, hex_pos, hψ_tilde, ?_, ?_⟩
  · intro P₀ hP₀
    have hP₀_mem := (mem_marginalMatchedNullClass.1 hP₀).1.1
    rcases (mem_mvGaussianClass dX dY dZ).1 hP₀_mem with ⟨m₀, S₀, _, hP₀_eq⟩
    have : IsProbabilityMeasure P₀ := by
      rw [hP₀_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    rw [hrej_eq P₀]
    exact hsize (P₀.map f) (hnull_sd P₀ hP₀)
  · have : IsProbabilityMeasure (mvSimpleAltLaw dX dY dZ ρ) := by
      rw [mvSimpleAltLaw_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    rw [hrej_eq (mvSimpleAltLaw dX dY dZ ρ), hmap_Q₀]

/-- **Combined Finite-Dimensional Gaussian Power Bound (Theorem 7 + Lemma 3,
`article.tex:1809–1924`)**: For any non-singular Gaussian alternative
$Q_0 \in \mathrm{altClass}\;(\mathrm{mvNonsingularGaussianClass}\;d_X\;d_Y\;d_Z)$ with
$\min(d_X, d_Y) \le d_Z$, there exist canonical conditional correlations
$\rho_1, \dots, \rho_r \in [0, 1)$ ($\exists i, \rho_i > 0$) depending only on $Q_0$ such that
every measurable $n$-sample test $\psi$ of size $\le \alpha$ over $\mathcal{P}_0^{Q_0}$ satisfies
the Theorem 7 power bound with parameters $\rho$. -/
theorem finiteDim_gaussian_power_bound (n : ℕ) {dX dY dZ : ℕ}
    (hrZ : min dX dY ≤ dZ)
    {Q₀ : Measure (MVObs dX dY dZ)}
    (hQ₀ : Q₀ ∈ altClass (mvNonsingularGaussianClass dX dY dZ)) :
    ∃ ρ : Fin (min dX dY) → ℝ,
      (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1) ∧ (∃ i, 0 < ρ i) ∧
      ∀ {ψ : (Fin n → MVObs dX dY dZ) → ℝ}, IsTestFunction ψ →
        ∀ {α : ℝ},
          (∀ P₀ ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ) Q₀,
            rejectionProb (iidSampleLaw n P₀) ψ ≤ α) →
          rejectionProb (iidSampleLaw n Q₀) ψ ≤
            α + (1 / 2 : ℝ) * Real.sqrt
              (-1 + ∏ i : Fin (min dX dY),
                simpleGaussianChiSqPlusOne n (dZ / min dX dY) (ρ i)) := by
  obtain ⟨ρ, DX, DY, M, B, μ, hρ0, hρ1, _, ⟨i₀, hi₀⟩, _, _, _, hmap_Q₀, hnull_ns, _⟩ :=
    lemma3_exists_triangular_reduction hQ₀
  have hr : 0 < min dX dY := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  refine ⟨ρ, hρ0, hρ1, ⟨i₀, hi₀⟩, fun {ψ} hψ {α} hsize ↦ ?_⟩
  let f := mvTriangularAffineMap DX DY M B μ
  have hf_meas : Measurable f := measurable_mvTriangularAffineMap DX DY M B μ
  let F_n : (Fin n → MVObs dX dY dZ) → (Fin n → MVObs dX dY dZ) := fun w t ↦ f (w t)
  have hFn_meas : Measurable F_n :=
    measurable_pi_iff.2 fun t ↦ hf_meas.comp (measurable_pi_apply t)
  let ψ_tilde : (Fin n → MVObs dX dY dZ) → ℝ := ψ ∘ F_n
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  have hψ_tilde : IsTestFunction ψ_tilde :=
    (isTestFunction_iff ψ_tilde).2 ⟨hψ_iff.1.comp hFn_meas, fun w ↦ hψ_iff.2 (F_n w)⟩
  have hrej_eq : ∀ (P₀ : Measure (MVObs dX dY dZ)) [IsProbabilityMeasure P₀],
      rejectionProb (iidSampleLaw n P₀) ψ_tilde =
        rejectionProb (iidSampleLaw n (P₀.map f)) ψ := by
    intro P₀ _
    have : IsProbabilityMeasure (P₀.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).2 inferInstance
    have hmap_n : (iidSampleLaw n P₀).map F_n = iidSampleLaw n (P₀.map f) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hf_meas, rfl⟩).map_eq
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmap_n,
      integral_map hFn_meas.aemeasurable hψ_iff.1.aestronglyMeasurable]
    rfl
  have : IsProbabilityMeasure (mvSimpleAltLaw dX dY dZ ρ) := by
    rw [mvSimpleAltLaw_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
  have hpow_eq : rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY dZ ρ)) ψ_tilde =
      rejectionProb (iidSampleLaw n Q₀) ψ := by
    rw [hrej_eq (mvSimpleAltLaw dX dY dZ ρ), hmap_Q₀]
  rw [← hpow_eq]
  refine thm7_gaussian_multivariate_power_bound n dX dY dZ hr hrZ hρ0 hρ1 hψ_tilde fun P₀ hP₀ ↦ ?_
  have hP₀_mem := (mem_marginalMatchedNullClass.1 hP₀).1.1
  rcases (mem_mvNonsingularGaussianClass dX dY dZ).1 hP₀_mem with ⟨m₀, S₀, _, hP₀_eq⟩
  have : IsProbabilityMeasure P₀ := by
    rw [hP₀_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
  rw [hrej_eq P₀]
  exact hsize (P₀.map f) (hnull_ns P₀ hP₀)

/-! ## Counterexample to Strict Positivity of All Canonical Correlations in Lemma 3 -/

/-- **Counterexample to the literal $\rho_1, \dots, \rho_r \in (0, 1)$ wording in Lemma 3
(`article.tex:1878`)**: Take $d_X = d_Y = 2$, $d_Z = 1$ ($r = \min(2, 2) = 2$), and
$Q_0 = \mathrm{mvSimpleAltLaw}\;2\;2\;1\;![1/2, 0]$. Then:
1. $Q_0$ is a genuine non-singular jointly Gaussian alternative
   ($Q_0 \in \mathrm{altClass}\;(\mathrm{mvNonsingularGaussianClass}\;2\;2\;1)$) because its joint
   covariance matrix is positive definite and its first coordinate pair has conditional correlation
   $1/2 \neq 0$;
2. Yet **no** block-triangular affine transformation `mvTriangularAffineMap DX DY M B μ` as
   constructed in Lemma 3 (`article.tex:1881–1888`) can push `mvSimpleAltLaw 2 2 1 ρ` forward to
   $Q_0$ for any $\rho : \mathrm{Fin}\;2 \to \mathbb{R}$ satisfying $\rho_0 > 0$, $\rho_1 > 0$, and
   $\rho_0, \rho_1 < 1$ (since rank-deficiency of $\Sigma_{X,Y \mid Z} = \mathrm{diag}(1/2, 0)$ is
   preserved under congruence by $D_X$ and $D_Y$). -/
theorem lemma3_all_pos_corr_counterexample :
    let ρ₀ : Fin (min 2 2) → ℝ := ![1 / 2, 0]
    let Q₀ : Measure (MVObs 2 2 1) := mvSimpleAltLaw 2 2 1 ρ₀
    Q₀ ∈ altClass (mvNonsingularGaussianClass 2 2 1) ∧
      ¬ ∃ (ρ : Fin (min 2 2) → ℝ)
          (DX : Matrix (Fin 2) (Fin 2) ℝ) (DY : Matrix (Fin 2) (Fin 2) ℝ)
          (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
          (μ : EuclideanSpace ℝ (MVJointIdx 2 2 1)),
          (∀ i, 0 < ρ i) ∧ (∀ i, ρ i < 1) ∧
          (mvSimpleAltLaw 2 2 1 ρ).map (mvTriangularAffineMap DX DY M B μ) = Q₀ := by
  let i0 : Fin (min 2 2) := ⟨0, by decide⟩
  let i1 : Fin (min 2 2) := ⟨1, by decide⟩
  let ρ₀ : Fin (min 2 2) → ℝ := ![1 / 2, 0]
  have hρ₀_abs : ∀ i : Fin (min 2 2), |ρ₀ i| < 1 := by
    intro i; fin_cases i <;> norm_num [ρ₀]
  have hρ₀_ne : ρ₀ i0 ≠ 0 := by norm_num [ρ₀, i0]
  refine ⟨?_, ?_⟩
  · rw [mem_altClass, mem_mvNonsingularGaussianClass]
    exact ⟨⟨0, mvSimpleAltCovMatrix 2 2 1 ρ₀, posDef_mvSimpleAltCovMatrix 2 2 1 hρ₀_abs,
      mvSimpleAltLaw_eq 2 2 1 ρ₀⟩,
      not_isCondIndepLaw_mvSimpleAltLaw_of_ne_zero 2 2 1 hρ₀_abs hρ₀_ne⟩
  · rintro ⟨ρ, DX, DY, M, B, μ, hρ0, hρ1, hmap⟩
    have hρ_abs : ∀ i : Fin (min 2 2), |ρ i| < 1 := fun i ↦
      abs_lt.2 ⟨by linarith [hρ0 i], hρ1 i⟩
    let A := mvTriangularMatrix DX DY M B
    let S_ρ := mvSimpleAltCovMatrix 2 2 1 ρ
    let S₀ := mvSimpleAltCovMatrix 2 2 1 ρ₀
    have hSρ_psd : S_ρ.PosSemidef := (posDef_mvSimpleAltCovMatrix 2 2 1 hρ_abs).posSemidef
    have hS₀_psd : S₀.PosSemidef := (posDef_mvSimpleAltCovMatrix 2 2 1 hρ₀_abs).posSemidef
    have hASA_psd : (A * S_ρ * Aᵀ).PosSemidef := posSemidef_conj hSρ_psd A
    rw [mvSimpleAltLaw_eq 2 2 1 ρ, mvSimpleAltLaw_eq 2 2 1 ρ₀,
      map_multivariateGaussian_mvTriangularAffineMap DX DY M B μ 0 hSρ_psd] at hmap
    have hgauss_eq :
        multivariateGaussian (A.toEuclideanLin 0 + μ) (A * S_ρ * Aᵀ) =
          multivariateGaussian 0 S₀ := by
      have h1 := congrArg (fun ν : Measure (MVObs 2 2 1) ↦ ν.map (equivMVObs 2 2 1).symm) hmap
      simp only [Measure.map_map (equivMVObs 2 2 1).symm.continuous.measurable
        (equivMVObs 2 2 1).continuous.measurable] at h1
      have hcomp : ((equivMVObs 2 2 1).symm ∘ equivMVObs 2 2 1) = id := by
        funext v; exact ContinuousLinearEquiv.symm_apply_apply (equivMVObs 2 2 1) v
      rwa [hcomp, Measure.map_id, Measure.map_id] at h1
    have hmat_eq : A * S_ρ * Aᵀ = S₀ := by
      ext u v
      have hentry : ∀ {m : EuclideanSpace ℝ (MVJointIdx 2 2 1)}
          {T : Matrix (MVJointIdx 2 2 1) (MVJointIdx 2 2 1) ℝ} (hT : T.PosSemidef),
          covarianceBilin (multivariateGaussian m T)
            (EuclideanSpace.single u 1) (EuclideanSpace.single v 1) = T u v := by
        intro m T hT
        rw [ProbabilityTheory.covarianceBilin_multivariateGaussian hT]
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp [EuclideanSpace.single]
          · intro j _ hj; simp [EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; simp [EuclideanSpace.single, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hentry hASA_psd, ← hentry hS₀_psd, hgauss_eq]
    have hBB : B * Bᵀ = 1 := by
      have h22 := congrArg Matrix.toBlocks₂₂ hmat_eq
      dsimp only [A, S_ρ, S₀] at h22
      rw [mvTriangularMatrix_eq, mvSimpleAltCovMatrix_eq, mvSimpleAltCovMatrix_eq,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h22
      simpa using h22
    have hBt_det : IsUnit Bᵀ.det :=
      isUnit_iff_exists_inv.2 ⟨B.det,
        by rw [mul_comm, ← Matrix.det_mul, hBB, Matrix.det_one]⟩
    have hMB : M * Bᵀ = 0 := by
      have h12 := congrArg Matrix.toBlocks₁₂ hmat_eq
      dsimp only [A, S_ρ, S₀] at h12
      rw [mvTriangularMatrix_eq, mvSimpleAltCovMatrix_eq, mvSimpleAltCovMatrix_eq,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h12
      simpa using h12
    have hM0 : M = 0 := by
      calc M = M * (Bᵀ * (Bᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hBt_det, Matrix.mul_one]
        _ = (M * Bᵀ) * (Bᵀ)⁻¹ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hMB, Matrix.zero_mul]
    have h11 := congrArg Matrix.toBlocks₁₁ hmat_eq
    dsimp only [A, S_ρ, S₀] at h11
    rw [mvTriangularMatrix_eq, mvSimpleAltCovMatrix_eq, mvSimpleAltCovMatrix_eq, hM0,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h11
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.toBlocks_fromBlocks₁₁] at h11
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h11
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add] at h11
    have hDX_sq : DX * DXᵀ = 1 := by
      simpa using congrArg Matrix.toBlocks₁₁ h11
    have hDY_sq : DY * DYᵀ = 1 := by
      simpa using congrArg Matrix.toBlocks₂₂ h11
    have hDXY : DX * rectDiagMatrix 2 2 ρ * DYᵀ = rectDiagMatrix 2 2 ρ₀ := by
      simpa using congrArg Matrix.toBlocks₁₂ h11
    have hDX_ne : DX.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hDX_sq
      rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hDY_ne : DY.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hDY_sq
      rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hdet_rect : ∀ r : Fin (min 2 2) → ℝ, (rectDiagMatrix 2 2 r).det = r i0 * r i1 := by
      intro r
      rw [Matrix.det_fin_two]
      simp [rectDiagMatrix_apply, i0, i1]
    have hdet_eq := congrArg Matrix.det hDXY
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_rect ρ, hdet_rect ρ₀] at hdet_eq
    have hrhs0 : ρ₀ i0 * ρ₀ i1 = 0 := by norm_num [ρ₀, i0, i1]
    rw [hrhs0] at hdet_eq
    have hpos_lhs : DX.det * (ρ i0 * ρ i1) * DY.det ≠ 0 :=
      mul_ne_zero (mul_ne_zero hDX_ne (ne_of_gt (mul_pos (hρ0 i0) (hρ0 i1)))) hDY_ne
    exact hpos_lhs hdet_eq

end Papers.arxiv_2101_07108
