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

public import Papers.arxiv_2101_07108.RidgeRegressionEstimator

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Conditional In-Sample MSPE Bound for Hilbertian Ridge Regression (§C.4: Lemma 17)

Formalization of **Lemma 17 (`lem:deterministic-regression-mse-bound`, `article.tex:3365–3451`)**
both for measurable data-driven closed-ray regularisation parameters $\tilde{\gamma}(Z^{(n)})
\ge 0$ (`lemma17_ridge_conditional_mspe_data_driven`, covering fixed $\gamma > 0$ and the GCV
selector $\hat{\gamma} \in [0, \infty)$) and for fixed raw penalty $\gamma_{\mathrm{raw}} > 0$
with unnormalized Gram matrix eigenvalues (`lemma17_ridge_conditional_mspe_bound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108
/-! ## 5. Lemma 17: Conditional In-Sample MSPE Bound (`article.tex:3365–3451`) -/

section Lemma17

theorem sum_eigenvalues_eq_sum_eigenvalues₀ {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (φ : ℝ → ℝ) :
    ∑ j : Fin n, φ (hK.eigenvalues j) =
      ∑ i : Fin n, φ (hK.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) := by
  let e1 : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let e2 : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [← e1.sum_comp]
  dsimp only [e1]
  simp_rw [hK.eigenvalues_apply_equivOfCardEq]
  exact (e2.sum_comp fun idx ↦ φ (hK.eigenvalues₀ idx)).symm

private lemma ridgeHatMatrix_frob_sq_le {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (γ : ℝ) :
    ∑ j : Fin n, ∑ i : Fin n, ridgeHatMatrix K γ i j ^ 2 ≤
      if γ ≤ 0 then ((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig K i).card : ℝ)
      else γ⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ := by
  let hKs := isHermitian_symmMat K
  let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hKs_eq : symmMat K = K := symmMat_eq_self hK.isHermitian
  have hKs_psd : (symmMat K).PosSemidef := hKs_eq.symm ▸ hK
  let d : Fin n → ℝ := fun r ↦
    if γ ≤ 0 then (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0)
    else hKs.eigenvalues r / (hKs.eigenvalues r + γ)
  have hH : ridgeHatMatrix K γ = U * Matrix.diagonal d * star U :=
    ridgeHatMatrix_spectral_of_posSemidef hK γ
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hKs.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hKs.eigenvectorUnitary
  have hfrob_eq : (∑ j : Fin n, ∑ i : Fin n, ridgeHatMatrix K γ i j ^ 2) =
      ∑ r : Fin n, d r ^ 2 := by
    have htr : (∑ j : Fin n, ∑ i : Fin n, ridgeHatMatrix K γ i j ^ 2) =
        (star (ridgeHatMatrix K γ) * ridgeHatMatrix K γ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_apply, star_trivial, sq]
    have hsym_H : star (ridgeHatMatrix K γ) = ridgeHatMatrix K γ := by
      rw [hH]
      change (U * Matrix.diagonal d * star U)ᴴ = U * Matrix.diagonal d * star U
      simp only [conjTranspose_mul, ← Matrix.mul_assoc]
      have hU_ct : (star U)ᴴ = U := star_star U
      have hU_ct2 : Uᴴ = star U := rfl
      rw [hU_ct, hU_ct2]
      congr 1
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp
      · simp
    rw [htr, hsym_H, hH]
    have hsq_H : (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U) =
        U * Matrix.diagonal (fun r ↦ d r ^ 2) * star U := by
      calc (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U)
          = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
            rw [hstar_U, mul_one, Matrix.mul_assoc U]
        _ = U * Matrix.diagonal (fun r ↦ d r ^ 2) * star U := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    rw [hsq_H, Matrix.trace_mul_cycle, hstar_U, one_mul, Matrix.trace_diagonal]
  rw [hfrob_eq]
  have heig_reindex : ∀ φ : ℝ → ℝ,
      ∑ r : Fin n, φ (hKs.eigenvalues r) = ∑ i : Fin n, φ (gramEig K i) := fun φ ↦ by
    have h1 := sum_eigenvalues_eq_sum_eigenvalues₀ hKs φ
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have heq : hKs.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) =
        hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
      congr 1
    rw [heq, ← gramEig_eq_eigenvalues₀ hK i]
  by_cases hγ : γ ≤ 0
  · simp only [d, hγ, ↓reduceIte]
    have h1 : (∑ r : Fin n, (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0) ^ 2) =
        ∑ r : Fin n, if 0 < hKs.eigenvalues r then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> norm_num
    rw [h1, heig_reindex (fun t ↦ if 0 < t then (1 : ℝ) else 0)]
    simp [Finset.sum_boole]
  · have hγ_pos : 0 < γ := not_le.1 hγ
    simp only [d, hγ, ↓reduceIte]
    calc (∑ r : Fin n, (hKs.eigenvalues r / (hKs.eigenvalues r + γ)) ^ 2)
        ≤ ∑ r : Fin n, min (hKs.eigenvalues r / 4) γ / γ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          let μ := hKs.eigenvalues r
          have hμ : 0 ≤ μ := hKs_psd.eigenvalues_nonneg r
          have hden_pos : 0 < μ + γ := by linarith
          rcases le_total (μ / 4) γ with hmin1 | hmin2
          · rw [min_eq_left hmin1]
            rcases eq_or_lt_of_le hμ with hμ0 | hμ_pos
            · have h0 : μ = 0 := hμ0.symm
              simp [μ, h0]
            · rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden_pos) hγ_pos]
              have h4 : 4 * μ * γ ≤ (μ + γ) ^ 2 := by nlinarith [sq_nonneg (μ - γ)]
              nlinarith
          · rw [min_eq_right hmin2, div_self hγ_pos.ne', div_pow,
              div_le_one (sq_pos_of_pos hden_pos)]
            nlinarith
      _ = γ⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ := by
          calc (∑ r : Fin n, min (hKs.eigenvalues r / 4) γ / γ)
              = ∑ r : Fin n, γ⁻¹ * min (hKs.eigenvalues r / 4) γ :=
                Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ γ
            _ = γ⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ := by
                rw [← Finset.mul_sum, heig_reindex (fun t ↦ min (t / 4) γ)]

private lemma ridgeHatMatrix_deterministic_bias_le {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {n : ℕ} (z : Fin n → H_Z) (S : HSOp H_Z H_X) (γ : ℝ) :
    (∑ i : Fin n,
      ‖S.op (z i) - ∑ j : Fin n, ridgeHatMatrix (normGramMatrix z) γ i j • S.op (z j)‖ ^ 2) ≤
      (n : ℝ) * (max γ 0 / 4) * ‖S‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  let K := normGramMatrix z
  have hK_psd : K.PosSemidef := normGramMatrix_posSemidef z
  let hKs := isHermitian_symmMat K
  have hKs_eq : symmMat K = K := symmMat_eq_self hK_psd.isHermitian
  have hKs_psd : (symmMat K).PosSemidef := hKs_eq.symm ▸ hK_psd
  let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hKs.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hKs.eigenvectorUnitary
  let d : Fin n → ℝ := fun r ↦
    if γ ≤ 0 then (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0)
    else hKs.eigenvalues r / (hKs.eigenvalues r + γ)
  have hH_spec : ridgeHatMatrix K γ = U * Matrix.diagonal d * star U :=
    ridgeHatMatrix_spectral_of_posSemidef hK_psd γ
  have hK_spec : K = U * Matrix.diagonal hKs.eigenvalues * star U := by
    nth_rw 1 [← hKs_eq]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hKs.spectral_theorem
  let V_span : Submodule ℝ H_Z := Submodule.span ℝ (Set.range z)
  have : FiniteDimensional ℝ V_span := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  have : CompleteSpace V_span := FiniteDimensional.completeSpace ℝ V_span
  have hscalar_bias : ∀ β : H_Z,
      (∑ i : Fin n,
        (⟪z i, β⟫_ℝ - ∑ j : Fin n, ridgeHatMatrix K γ i j * ⟪z j, β⟫_ℝ) ^ 2) ≤
        (n : ℝ) * (max γ 0 / 4) * ‖β‖ ^ 2 := fun β ↦ by
    let u := V_span.starProjection β
    let v := β - u
    have hu_mem : u ∈ V_span := V_span.starProjection_apply_mem β
    have hv_orth : v ∈ V_spanᗮ := V_span.sub_starProjection_mem_orthogonal β
    obtain ⟨α, hα⟩ := (mem_span_range_fin_iff z u).1 hu_mem
    have hinner_eq : ∀ i : Fin n, ⟪z i, β⟫_ℝ = (n : ℝ) * (K *ᵥ α) i := fun i ↦ by
      have hzi : z i ∈ V_span := Submodule.subset_span ⟨i, rfl⟩
      have hv0 : ⟪v, z i⟫_ℝ = 0 := V_span.starProjection_inner_eq_zero β (z i) hzi
      have hβ_sum : β = u + v := (add_sub_cancel u β).symm
      rw [hβ_sum, inner_add_right, real_inner_comm v (z i), hv0, add_zero, hα, inner_sum]
      simp only [inner_smul_right, mulVec, dotProduct, K, normGramMatrix]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hn_real.ne']
    have hu_le : (n : ℝ) * dotProduct α (K *ᵥ α) ≤ ‖β‖ ^ 2 := by
      have huv0 : ⟪u, v⟫_ℝ = 0 := (Submodule.mem_orthogonal V_span v).1 hv_orth u hu_mem
      have hpyth : ‖β‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        have hβ_sum : β = u + v := (add_sub_cancel u β).symm
        rw [hβ_sum, @norm_add_sq_real H_Z, huv0]; ring
      have hu_norm : ‖u‖ ^ 2 = (n : ℝ) * dotProduct α (K *ᵥ α) := by
        rw [hα, ← rawGramMatrix_quadForm]
        have hraw : rawGramMatrix z = (n : ℝ) • K := by
          ext p q; simp [K, normGramMatrix, rawGramMatrix, mul_div_cancel₀ _ hn_real.ne']
        rw [hraw, smul_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith [sq_nonneg ‖v‖]
    let w : Fin n → ℝ := (star U) *ᵥ α
    have hquad_w : dotProduct α (K *ᵥ α) = ∑ r : Fin n, hKs.eigenvalues r * w r ^ 2 := by
      nth_rw 1 [hK_spec]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      have hvec : vecMul α U = w := by
        ext r; simp [w, mulVec, vecMul, dotProduct, mul_comm]
      rw [hvec]
      change dotProduct w (Matrix.diagonal hKs.eigenvalues *ᵥ w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    let c_vec : Fin n → ℝ := fun r ↦ (1 - d r) * hKs.eigenvalues r * w r
    have hdiff_eq : (fun i : Fin n ↦
          ⟪z i, β⟫_ℝ - ∑ j : Fin n, ridgeHatMatrix K γ i j * ⟪z j, β⟫_ℝ) =
        (n : ℝ) • (U *ᵥ c_vec) := by
      ext i
      simp_rw [hinner_eq]
      have h1 : (n : ℝ) * (K *ᵥ α) i -
          ∑ j : Fin n, ridgeHatMatrix K γ i j * ((n : ℝ) * (K *ᵥ α) j) =
          (n : ℝ) * (((1 - ridgeHatMatrix K γ) * K) *ᵥ α) i := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, mul_sub]
        congr 1
        simp only [mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]
      have hmat : (1 - ridgeHatMatrix K γ) * K =
          U * Matrix.diagonal (fun r ↦ (1 - d r) * hKs.eigenvalues r) * star U := by
        have h1H : (1 : Matrix (Fin n) (Fin n) ℝ) - ridgeHatMatrix K γ =
            U * Matrix.diagonal (fun r ↦ 1 - d r) * star U := by
          rw [hH_spec]
          have hone : (1 : Matrix (Fin n) (Fin n) ℝ) =
              U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * star U := by
            rw [Matrix.diagonal_one, mul_one, hU_mul]
          nth_rw 1 [hone]
          rw [← sub_mul, ← mul_sub, Matrix.diagonal_sub]
        rw [h1H]
        nth_rw 1 [hK_spec]
        calc (U * Matrix.diagonal (fun r ↦ 1 - d r) * star U) *
                (U * Matrix.diagonal hKs.eigenvalues * star U)
            = U * Matrix.diagonal (fun r ↦ 1 - d r) * (star U * U) *
                Matrix.diagonal hKs.eigenvalues * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun r ↦ 1 - d r) * Matrix.diagonal hKs.eigenvalues) *
                star U := by
              rw [hstar_U, mul_one, Matrix.mul_assoc U]
          _ = U * Matrix.diagonal (fun r ↦ (1 - d r) * hKs.eigenvalues r) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
      rw [hmat, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      change (n : ℝ) * (U *ᵥ (Matrix.diagonal (fun r ↦ (1 - d r) * hKs.eigenvalues r) *ᵥ w)) i =
        (n : ℝ) * (U *ᵥ c_vec) i
      congr 2
      ext r
      simp [c_vec, mulVec, dotProduct, Matrix.diagonal, mul_assoc]
    have hnorm_Uc : (∑ i : Fin n, ((n : ℝ) • (U *ᵥ c_vec)) i ^ 2) =
        (n : ℝ) ^ 2 * ∑ r : Fin n, c_vec r ^ 2 := by
      have hdot : (∑ i : Fin n, (U *ᵥ c_vec) i ^ 2) = dotProduct (U *ᵥ c_vec) (U *ᵥ c_vec) := by
        simp [dotProduct, sq]
      have horth : dotProduct (U *ᵥ c_vec) (U *ᵥ c_vec) = ∑ r : Fin n, c_vec r ^ 2 := by
        have hst : U *ᵥ c_vec = star (U *ᵥ c_vec) := (star_trivial _).symm
        nth_rw 1 [hst]
        rw [Matrix.star_mulVec, star_trivial, dotProduct_mulVec, vecMul_vecMul,
          show Uᴴ = star U from rfl, hstar_U, vecMul_one]
        simp [dotProduct, sq]
      calc (∑ i : Fin n, ((n : ℝ) * (U *ᵥ c_vec) i) ^ 2)
          = (n : ℝ) ^ 2 * ∑ i : Fin n, (U *ᵥ c_vec) i ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (n : ℝ) ^ 2 * ∑ r : Fin n, c_vec r ^ 2 := by rw [hdot, horth]
    have hcongr : (∑ i : Fin n,
          (⟪z i, β⟫_ℝ - ∑ j : Fin n, ridgeHatMatrix K γ i j * ⟪z j, β⟫_ℝ) ^ 2) =
        ∑ i : Fin n, ((n : ℝ) • (U *ᵥ c_vec)) i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hdiff_eq i]
    rw [hcongr, hnorm_Uc]
    have hc_le : ∀ r : Fin n,
        c_vec r ^ 2 ≤ ((max γ 0 / 4) / (n : ℝ)) * ((n : ℝ) * (hKs.eigenvalues r * w r ^ 2)) :=
      fun r ↦ by
        dsimp only [c_vec, d]
        have hlam_nn : 0 ≤ hKs.eigenvalues r := hKs_psd.eigenvalues_nonneg r
        by_cases hγ : γ ≤ 0
        · simp only [hγ, ↓reduceIte, max_eq_right hγ, zero_div]
          split_ifs with hpos
          · simp
          · have h0 : hKs.eigenvalues r = 0 := le_antisymm (not_lt.1 hpos) hlam_nn
            simp [h0]
        · have hγ_pos : 0 < γ := not_le.1 hγ
          simp only [hγ, ↓reduceIte, max_eq_left hγ_pos.le]
          have hden_pos : 0 < hKs.eigenvalues r + γ := by linarith
          have h1d : 1 - hKs.eigenvalues r / (hKs.eigenvalues r + γ) =
              γ / (hKs.eigenvalues r + γ) := by
            field_simp [hden_pos.ne']; ring
          rw [h1d]
          have hkey : (γ / (hKs.eigenvalues r + γ) * hKs.eigenvalues r) ^ 2 ≤
              (γ / 4) * hKs.eigenvalues r := by
            have hlhs : (γ / (hKs.eigenvalues r + γ) * hKs.eigenvalues r) ^ 2 =
                (γ ^ 2 * hKs.eigenvalues r ^ 2) / (hKs.eigenvalues r + γ) ^ 2 := by
              field_simp [hden_pos.ne']
            rw [hlhs, div_le_iff₀ (sq_pos_of_pos hden_pos)]
            have h4 : 4 * hKs.eigenvalues r * γ ≤ (hKs.eigenvalues r + γ) ^ 2 := by
              nlinarith [sq_nonneg (hKs.eigenvalues r - γ)]
            nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hlam_nn hγ_pos.le)]
          calc (γ / (hKs.eigenvalues r + γ) * hKs.eigenvalues r * w r) ^ 2
              = (γ / (hKs.eigenvalues r + γ) * hKs.eigenvalues r) ^ 2 * w r ^ 2 := by ring
            _ ≤ ((γ / 4) * hKs.eigenvalues r) * w r ^ 2 :=
                mul_le_mul_of_nonneg_right hkey (sq_nonneg _)
            _ = (γ / 4 / (n : ℝ)) * ((n : ℝ) * (hKs.eigenvalues r * w r ^ 2)) := by
                field_simp [hn_real.ne']
    calc (n : ℝ) ^ 2 * ∑ r : Fin n, c_vec r ^ 2
        ≤ (n : ℝ) ^ 2 * ∑ r : Fin n,
            ((max γ 0 / 4) / (n : ℝ)) * ((n : ℝ) * (hKs.eigenvalues r * w r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hc_le r) (sq_nonneg _)
      _ = (n : ℝ) * (max γ 0 / 4) * ((n : ℝ) * dotProduct α (K *ᵥ α)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← hquad_w]
          field_simp [hn_real.ne']
      _ ≤ (n : ℝ) * (max γ 0 / 4) * ‖β‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left hu_le ?_
          positivity
  let b_X := (exists_hilbertBasis ℝ H_X).choose_spec.choose
  let b_Z := (exists_hilbertBasis ℝ H_Z).choose_spec.choose
  have ⟨hsum_adj, hval_adj, _⟩ := eq18_hsNorm_sq_double_tsum S b_Z b_X
  let Δ_vec : Fin n → H_X := fun i ↦
    S.op (z i) - ∑ j : Fin n, ridgeHatMatrix K γ i j • S.op (z j)
  have hparseval_i : ∀ i : Fin n,
      HasSum (fun k ↦ ⟪Δ_vec i, b_X k⟫_ℝ ^ 2) (‖Δ_vec i‖ ^ 2) := fun i ↦ by
    simpa only [real_inner_comm (Δ_vec i) (b_X _), ← sq, real_inner_self_eq_norm_sq] using
      b_X.hasSum_inner_mul_inner (Δ_vec i) (Δ_vec i)
  have hhas_sum : HasSum (fun k ↦ ∑ i : Fin n, ⟪Δ_vec i, b_X k⟫_ℝ ^ 2)
      (∑ i : Fin n, ‖Δ_vec i‖ ^ 2) :=
    hasSum_sum fun i _ ↦ hparseval_i i
  have hinner_adj : ∀ i k,
      ⟪Δ_vec i, b_X k⟫_ℝ =
        ⟪z i, ContinuousLinearMap.adjoint S.op (b_X k)⟫_ℝ -
          ∑ j : Fin n, ridgeHatMatrix K γ i j *
            ⟪z j, ContinuousLinearMap.adjoint S.op (b_X k)⟫_ℝ := fun i k ↦ by
    have hadj : ∀ w : H_Z, ⟪S.op w, b_X k⟫_ℝ = ⟪w, ContinuousLinearMap.adjoint S.op (b_X k)⟫_ℝ :=
      fun w ↦ by rw [real_inner_comm, ← adjoint_inner_left, real_inner_comm]
    dsimp only [Δ_vec]
    rw [inner_sub_left, sum_inner, hadj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hadj]
  have hrhs_has : HasSum
      (fun k ↦ (n : ℝ) * (max γ 0 / 4) * ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2)
      ((n : ℝ) * (max γ 0 / 4) * ‖S‖ ^ 2) := by
    rw [← hval_adj]
    exact hsum_adj.hasSum.mul_left ((n : ℝ) * (max γ 0 / 4))
  refine hasSum_le (fun k ↦ ?_) hhas_sum hrhs_has
  simp_rw [hinner_adj]
  exact hscalar_bias (ContinuousLinearMap.adjoint S.op (b_X k))

private lemma condExp_self_given_sample_Z_of_indep {Ω H_X H_Z : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace H_X] [mZ : MeasurableSpace H_Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z}
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P)
    (n : ℕ) (i : Fin n) {φ : H_X × H_Z → ℝ} (hφ : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X_seq i ω, Z_seq i ω)) P) :
    P[(fun ω ↦ φ (X_seq i ω, Z_seq i ω)) |
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance] =ᵐ[P]
      P[(fun ω ↦ φ (X_seq i ω, Z_seq i ω)) | mZ.comap (Z_seq i)] := by
  let Z_vec : Ω → Fin n → H_Z := fun ω k ↦ Z_seq k ω
  have hZ_vec : Measurable Z_vec := Measurable.of_eval fun k : Fin n ↦ hZ k
  have hmZn : MeasurableSpace.comap Z_vec inferInstance ≤ m₀ := hZ_vec.comap_le
  have hmZi_le_mZn : mZ.comap (Z_seq i) ≤ MeasurableSpace.comap Z_vec inferInstance := by
    have heq : Z_seq i = (fun v : Fin n → H_Z ↦ v i) ∘ Z_vec := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  let g_ce : Ω → ℝ := P[(fun ω ↦ φ (X_seq i ω, Z_seq i ω)) | mZ.comap (Z_seq i)]
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance] g_ce :=
    stronglyMeasurable_condExp.mono hmZi_le_mZn
  have hg_int : Integrable g_ce P := integrable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZn hφ_int (fun _ _ _ ↦ hg_int.integrableOn) ?_
    hg_sm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨S, hS, rfl⟩
  have hrect_ind : ∀ {m : ℕ} {f₁ f₂ : Ω → ℝ}, Integrable f₁ P → Integrable f₂ P →
      (Zf : Fin m → Ω → H_Z) → (∀ k, Measurable (Zf k)) →
      (∀ E : Fin m → Set H_Z, (∀ k, MeasurableSet (E k)) →
        ∫ ω in (⋂ k : Fin m, Zf k ⁻¹' E k), f₁ ω ∂P =
          ∫ ω in (⋂ k : Fin m, Zf k ⁻¹' E k), f₂ ω ∂P) →
      ∀ U : Set (Fin m → H_Z), MeasurableSet U →
        ∫ ω in (fun ω k ↦ Zf k ω) ⁻¹' U, f₁ ω ∂P =
          ∫ ω in (fun ω k ↦ Zf k ω) ⁻¹' U, f₂ ω ∂P := by
    intro m
    induction m with
    | zero =>
        intro f₁ f₂ _ _ Zf _ hrect U _
        let z₀ : Fin 0 → H_Z := Fin.elim0
        by_cases hz₀ : z₀ ∈ U
        · have hp : (fun ω (k : Fin 0) ↦ Zf k ω) ⁻¹' U = Set.univ := by
            ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; convert hz₀
          have hi : (⋂ k : Fin 0, Zf k ⁻¹' Set.univ) = Set.univ := by simp
          rw [hp, ← hi]; exact hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
        · have hp : (fun ω (k : Fin 0) ↦ Zf k ω) ⁻¹' U = ∅ := by
            ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hm; apply hz₀; convert hm
          simp [hp]
    | succ m ih =>
        intro f₁ f₂ hf₁ hf₂ Zf hZf hrect U hU
        let e : (Fin (m + 1) → H_Z) ≃ᵐ H_Z × (Fin m → H_Z) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ H_Z) 0
        let Ψ : Ω → H_Z × (Fin m → H_Z) := fun ω ↦ (Zf 0 ω, fun j : Fin m ↦ Zf j.succ ω)
        have hΨ : Measurable Ψ := (hZf 0).prodMk (Measurable.of_eval fun j : Fin m ↦ hZf j.succ)
        have hpre : (fun ω k ↦ Zf k ω) ⁻¹' U = Ψ ⁻¹' (e.symm ⁻¹' U) := by
          ext ω; simp only [Set.mem_preimage]
          have he : e.symm (Ψ ω) = fun k ↦ Zf k ω := by
            apply e.injective; rw [e.apply_symm_apply]; rfl
          rw [he]
        rw [hpre]
        refine MeasurableSpace.induction_on_inter
          (C := fun V _ ↦ ∫ ω in Ψ ⁻¹' V, f₁ ω ∂P = ∫ ω in Ψ ⁻¹' V, f₂ ω ∂P)
          generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ (e.symm ⁻¹' U)
          (e.symm.measurable hU)
        · rintro _ ⟨E₀, hE₀, T, hT, rfl⟩
          have hA₀ : MeasurableSet (Zf 0 ⁻¹' E₀) := hZf 0 hE₀
          have hrw : ∀ (B : Set Ω), MeasurableSet B → ∀ (h : Ω → ℝ),
              ∫ ω in (Zf 0 ⁻¹' E₀) ∩ B, h ω ∂P = ∫ ω in B, (Zf 0 ⁻¹' E₀).indicator h ω ∂P :=
            fun B _ h ↦ by rw [← Measure.restrict_restrict hA₀, integral_indicator hA₀]
          have hT_m : MeasurableSet ((fun ω (j : Fin m) ↦ Zf j.succ ω) ⁻¹' T) :=
            (Measurable.of_eval fun j : Fin m ↦ hZf j.succ) hT
          have hrect_pre : Ψ ⁻¹' (E₀ ×ˢ T) =
              (Zf 0 ⁻¹' E₀) ∩ ((fun ω (j : Fin m) ↦ Zf j.succ ω) ⁻¹' T) := rfl
          rw [hrect_pre, hrw _ hT_m f₁, hrw _ hT_m f₂]
          refine ih (hf₁.indicator hA₀) (hf₂.indicator hA₀) (fun j ↦ Zf j.succ)
            (fun j ↦ hZf j.succ) (fun E' hE' ↦ ?_) T hT
          have hi_m : MeasurableSet (⋂ j : Fin m, Zf j.succ ⁻¹' E' j) :=
            MeasurableSet.iInter fun j ↦ hZf j.succ (hE' j)
          rw [← hrw _ hi_m f₁, ← hrw _ hi_m f₂]
          have hinter : (Zf 0 ⁻¹' E₀) ∩ (⋂ j : Fin m, Zf j.succ ⁻¹' E' j) =
              ⋂ k : Fin (m + 1), Zf k ⁻¹' Fin.cases E₀ E' k := by
            ext ω; simp [Fin.forall_fin_succ]
          rw [hinter]
          exact hrect (Fin.cases E₀ E') (fun k ↦ Fin.cases hE₀ hE' k)
        · intro V hV ihV
          have hV_m : MeasurableSet (Ψ ⁻¹' V) := hΨ hV
          have huniv : ∫ ω, f₁ ω ∂P = ∫ ω, f₂ ω ∂P := by
            have hi : (⋂ k : Fin (m + 1), Zf k ⁻¹' Set.univ) = Set.univ := by simp
            simpa only [hi, Measure.restrict_univ] using
              hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
          have hc1 := integral_add_compl hV_m hf₁
          have hc2 := integral_add_compl hV_m hf₂
          change ∫ ω in (Ψ ⁻¹' V)ᶜ, f₁ ω ∂P = ∫ ω in (Ψ ⁻¹' V)ᶜ, f₂ ω ∂P
          linarith
        · intro V hdisj hV ihV
          rw [Set.preimage_iUnion,
            integral_iUnion (fun r ↦ hΨ (hV r)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
              hf₁.integrableOn,
            integral_iUnion (fun r ↦ hΨ (hV r)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
              hf₂.integrableOn]
          exact tsum_congr ihV
  refine hrect_ind hg_int hφ_int (fun k ↦ Z_seq k) (fun k ↦ hZ k) (fun E hE ↦ ?_) S hS
  let S₁ : Finset ℕ := {i.1}
  let S₂ : Finset ℕ := (Finset.range n).erase i.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
  have hind_split := hindep.indepFun_finset S₁ S₂ hdisj (fun k ↦ (hX k).prodMk (hZ k))
  let χ_rest : Ω → ℝ := fun ω ↦
    ∏ k ∈ Finset.univ.erase i, (Z_seq k ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hχ_eq : χ_rest = (fun w : (b : S₂) → H_X × H_Z ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2 else 1) ∘
      (fun ω (b : S₂) ↦ (X_seq b.1 ω, Z_seq b.1 ω)) := by
    ext ω; dsimp only [χ_rest, Function.comp_apply]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_S₂ : k.1 ∈ S₂ := Finset.mem_erase.2
      ⟨fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h), Finset.mem_range.2 k.2⟩
    simp only [hk_S₂, ↓reduceDIte]
    by_cases hm : Z_seq k ω ∈ E k <;> simp [Set.mem_preimage, hm]
  have hχ_map_m : Measurable (fun w : (b : S₂) → H_X × H_Z ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2
        else (1 : ℝ)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    by_cases hk : k.1 ∈ S₂
    · simp only [hk, ↓reduceDIte]
      have hp : Measurable (fun w : (b : S₂) → H_X × H_Z ↦ w ⟨k.1, hk⟩) :=
        measurable_pi_apply (⟨k.1, hk⟩ : S₂)
      exact (measurable_const.indicator (hE k)).comp (measurable_snd.comp hp)
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hχ_int : Integrable χ_rest P :=
    Integrable.of_bound
      (hχ_eq ▸ (hχ_map_m.comp
        (Measurable.of_eval fun b : S₂ ↦ (hX b.1).prodMk (hZ b.1))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [χ_rest]
        by_cases hall : ∀ k ∈ Finset.univ.erase i, Z_seq k ω ∈ E k
        · rw [Finset.prod_eq_one fun (k : Fin n) hk ↦
            Set.indicator_of_mem (s := Z_seq k.1 ⁻¹' E k) (hall k hk) _, abs_one]
        · push Not at hall; obtain ⟨k, hk, hnk⟩ := hall
          rw [Finset.prod_eq_zero hk (Set.indicator_of_notMem (s := Z_seq k.1 ⁻¹' E k) hnk _),
            abs_zero]
          exact zero_le_one)
  have hfactor : ∀ (ψ : Ω → ℝ), Integrable ψ P →
      MeasurableSpace.comap ψ inferInstance ≤
        MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance →
      ∫ ω in (⋂ k : Fin n, Z_seq k ⁻¹' E k), ψ ω ∂P =
        (∫ ω in Z_seq i ⁻¹' E i, ψ ω ∂P) * ∫ ω, χ_rest ω ∂P := by
    intro ψ hψ_int hψ_le
    have hi_m : MeasurableSet (⋂ k : Fin n, Z_seq k ⁻¹' E k) :=
      MeasurableSet.iInter fun k : Fin n ↦ hZ k (hE k)
    rw [← integral_indicator hi_m]
    have hind_prod : ((⋂ k : Fin n, Z_seq k ⁻¹' E k).indicator ψ) =
        fun ω ↦ ((Z_seq i ⁻¹' E i).indicator ψ ω) * χ_rest ω := by
      ext ω
      by_cases hall : ∀ k : Fin n, Z_seq k ω ∈ E k
      · have hmem : ω ∈ ⋂ k : Fin n, Z_seq k ⁻¹' E k := Set.mem_iInter.2 hall
        have hχ1 : χ_rest ω = 1 := Finset.prod_eq_one fun k _ ↦
          Set.indicator_of_mem (s := Z_seq k ⁻¹' E k) (hall k) _
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (s := Z_seq i ⁻¹' E i) (hall i),
          hχ1, mul_one]
      · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
        rw [Set.indicator_of_notMem (s := ⋂ k : Fin n, Z_seq k ⁻¹' E k)
          (fun h ↦ hk₀ (Set.mem_iInter.1 h k₀))]
        by_cases hki : k₀ = i
        · subst hki; rw [Set.indicator_of_notMem (s := Z_seq k₀ ⁻¹' E k₀) hk₀, zero_mul]
        · have hχ0 : χ_rest ω = 0 := Finset.prod_eq_zero
            (Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩)
            (Set.indicator_of_notMem (s := Z_seq k₀ ⁻¹' E k₀) hk₀ _)
          rw [hχ0, mul_zero]
    rw [hind_prod]
    have hind_m : Indep
        (MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance)
        (MeasurableSpace.comap (fun ω (b : S₂) ↦ (X_seq b.1 ω, Z_seq b.1 ω)) inferInstance) P :=
      hind_split
    have hEi_m₁ : MeasurableSet[MeasurableSpace.comap
        (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance] (Z_seq i ⁻¹' E i) := by
      let a₀ : S₁ := ⟨i.1, Finset.mem_singleton_self i.1⟩
      have heq : Z_seq i ⁻¹' E i =
          (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) ⁻¹'
            ((fun u : (a : S₁) → H_X × H_Z ↦ (u a₀).2) ⁻¹' E i) := rfl
      rw [heq]
      exact ⟨_, (measurable_snd.comp (measurable_pi_apply a₀)) (hE i), rfl⟩
    have hψ_ind_le : MeasurableSpace.comap ((Z_seq i ⁻¹' E i).indicator ψ) inferInstance ≤
        MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance := by
      rintro _ ⟨B, hB, rfl⟩
      have hψB : MeasurableSet[MeasurableSpace.comap
          (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance] (ψ ⁻¹' B) :=
        hψ_le _ ⟨B, hB, rfl⟩
      by_cases h0B : (0 : ℝ) ∈ B
      · have hpre : ((Z_seq i ⁻¹' E i).indicator ψ) ⁻¹' B =
            ((Z_seq i ⁻¹' E i) ∩ (ψ ⁻¹' B)) ∪ (Z_seq i ⁻¹' E i)ᶜ := by
          ext ω; by_cases hω : ω ∈ Z_seq i ⁻¹' E i <;> simp [hω, h0B]
        rw [hpre]
        exact (hEi_m₁.inter hψB).union hEi_m₁.compl
      · have hpre : ((Z_seq i ⁻¹' E i).indicator ψ) ⁻¹' B =
            (Z_seq i ⁻¹' E i) ∩ (ψ ⁻¹' B) := by
          ext ω; by_cases hω : ω ∈ Z_seq i ⁻¹' E i <;> simp [hω, h0B]
        rw [hpre]
        exact hEi_m₁.inter hψB
    have hχ_le : MeasurableSpace.comap χ_rest inferInstance ≤
        MeasurableSpace.comap (fun ω (b : S₂) ↦ (X_seq b.1 ω, Z_seq b.1 ω)) inferInstance := by
      rw [hχ_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hχ_map_m.comap_le
    have hind_ind : IndepFun ((Z_seq i ⁻¹' E i).indicator ψ) χ_rest P :=
      (Indep_iff _ _ P).2 fun t1 t2 ht1 ht2 ↦
        (Indep_iff _ _ P).1 hind_m t1 t2 (hψ_ind_le t1 ht1) (hχ_le t2 ht2)
    simpa only [ContinuousLinearMap.mul_apply', integral_indicator (hZ i (hE i))] using
      hind_ind.integral_bilin (hψ_int.indicator (hZ i (hE i))) hχ_int
        (ContinuousLinearMap.mul ℝ ℝ)
  have hmZi_le_m₁ : mZ.comap (Z_seq i) ≤
      MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance := by
    let a₀ : S₁ := ⟨i.1, Finset.mem_singleton_self i.1⟩
    have heq : Z_seq i = (fun u : (a : S₁) → H_X × H_Z ↦ (u a₀).2) ∘
        (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_snd.comp (measurable_pi_apply a₀)).comap_le
  have hg_le_m₁ : MeasurableSpace.comap g_ce inferInstance ≤
      MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance :=
    (stronglyMeasurable_condExp (m := mZ.comap (Z_seq i))).measurable.comap_le.trans hmZi_le_m₁
  have hφ_le_m₁ : MeasurableSpace.comap (fun ω ↦ φ (X_seq i ω, Z_seq i ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) inferInstance := by
    let a₀ : S₁ := ⟨i.1, Finset.mem_singleton_self i.1⟩
    have heq : (fun ω ↦ φ (X_seq i ω, Z_seq i ω)) =
        (fun u : (a : S₁) → H_X × H_Z ↦ φ (u a₀)) ∘
          (fun ω (a : S₁) ↦ (X_seq a.1 ω, Z_seq a.1 ω)) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hφ.comp (measurable_pi_apply a₀)).comap_le
  rw [hfactor g_ce hg_int hg_le_m₁, hfactor _ hφ_int hφ_le_m₁]
  congr 1
  exact setIntegral_condExp (hZ i).comap_le hφ_int ⟨E i, hE i, rfl⟩

private lemma condExp_zero_vec_given_sample_Z {Ω H_X H_Z : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z} (S : HSOp H_Z H_X)
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P)
    (hε_int : ∀ k, Integrable (fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) P)
    (hε_ce : ∀ k, P[(fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (n : ℕ) (i : Fin n) :
    P[(fun ω ↦ X_seq i ω - S.op (Z_seq i ω)) |
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance] =ᵐ[P] 0 := by
  obtain ⟨w_set, _, ⟨b_X⟩⟩ := exists_hilbertBasis_embedding_nat H_X
  have : Countable w_set := countable_hilbertBasis_index b_X
  have hmZn : MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance ≤ m₀ :=
    (Measurable.of_eval fun k : Fin n ↦ hZ k).comap_le
  let ε_i := fun ω ↦ X_seq i ω - S.op (Z_seq i ω)
  have hcoord : ∀ e : w_set,
      ∀ᵐ ω ∂P,
        ⟪b_X e,
          P[ε_i | MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance] ω⟫_ℝ =
          0 := fun e ↦ by
    have hpull_Zn := lemma11_condExp_inner_pull_out P hmZn
      (X := fun _ ↦ b_X e) (Y := ε_i) stronglyMeasurable_const (hε_int i)
      (by simpa only [b_X.orthonormal.1 e, one_mul] using (hε_int i).norm)
    have hpull_Zi := lemma11_condExp_inner_pull_out P (hZ i).comap_le
      (X := fun _ ↦ b_X e) (Y := ε_i) stronglyMeasurable_const (hε_int i)
      (by simpa only [b_X.orthonormal.1 e, one_mul] using (hε_int i).norm)
    let φ_e : H_X × H_Z → ℝ := fun p ↦ ⟪b_X e, p.1 - S.op p.2⟫_ℝ
    have hφ_m : Measurable φ_e :=
      ((continuous_inner (𝕜 := ℝ)).comp
        (continuous_const.prodMk (continuous_fst.sub (S.op.continuous.comp continuous_snd))))
        |>.measurable
    have hφ_int : Integrable (fun ω ↦ φ_e (X_seq i ω, Z_seq i ω)) P :=
      (innerSL ℝ (b_X e)).integrable_comp (hε_int i)
    have hself := condExp_self_given_sample_Z_of_indep hX hZ hindep n i hφ_m hφ_int
    filter_upwards [hpull_Zn, hself, hpull_Zi, hε_ce i] with ω h1 h2 h3 h4
    rw [← h1]
    exact (h2.trans h3).trans (by rw [h4, Pi.zero_apply, inner_zero_right])
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  rw [Pi.zero_apply]
  refine b_X.repr.injective (lp.ext (funext fun e ↦ ?_))
  rw [b_X.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hω e

theorem condExp_inner_ne_given_sample_Z {Ω H_X H_Z : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z} (S : HSOp H_Z H_X)
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P)
    (hε_lp2 : ∀ k, MemLp (fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) 2 P)
    (hε_ce : ∀ k, P[(fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P[(fun ω ↦ ⟪X_seq i ω - S.op (Z_seq i ω), X_seq j ω - S.op (Z_seq j ω)⟫_ℝ) |
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance] =ᵐ[P] 0 := by
  let zero_seq : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hindep3 : iIndepFun (fun k ω ↦ (zero_seq k ω, X_seq k ω, Z_seq k ω)) P :=
    hindep.comp (fun _ p ↦ ((0 : ℝ), p.1, p.2))
      (fun _ ↦ measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hCI0 : ∀ k, CondIndepRV P (zero_seq k) (X_seq k) (Z_seq k) := fun k ↦ by
    intro f g _ _ _ _
    have hmZk : mZ.comap (Z_seq k) ≤ m₀ := (hZ k).comap_le
    dsimp only [zero_seq]
    have hsm : P[(fun ω ↦ f 0 * g (X_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P]
        (f 0) • P[(fun ω ↦ g (X_seq k ω)) | mZ.comap (Z_seq k)] :=
      condExp_smul (f 0) (fun ω ↦ g (X_seq k ω)) (mZ.comap (Z_seq k))
    have hc : P[(fun _ : Ω ↦ f 0) | mZ.comap (Z_seq k)] = fun _ ↦ f 0 :=
      condExp_const hmZk (f 0)
    filter_upwards [hsm] with ω hω
    rw [hω, hc, Pi.smul_apply, smul_eq_mul]
  have hm_eq :
      MeasurableSpace.comap (fun ω (k : Fin n) ↦ (zero_seq k ω, Z_seq k ω)) inferInstance =
        MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k ω) inferInstance := by
    apply le_antisymm
    · have hfn : (fun ω (k : Fin n) ↦ (zero_seq k ω, Z_seq k ω)) =
          (fun (v : Fin n → H_Z) (k : Fin n) ↦ ((0 : ℝ), v k)) ∘
            (fun ω (k : Fin n) ↦ Z_seq k ω) := rfl
      have hm1 : Measurable (fun (v : Fin n → H_Z) (k : Fin n) ↦ ((0 : ℝ), v k)) :=
        Measurable.of_eval fun k : Fin n ↦ measurable_const.prodMk (measurable_pi_apply k)
      rw [hfn, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm1.comap_le
    · have hfn : (fun ω (k : Fin n) ↦ Z_seq k ω) =
          (fun (v : Fin n → ℝ × H_Z) (k : Fin n) ↦ (v k).2) ∘
            (fun ω (k : Fin n) ↦ (zero_seq k ω, Z_seq k ω)) := rfl
      have hm2 : Measurable (fun (v : Fin n → ℝ × H_Z) (k : Fin n) ↦ (v k).2) :=
        Measurable.of_eval fun k : Fin n ↦ measurable_snd.comp (measurable_pi_apply k)
      rw [hfn, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm2.comap_le
  rw [← hm_eq]
  exact condExp_inner_ne_given_sample_XZ (fun _ ↦ measurable_const) hX hZ S.op.continuous.measurable
    hindep3 hCI0 hε_lp2 hε_ce n hij

/-- **Lemma 17, Data-Driven Closed-Ray Form (`lem:deterministic-regression-mse-bound`,
`article.tex:3365–3451`)**: for any Borel-measurable data-driven regularisation parameter
$\tilde{\gamma} : \mathcal{H}_Z^n \to [0, \infty)$ (covering both deterministic $\gamma > 0$ and
the closed-ray GCV selector $\hat{\gamma} = \mathrm{ridgeGCVGamma} \circ \mathrm{normGramMatrix}$,
including $\tilde{\gamma} = 0$), independent observations $(X_k, Z_k)_{k \in \mathbb{N}}$ with
$Z_k, \varepsilon_k := X_k - \mathscr{S}(Z_k) \in L^2(P)$, $\mathbb{E}[\varepsilon_k \mid Z_k]
=^{\mathrm{a.s.}} 0$, and $\mathbb{E}[\lVert \varepsilon_k \rVert^2 \mid Z_k] \le^{\mathrm{a.s.}}
\sigma^2$, the conditional in-sample MSPE given $Z^{(n)} = (Z_1, \dots, Z_n)$ satisfies almost
surely:
\[
  \frac{1}{n} \mathbb{E}\left[\sum_{i=1}^n \lVert \mathscr{S}(Z_i) -
    \hat{f}_{\tilde{\gamma}(Z^{(n)})}(Z_i) \rVert^2 \,\middle|\, Z^{(n)}\right] \le
    \begin{cases}
      \sigma^2 \frac{|\{i : \hat{\mu}_i > 0\}|}{n} & (\tilde{\gamma}(Z^{(n)}) = 0), \\
      \frac{\sigma^2}{\tilde{\gamma}(Z^{(n)}) n} \sum_{i=1}^n
        \min(\hat{\mu}_i / 4, \tilde{\gamma}(Z^{(n)})) +
        \lVert \mathscr{S} \rVert_{\mathrm{HS}}^2 \frac{\tilde{\gamma}(Z^{(n)})}{4}
        & (\tilde{\gamma}(Z^{(n)}) > 0),
    \end{cases}
\]
where $(\hat{\mu}_i)_{i=1}^n$ are the ordered eigenvalues of the normalized Gram matrix
$K_{ij} = \langle Z_i, Z_j \rangle / n$. -/
theorem lemma17_ridge_conditional_mspe_data_driven {Ω H_Z H_X : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z} (S : HSOp H_Z H_X)
    {σ_sq : ℝ} (hσ_nn : 0 ≤ σ_sq)
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P)
    (hZ_lp2 : ∀ k, MemLp (Z_seq k) 2 P)
    (hε_lp2 : ∀ k, MemLp (fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) 2 P)
    (hε_ce : ∀ k, P[(fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (hε_var : ∀ k, P[(fun ω ↦ ‖X_seq k ω - S.op (Z_seq k ω)‖ ^ 2) | mZ.comap (Z_seq k)] ≤ᵐ[P]
      fun _ ↦ σ_sq)
    {n : ℕ} {γ_sel : (Fin n → H_Z) → ℝ} (hγ_meas : Measurable γ_sel)
    (hγ_nn : ∀ z, 0 ≤ γ_sel z) :
    let Z_vec : Ω → Fin n → H_Z := fun ω i ↦ Z_seq i ω
    P[(fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖S.op (Z_seq i ω) -
          ridgeFitted (Z_vec ω) (fun j ↦ X_seq j ω) (γ_sel (Z_vec ω)) i‖ ^ 2) |
        MeasurableSpace.comap Z_vec inferInstance] ≤ᵐ[P]
      fun ω ↦
        let K := normGramMatrix (Z_vec ω)
        let γ := γ_sel (Z_vec ω)
        if γ ≤ 0 then
          σ_sq * (((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig K i).card : ℝ) / (n : ℝ))
        else
          (σ_sq / γ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ) +
            ‖S‖ ^ 2 * (γ / 4) := by
  intro Z_vec
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, _root_.inv_zero, zero_mul, div_zero, mul_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [Pi.zero_apply]
    by_cases hle : γ_sel (Z_vec ω) ≤ 0
    · simp [hle]
    · have hp : 0 < γ_sel (Z_vec ω) := not_le.1 hle
      simp only [hle, ↓reduceIte, zero_add]
      positivity
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hmZn : MeasurableSpace.comap Z_vec inferInstance ≤ m₀ :=
    (Measurable.of_eval fun k : Fin n ↦ hZ k).comap_le
  let ε_k : Fin n → Ω → H_X := fun j ω ↦ X_seq j ω - S.op (Z_seq j ω)
  let H_entry : Fin n → Fin n → Ω → ℝ := fun i j ω ↦
    ridgeHatMatrix (normGramMatrix (Z_vec ω)) (γ_sel (Z_vec ω)) i j
  have hH_entry_sm : ∀ i j : Fin n,
      StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance] (H_entry i j) := fun i j ↦ by
    have hm1 : Measurable (fun z : Fin n → H_Z ↦
        ridgeHatMatrix (normGramMatrix z) (γ_sel z) i j) :=
      (measurable_ridgeHatMatrix_normGram_entry i j).comp (measurable_id.prodMk hγ_meas)
    exact (hm1.comp (comap_measurable Z_vec)).stronglyMeasurable
  have hH_bd : ∀ ω i j, |H_entry i j ω| ≤ 1 := fun ω i j ↦
    ridgeHatMatrix_entry_abs_le_one (normGramMatrix_posSemidef (Z_vec ω)) (γ_sel (Z_vec ω)) i j
  let b_i : Fin n → Ω → H_X := fun i ω ↦
    S.op (Z_seq i ω) - ∑ j : Fin n, H_entry i j ω • S.op (Z_seq j ω)
  have hb_sm : ∀ i : Fin n,
      StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance] (b_i i) := fun i ↦ by
    have hSZ : ∀ j : Fin n,
        StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance]
          (fun ω ↦ S.op (Z_seq j ω)) := fun j ↦ by
      have hpj : Measurable (fun z : Fin n → H_Z ↦ z j) := measurable_pi_apply j
      exact ((S.op.continuous.measurable.comp hpj).comp (comap_measurable Z_vec)).stronglyMeasurable
    have hsum_eq : (fun ω ↦ ∑ j : Fin n, H_entry i j ω • S.op (Z_seq j ω)) =
        ∑ j : Fin n, (H_entry i j • fun ω ↦ S.op (Z_seq j ω)) := by
      ext ω; simp [Finset.sum_apply]
    have hbi_eq : b_i i = (fun ω ↦ S.op (Z_seq i ω)) -
        ∑ j : Fin n, (H_entry i j • fun ω ↦ S.op (Z_seq j ω)) := by
      ext ω; simp [b_i, Finset.sum_apply]
    rw [hbi_eq]
    exact (hSZ i).sub (Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (hH_entry_sm i j).smul (hSZ j))
  have hb_lp2 : ∀ i : Fin n, MemLp (b_i i) 2 P := fun i ↦ by
    refine (S.op.comp_memLp' (hZ_lp2 i)).sub (memLp_finsetSum Finset.univ fun j _ ↦ ?_)
    have hSZ_j : MemLp (fun ω ↦ S.op (Z_seq j ω)) 2 P := S.op.comp_memLp' (hZ_lp2 j)
    have hasm := ((hH_entry_sm i j).mono hmZn).aestronglyMeasurable.smul hSZ_j.aestronglyMeasurable
    refine MemLp.mono' hSZ_j.norm hasm (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hH_bd ω i j)
  let e_i : Fin n → Ω → H_X := fun i ω ↦ ∑ j : Fin n, H_entry i j ω • ε_k j ω
  have hdecomp : ∀ ω,
      (n : ℝ)⁻¹ * (∑ i : Fin n,
          ‖S.op (Z_seq i ω) -
            ridgeFitted (Z_vec ω) (fun j ↦ X_seq j ω) (γ_sel (Z_vec ω)) i‖ ^ 2) =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ‖b_i i ω‖ ^ 2) -
          (2 * (n : ℝ)⁻¹) * (∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) +
          (n : ℝ)⁻¹ * (∑ j : Fin n, ∑ l : Fin n,
            (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) := fun ω ↦ by
    have hpt : ∀ i : Fin n,
        S.op (Z_seq i ω) - ridgeFitted (Z_vec ω) (fun j ↦ X_seq j ω) (γ_sel (Z_vec ω)) i =
          b_i i ω - e_i i ω := fun i ↦ by
      dsimp only [ridgeFitted, b_i, e_i, H_entry, ε_k]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    simp_rw [hpt]
    have hsq : ∀ i : Fin n, ‖b_i i ω - e_i i ω‖ ^ 2 =
        ‖b_i i ω‖ ^ 2 - 2 * (∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) +
          (∑ j : Fin n, ∑ l : Fin n,
            (H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) :=
      fun i ↦ by
        rw [@norm_sub_sq_real H_X]
        have hcr : ⟪b_i i ω, e_i i ω⟫_ℝ =
            ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ := by
          dsimp only [e_i]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hnorm_e : ‖e_i i ω‖ ^ 2 =
            ∑ j : Fin n, ∑ l : Fin n,
              (H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ := by
          dsimp only [e_i]
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          ring
        rw [hcr, hnorm_e]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          (H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) =
        ∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    ring
  have hbias_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b_i i ω‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (hb_lp2 i).integrable_norm_pow (by norm_num)).const_mul _
  have hbias_sm : StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance]
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b_i i ω‖ ^ 2) := by
    have heq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b_i i ω‖ ^ 2) =
        (fun _ ↦ (n : ℝ)⁻¹) * ∑ i : Fin n, (fun ω ↦ ‖b_i i ω‖) ^ 2 := by
      ext ω; simp [Finset.sum_apply]
    rw [heq]
    exact stronglyMeasurable_const.mul
      (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ (hb_sm i).norm.pow 2)
  have hcross_ij_int : ∀ i j : Fin n,
      Integrable (fun ω ↦ ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) P := fun i j ↦ by
    have hw_lp2 : MemLp (fun ω ↦ H_entry i j ω • b_i i ω) 2 P := by
      have hasm := ((hH_entry_sm i j).mono hmZn).aestronglyMeasurable.smul
        (hb_lp2 i).aestronglyMeasurable
      refine MemLp.mono' (hb_lp2 i).norm hasm (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hH_bd ω i j)
    have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hw_lp2.aestronglyMeasurable.prodMk (hε_lp2 j).aestronglyMeasurable)
    exact (hw_lp2.norm.integrable_mul (hε_lp2 j).norm).mono' hasm
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hcross_ij_ce : ∀ i j : Fin n,
      P[(fun ω ↦ ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) |
        MeasurableSpace.comap Z_vec inferInstance] =ᵐ[P] 0 := fun i j ↦ by
    have hw_lp2 : MemLp (fun ω ↦ H_entry i j ω • b_i i ω) 2 P := by
      have hasm := ((hH_entry_sm i j).mono hmZn).aestronglyMeasurable.smul
        (hb_lp2 i).aestronglyMeasurable
      refine MemLp.mono' (hb_lp2 i).norm hasm (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hH_bd ω i j)
    have hpull := lemma11_condExp_inner_pull_out P hmZn ((hH_entry_sm i j).smul (hb_sm i))
      ((hε_lp2 j).integrable one_le_two) (hw_lp2.norm.integrable_mul (hε_lp2 j).norm)
    have h0 := condExp_zero_vec_given_sample_Z S hX hZ hindep
      (fun k ↦ (hε_lp2 k).integrable one_le_two) hε_ce n j
    filter_upwards [hpull, h0] with ω h1 h2
    exact h1.trans (by rw [h2, Pi.zero_apply, inner_zero_right]; rfl)
  have hvar_jl_int : ∀ j l : Fin n,
      Integrable
        (fun ω ↦ (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) P :=
    fun j l ↦ by
      have hε_jl : Integrable (fun ω ↦ ⟪ε_k j ω, ε_k l ω⟫_ℝ) P := by
        have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hε_lp2 j).aestronglyMeasurable.prodMk (hε_lp2 l).aestronglyMeasurable)
        exact ((hε_lp2 j).norm.integrable_mul (hε_lp2 l).norm).mono' hasm
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hcoef_sm : StronglyMeasurable[m₀]
          (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) := by
        have heq : (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) =
            ∑ i : Fin n, (H_entry i j * H_entry i l) := by
          ext ω; simp [Finset.sum_apply]
        rw [heq]
        exact (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
          (hH_entry_sm i j).mul (hH_entry_sm i l)).mono hmZn
      refine (hε_jl.norm.const_mul (n : ℝ)).mono'
        (hcoef_sm.aestronglyMeasurable.mul hε_jl.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      change ‖(∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ‖ ≤
        (n : ℝ) * ‖⟪ε_k j ω, ε_k l ω⟫_ℝ‖
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul ?_ le_rfl (abs_nonneg _) (by positivity)
      calc |∑ i : Fin n, H_entry i j ω * H_entry i l ω|
          ≤ ∑ i : Fin n, |H_entry i j ω * H_entry i l ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hH_bd ω i j) (hH_bd ω i l) (abs_nonneg _) zero_le_one).trans_eq
              (mul_one 1)
        _ = (n : ℝ) := by simp
  have hvar_jl_ce : ∀ j l : Fin n,
      P[(fun ω ↦ (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) |
        MeasurableSpace.comap Z_vec inferInstance] ≤ᵐ[P]
        fun ω ↦ if j = l then σ_sq * ∑ i : Fin n, H_entry i j ω ^ 2 else 0 := fun j l ↦ by
    have hε_jl : Integrable (fun ω ↦ ⟪ε_k j ω, ε_k l ω⟫_ℝ) P := by
      have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        ((hε_lp2 j).aestronglyMeasurable.prodMk (hε_lp2 l).aestronglyMeasurable)
      exact ((hε_lp2 j).norm.integrable_mul (hε_lp2 l).norm).mono' hasm
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hcoef_mZn : StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance]
        (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) := by
      have heq : (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) =
          ∑ i : Fin n, (H_entry i j * H_entry i l) := by
        ext ω; simp [Finset.sum_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (hH_entry_sm i j).mul (hH_entry_sm i l)
    have hpull := condExp_mul_of_stronglyMeasurable_left hcoef_mZn (hvar_jl_int j l) hε_jl
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte]
      let φ_sq : H_X × H_Z → ℝ := fun p ↦ ‖p.1 - S.op p.2‖ ^ 2
      have hφ_m : Measurable φ_sq :=
        (((continuous_pow 2).comp continuous_norm).comp
          (continuous_fst.sub (S.op.continuous.comp continuous_snd))).measurable
      have hself := condExp_self_given_sample_Z_of_indep hX hZ hindep n j hφ_m
        ((hε_lp2 j).integrable_norm_pow (by norm_num))
      have hinner_eq : (fun ω ↦ ⟪ε_k j ω, ε_k j ω⟫_ℝ) =
          fun ω ↦ φ_sq (X_seq j ω, Z_seq j ω) := by
        ext ω; exact real_inner_self_eq_norm_sq _
      filter_upwards [hpull, hself, hε_var j] with ω h1 h2 h3
      change P[((fun ω' ↦ ∑ i : Fin n, H_entry i j ω' * H_entry i j ω') *
          (fun ω' ↦ ⟪ε_k j ω', ε_k j ω'⟫_ℝ)) |
          MeasurableSpace.comap Z_vec inferInstance] ω ≤
        σ_sq * ∑ i : Fin n, H_entry i j ω ^ 2
      rw [h1, Pi.mul_apply, hinner_eq, h2]
      have hsum_nn : 0 ≤ ∑ i : Fin n, H_entry i j ω ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq_eq : (∑ i : Fin n, H_entry i j ω * H_entry i j ω) =
          ∑ i : Fin n, H_entry i j ω ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      rw [hsq_eq]
      nlinarith
    · simp only [hjl, ↓reduceIte]
      have h0 := condExp_inner_ne_given_sample_Z S hX hZ hindep hε_lp2 hε_ce n hjl
      filter_upwards [hpull, h0] with ω h1 h2
      change P[((fun ω' ↦ ∑ i : Fin n, H_entry i j ω' * H_entry i l ω') *
          (fun ω' ↦ ⟪ε_k j ω', ε_k l ω'⟫_ℝ)) |
          MeasurableSpace.comap Z_vec inferInstance] ω ≤ 0
      rw [h1, Pi.mul_apply]
      dsimp only [ε_k]
      rw [h2, Pi.zero_apply, mul_zero]
  have hcross_int : Integrable
      (fun ω ↦ (2 * (n : ℝ)⁻¹) *
        ∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hcross_ij_int i j).const_mul _
  have hvar_int : Integrable
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ l : Fin n,
        (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hvar_jl_int j l).const_mul _
  have hcross_ce :
      P[(fun ω ↦ (2 * (n : ℝ)⁻¹) *
          ∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) |
        MeasurableSpace.comap Z_vec inferInstance] =ᵐ[P] 0 := by
    have h1 := condExp_smul (2 * (n : ℝ)⁻¹)
      (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ)
      (MeasurableSpace.comap Z_vec inferInstance) (μ := P)
    have h2_eq : (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) =
        ∑ i : Fin n, (fun ω ↦ ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) := by
      ext ω; simp [Finset.sum_apply]
    have h2 := condExp_finsetSum (μ := P)
      (m := MeasurableSpace.comap Z_vec inferInstance) (s := Finset.univ)
      (fun (i : Fin n) _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hcross_ij_int i j)
    have h3 : ∀ i : Fin n,
        P[(fun ω ↦ ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) |
          MeasurableSpace.comap Z_vec inferInstance] =ᵐ[P] 0 := fun i ↦ by
      have hs_eq : (fun ω ↦ ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) =
          ∑ j : Fin n, (fun ω ↦ ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ) := by
        ext ω; simp [Finset.sum_apply]
      have hs := condExp_finsetSum (μ := P)
        (m := MeasurableSpace.comap Z_vec inferInstance) (s := Finset.univ)
        (fun (j : Fin n) _ ↦ hcross_ij_int i j)
      rw [hs_eq]
      filter_upwards [hs, ae_all_iff.2 (fun j ↦ hcross_ij_ce i j)] with ω hsum hj
      rw [hsum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hj j
    filter_upwards [h1, h2, ae_all_iff.2 h3] with ω hs1 hs2 hi
    change P[(2 * (n : ℝ)⁻¹) •
      (fun ω' ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω' • b_i i ω', ε_k j ω'⟫_ℝ) |
      MeasurableSpace.comap Z_vec inferInstance] ω = 0
    rw [hs1, Pi.smul_apply, h2_eq, hs2, Finset.sum_apply,
      Finset.sum_eq_zero fun i _ ↦ hi i, smul_zero]
  have hvar_ce :
      P[(fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) |
        MeasurableSpace.comap Z_vec inferInstance] ≤ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * (σ_sq * ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2) := by
    have h1 := condExp_smul ((n : ℝ)⁻¹)
      (fun ω ↦ ∑ j : Fin n, ∑ l : Fin n,
        (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ)
      (MeasurableSpace.comap Z_vec inferInstance) (μ := P)
    have h2_eq : (fun ω ↦ ∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) =
        ∑ j : Fin n, (fun ω ↦ ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) := by
      ext ω; simp [Finset.sum_apply]
    have h2 := condExp_finsetSum (μ := P)
      (m := MeasurableSpace.comap Z_vec inferInstance) (s := Finset.univ)
      (fun (j : Fin n) _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hvar_jl_int j l)
    have h3 : ∀ j : Fin n,
        P[(fun ω ↦ ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) |
          MeasurableSpace.comap Z_vec inferInstance] ≤ᵐ[P]
          fun ω ↦ σ_sq * ∑ i : Fin n, H_entry i j ω ^ 2 := fun j ↦ by
      have hs_eq : (fun ω ↦ ∑ l : Fin n,
            (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) =
          ∑ l : Fin n, (fun ω ↦
            (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ) := by
        ext ω; simp [Finset.sum_apply]
      have hs := condExp_finsetSum (μ := P)
        (m := MeasurableSpace.comap Z_vec inferInstance) (s := Finset.univ)
        (fun (l : Fin n) _ ↦ hvar_jl_int j l)
      rw [hs_eq]
      filter_upwards [hs, ae_all_iff.2 (fun l ↦ hvar_jl_ce j l)] with ω hsum hl
      rw [hsum, Finset.sum_apply]
      calc (∑ l : Fin n,
              P[(fun ω' ↦ (∑ i : Fin n, H_entry i j ω' * H_entry i l ω') *
                ⟪ε_k j ω', ε_k l ω'⟫_ℝ) | MeasurableSpace.comap Z_vec inferInstance] ω)
          ≤ ∑ l : Fin n, (if j = l then σ_sq * ∑ i : Fin n, H_entry i j ω ^ 2 else 0) :=
            Finset.sum_le_sum fun l _ ↦ hl l
        _ = σ_sq * ∑ i : Fin n, H_entry i j ω ^ 2 := by simp
    filter_upwards [h1, h2, ae_all_iff.2 h3] with ω hs1 hs2 hj
    change P[(n : ℝ)⁻¹ • (fun ω' ↦ ∑ j : Fin n, ∑ l : Fin n,
      (∑ i : Fin n, H_entry i j ω' * H_entry i l ω') * ⟪ε_k j ω', ε_k l ω'⟫_ℝ) |
      MeasurableSpace.comap Z_vec inferInstance] ω ≤ _
    rw [hs1, Pi.smul_apply, h2_eq, hs2, Finset.sum_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (Finset.mul_sum _ _ _).symm
  have hfn_eq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖S.op (Z_seq i ω) -
          ridgeFitted (Z_vec ω) (fun j ↦ X_seq j ω) (γ_sel (Z_vec ω)) i‖ ^ 2) =
      (((fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, ‖b_i i ω‖ ^ 2)) -
          (fun ω ↦ (2 * (n : ℝ)⁻¹) *
            (∑ i : Fin n, ∑ j : Fin n, ⟪H_entry i j ω • b_i i ω, ε_k j ω⟫_ℝ))) +
        (fun ω ↦ (n : ℝ)⁻¹ * (∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * ⟪ε_k j ω, ε_k l ω⟫_ℝ))) := by
    ext ω; exact hdecomp ω
  rw [hfn_eq]
  have hadd1 := condExp_add (hbias_int.sub hcross_int) hvar_int
    (MeasurableSpace.comap Z_vec inferInstance)
  have hsub1 := condExp_sub hbias_int hcross_int (MeasurableSpace.comap Z_vec inferInstance)
  have hbias_ce := condExp_of_stronglyMeasurable hmZn hbias_sm hbias_int
  filter_upwards [hadd1, hsub1, hcross_ce, hvar_ce] with ω ha hs hc hv
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, hbias_ce, hc, Pi.zero_apply, sub_zero]
  have hbias_pt : (n : ℝ)⁻¹ * (∑ i : Fin n, ‖b_i i ω‖ ^ 2) ≤
      (max (γ_sel (Z_vec ω)) 0 / 4) * ‖S‖ ^ 2 := by
    have h1 := ridgeHatMatrix_deterministic_bias_le (Z_vec ω) S (γ_sel (Z_vec ω))
    calc (n : ℝ)⁻¹ * (∑ i : Fin n, ‖b_i i ω‖ ^ 2)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (max (γ_sel (Z_vec ω)) 0 / 4) * ‖S‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (max (γ_sel (Z_vec ω)) 0 / 4) * ‖S‖ ^ 2 := by field_simp [hn_real.ne']
  have hfrob_pt := ridgeHatMatrix_frob_sq_le (normGramMatrix_posSemidef (Z_vec ω))
    (γ_sel (Z_vec ω))
  have hγ0 : 0 ≤ γ_sel (Z_vec ω) := hγ_nn (Z_vec ω)
  by_cases hle0 : γ_sel (Z_vec ω) ≤ 0
  · have hγ_eq0 : γ_sel (Z_vec ω) = 0 := le_antisymm hle0 hγ0
    simp only [H_entry, hle0, ↓reduceIte] at hfrob_pt ⊢
    rw [hγ_eq0, max_self, zero_div, zero_mul] at hbias_pt
    have hv_le : (n : ℝ)⁻¹ * (σ_sq * ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2) ≤
        σ_sq * (((Finset.univ.filter fun i : Fin n ↦
          0 < gramEig (normGramMatrix (Z_vec ω)) i).card : ℝ) / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hfrob_pt hσ_nn
      calc (n : ℝ)⁻¹ * (σ_sq * ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2)
          ≤ (n : ℝ)⁻¹ * (σ_sq * ((Finset.univ.filter fun i : Fin n ↦
              0 < gramEig (normGramMatrix (Z_vec ω)) i).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    linarith
  · have hγ_pos : 0 < γ_sel (Z_vec ω) := not_le.1 hle0
    simp only [H_entry, hle0, ↓reduceIte] at hfrob_pt ⊢
    rw [max_eq_left hγ_pos.le] at hbias_pt
    have hv_le : (n : ℝ)⁻¹ * (σ_sq * ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2) ≤
        (σ_sq / γ_sel (Z_vec ω)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, min (gramEig (normGramMatrix (Z_vec ω)) i / 4)
            (γ_sel (Z_vec ω))) := by
      have hm := mul_le_mul_of_nonneg_left hfrob_pt hσ_nn
      calc (n : ℝ)⁻¹ * (σ_sq * ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2)
          ≤ (n : ℝ)⁻¹ * (σ_sq * ((γ_sel (Z_vec ω))⁻¹ *
              ∑ i : Fin n, min (gramEig (normGramMatrix (Z_vec ω)) i / 4) (γ_sel (Z_vec ω)))) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    linarith

/-- **Lemma 17 (`lem:deterministic-regression-mse-bound`, `article.tex:3365–3373`, Eq. 22b)**:
for fixed raw tuning parameter $\gamma_{\mathrm{raw}} > 0$ in `ridgeOperator z x γ_raw` and
unnormalized Gram matrix $K_{\mathrm{raw}, ij} = \langle Z_i, Z_j \rangle$ with ordered eigenvalues
$(\hat{\mu}_{i, \mathrm{raw}})_{i=1}^n$,
\[
  \frac{1}{n} \mathbb{E}\left[\sum_{i=1}^n \lVert \mathscr{S}(Z_i) -
    \hat{\mathscr{S}}_{\gamma_{\mathrm{raw}}}(Z_i) \rVert^2 \,\middle|\, Z^{(n)}\right] \le
    \frac{\sigma^2}{\gamma_{\mathrm{raw}}} \frac{1}{n} \sum_{i=1}^n
      \min(\hat{\mu}_{i, \mathrm{raw}} / 4, \gamma_{\mathrm{raw}}) +
    \lVert \mathscr{S} \rVert_{\mathrm{HS}}^2 \frac{\gamma_{\mathrm{raw}}}{4 n} \quad \text{a.s.}
\] -/
theorem lemma17_ridge_conditional_mspe_bound {Ω H_Z H_X : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z} (S : HSOp H_Z H_X)
    {σ_sq γ_raw : ℝ} (hσ_pos : 0 < σ_sq) (hγ_pos : 0 < γ_raw)
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P)
    (hZ_lp2 : ∀ k, MemLp (Z_seq k) 2 P)
    (hε_lp2 : ∀ k, MemLp (fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) 2 P)
    (hε_ce : ∀ k, P[(fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (hε_var : ∀ k, P[(fun ω ↦ ‖X_seq k ω - S.op (Z_seq k ω)‖ ^ 2) | mZ.comap (Z_seq k)] ≤ᵐ[P]
      fun _ ↦ σ_sq)
    (n : ℕ) :
    let Z_vec : Ω → Fin n → H_Z := fun ω i ↦ Z_seq i ω
    P[(fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖S.op (Z_seq i ω) -
          (ridgeOperator (Z_vec ω) (fun j ↦ X_seq j ω) γ_raw).op (Z_seq i ω)‖ ^ 2) |
        MeasurableSpace.comap Z_vec inferInstance] ≤ᵐ[P]
      fun ω ↦
        (σ_sq / γ_raw) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          min (gramEig (rawGramMatrix (Z_vec ω)) i / 4) γ_raw) +
          ‖S‖ ^ 2 * (γ_raw / (4 * (n : ℝ))) := by
  intro Z_vec
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, _root_.inv_zero, zero_mul, mul_zero, div_zero, add_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  let γ_norm : ℝ := γ_raw / (n : ℝ)
  have hγn_pos : 0 < γ_norm := div_pos hγ_pos hn_real
  have hfit_eq : ∀ ω (i : Fin n),
      (ridgeOperator (Z_vec ω) (fun j ↦ X_seq j ω) γ_raw).op (Z_seq i ω) =
        ridgeFitted (Z_vec ω) (fun j ↦ X_seq j ω) γ_norm i := fun ω i ↦ by
    have hmul : (n : ℝ) * γ_norm = γ_raw := mul_div_cancel₀ γ_raw hn_real.ne'
    rw [← hmul]
    exact ((eq21_22_ridgeOperator_fitted_eq (Z_vec ω) (fun j ↦ X_seq j ω)).1 hγn_pos hn_pos).2 i
  simp_rw [hfit_eq]
  have hdd := lemma17_ridge_conditional_mspe_data_driven S hσ_pos.le hX hZ hindep hZ_lp2 hε_lp2
    hε_ce hε_var (n := n) (γ_sel := fun _ : Fin n → H_Z ↦ γ_norm) measurable_const
    (fun _ ↦ hγn_pos.le)
  filter_upwards [hdd] with ω hω
  simp only [not_le.2 hγn_pos, ↓reduceIte] at hω
  refine hω.trans_eq ?_
  have heig_scale : ∀ i : Fin n,
      gramEig (rawGramMatrix (Z_vec ω)) i = (n : ℝ) * gramEig (normGramMatrix (Z_vec ω)) i :=
    fun i ↦ by
      have hraw_eq : rawGramMatrix (Z_vec ω) = (n : ℝ) • normGramMatrix (Z_vec ω) := by
        ext p q; simp [normGramMatrix, rawGramMatrix, mul_div_cancel₀ _ hn_real.ne']
      rw [hraw_eq]
      exact gramEig_smul_of_posSemidef (normGramMatrix_posSemidef (Z_vec ω)) hn_real.le i
  have hsum_scale : (∑ i : Fin n, min (gramEig (rawGramMatrix (Z_vec ω)) i / 4) γ_raw) =
      (n : ℝ) * ∑ i : Fin n, min (gramEig (normGramMatrix (Z_vec ω)) i / 4) γ_norm := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig_scale i]
    have h1 : (n : ℝ) * gramEig (normGramMatrix (Z_vec ω)) i / 4 =
        (n : ℝ) * (gramEig (normGramMatrix (Z_vec ω)) i / 4) := by ring
    have h2 : γ_raw = (n : ℝ) * γ_norm := (mul_div_cancel₀ γ_raw hn_real.ne').symm
    rw [h1, h2, mul_min_of_nonneg _ _ hn_real.le]
  rw [hsum_scale]
  dsimp only [Z_vec, γ_norm] at *
  field_simp [hγ_pos.ne', hn_real.ne']

end Lemma17

end Papers.arxiv_2101_07108
