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

public import Papers.arxiv_2101_07108.GaussianBasisDependence
public import Papers.arxiv_2101_07108.RidgeExponentialDecay

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ProductMeasure

/-!
# End-to-End Counterexample to the Literal $o(\log n / n)$ Statement of Corollary 2 (§C.4)

Constructs an explicit infinite-dimensional Hilbertian family $\{P_\theta\}_{\theta \in \Theta}$ of
$(X, Z) \in \mathbb{R} \times \mathrm{SeqL2}$ satisfying **every** hypothesis of Corollary 2
(`cor:exponential-decay-mse`, `article.tex:3631–3635`) for arbitrary $a, b > 0$ — with
$\mathscr{S}_\theta = 0$, $C = 1$, $\sigma^2 = 1$, and covariance eigenvalues
$\mu_{\theta, k} \le a e^{-b(k+1)}$ — for which the uniform in-sample GCV ridge MSPE itself is
**not** $o(\log n / n)$ (`cor2_literal_littleO_counterexample`), confirming that the
$O(\log n / n)$ rate established in `cor2_exponential_decay_mse_bigO` is optimal.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace
  Asymptotics

namespace Papers.arxiv_2101_07108

section Corollary2Counterexample

private noncomputable def discUnif4 (m : ℕ) : Measure ℕ :=
  ((4 * (m : ℝ≥0∞))⁻¹) • ∑ t ∈ Finset.range (4 * m), Measure.dirac t

private lemma finsetSum_dirac_apply (N : ℕ) (A : Set ℕ) (hA : MeasurableSet A) :
    (∑ t ∈ Finset.range N, (Measure.dirac t : Measure ℕ)) A =
      ∑ t ∈ Finset.range N, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
  induction N with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, FunLike.coe_add, Pi.add_apply, ih,
        Measure.dirac_apply' _ hA, Finset.sum_range_succ]
      rfl

private lemma isProbabilityMeasure_discUnif4 {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (discUnif4 m) := by
  refine ⟨?_⟩
  dsimp only [discUnif4]
  rw [smul_apply, finsetSum_dirac_apply (4 * m) Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
  have hne0 : (4 * (m : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega))
  have hne_top : (4 * (m : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top m)
  exact ENNReal.inv_mul_cancel hne0 hne_top

private noncomputable def discUnif4Pos (m : ℕ) : Measure ℕ :=
  discUnif4 (max m 1)

private instance isProbabilityMeasure_discUnif4Pos (m : ℕ) :
    IsProbabilityMeasure (discUnif4Pos m) :=
  isProbabilityMeasure_discUnif4 (le_max_right m 1)

private lemma discUnif4Pos_eq {m : ℕ} (hm : 1 ≤ m) :
    discUnif4Pos m = discUnif4 m := by
  simp [discUnif4Pos, Nat.max_eq_left hm]

private lemma integrable_finsetSum_dirac {E : Type*} [NormedAddCommGroup E]
    (N : ℕ) (φ : ℕ → E) :
    Integrable φ (∑ t ∈ Finset.range N, (Measure.dirac t : Measure ℕ)) := by
  induction N with
  | zero => simp [integrable_zero_measure]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ih.add_measure (integrable_dirac (by simp : ‖φ m‖ₑ < ⊤))

private lemma integral_discUnif4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (φ : ℕ → E) :
    ∫ t, φ t ∂discUnif4 m = ((4 * (m : ℝ))⁻¹) • ∑ t ∈ Finset.range (4 * m), φ t := by
  dsimp only [discUnif4]
  rw [integral_smul_measure]
  have hsum : ∀ N : ℕ,
      ∫ t, φ t ∂(∑ s ∈ Finset.range N, (Measure.dirac s : Measure ℕ)) =
        ∑ s ∈ Finset.range N, φ s := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ,
          integral_add_measure (integrable_finsetSum_dirac k φ)
            (integrable_dirac (by simp : ‖φ k‖ₑ < ⊤)),
          ih, integral_dirac, Finset.sum_range_succ]
  rw [hsum (4 * m)]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

private lemma sum_range_four_mul {E : Type*} [AddCommMonoid E] (m : ℕ) (f : ℕ → E) :
    ∑ t ∈ Finset.range (4 * m), f t =
      ∑ r ∈ Finset.range m, (f (4 * r) + f (4 * r + 1) + f (4 * r + 2) + f (4 * r + 3)) := by
  induction m with
  | zero => simp
  | succ k ih =>
      have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
      rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [add_assoc]

private def cor2WitEps (t : ℕ) : ℝ :=
  if t % 2 = 0 then 1 else -1

private def cor2WitZSign (t : ℕ) : ℝ :=
  if (t / 2) % 2 = 0 then 1 else -1

private noncomputable def cor2WitZVal (a b : ℝ) (d m t : ℕ) : SeqL2 :=
  if t / 4 < d then
    (cor2WitZSign t * Real.sqrt ((m : ℝ) * a * Real.exp (-b * (((t / 4 : ℕ) : ℝ) + 1)))) •
      seqL2Basis (t / 4)
  else 0

private lemma cor2_frob_lower_of_orth_cols {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {c : Fin d → ℝ} (hc_pos : ∀ r, 0 < c r) {c_min : ℝ} (hc_min : ∀ r, c_min ≤ c r)
    (v : Fin d → Fin n → ℝ)
    (horth : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → dotProduct (v r₁) (v r₂) = 0)
    (h5d : 5 * (d : ℝ) / (n : ℝ) ≤ c_min / 4)
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_eq : ∀ p q : Fin n, K p q = ∑ r : Fin d, c r * v r p * v r q) :
    let S_hit := Finset.univ.filter (fun r : Fin d ↦ 1 ≤ dotProduct (v r) (v r))
    (16 / 25 : ℝ) * (S_hit.card : ℝ) ≤
      ∑ j : Fin n, ∑ i : Fin n, ridgeHatMatrix K (ridgeGCVGamma K) i j ^ 2 := by
  intro S_hit
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd
  let Ψ : Matrix (Fin n) (Fin d) ℝ := fun i r ↦ Real.sqrt (c r) * v r i
  have hK_Ψ : K = (1 : ℝ) • (Ψ * Ψᵀ) := by
    ext p q
    simp only [Matrix.smul_apply, one_smul, Matrix.mul_apply, Matrix.transpose_apply, hK_eq]
    simp only [Ψ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc c r * v r p * v r q
        = (Real.sqrt (c r) * Real.sqrt (c r)) * (v r p * v r q) := by
          rw [Real.mul_self_sqrt (hc_pos r).le]; ring
      _ = Real.sqrt (c r) * v r p * (Real.sqrt (c r) * v r q) := by ring
  have hK_psd : K.PosSemidef := by
    rw [hK_Ψ, one_smul]
    exact posSemidef_self_mul_conjTranspose Ψ
  have hKs_eq : symmMat K = K := symmMat_eq_self hK_psd.isHermitian
  let γ_hat := ridgeGCVGamma K
  have hγ_nn : 0 ≤ γ_hat := ridgeGCVGamma_nonneg K
  have hγ_le_5d : γ_hat ≤ 5 * (d : ℝ) / (n : ℝ) := by
    rcases eq_or_lt_of_le hγ_nn with h0 | hγ_pos
    · rw [← h0]; positivity
    · let γ₁ : ℝ := (d : ℝ) / (n : ℝ)
      have hγ₁_pos : 0 < γ₁ := div_pos hd_real hn_real
      have hg_le := ridgeGCVObj_gamma_le_of_pos K hγ₁_pos
      dsimp only [ridgeGCVObj] at hg_le
      rw [ite_eq_right (not_le.2 hγ_pos)] at hg_le
      have hsum_nn : 0 ≤ ∑ i : Fin n, min (gramEig K i / 4) γ_hat :=
        Finset.sum_nonneg fun i _ ↦
          le_min (div_nonneg (gramEig_nonneg K i) (by norm_num)) hγ_pos.le
      have hfirst_nn : 0 ≤ (γ_hat * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ_hat :=
        mul_nonneg (by positivity) hsum_nn
      have hmin_Ψ : (∑ i : Fin n, min (gramEig K i / 4) γ₁) ≤ (d : ℝ) * γ₁ := by
        have h4 : ∀ i : Fin n, min (gramEig K i / 4) γ₁ = 4⁻¹ * min (gramEig K i) (4 * γ₁) :=
          fun i ↦ by
            have hr1 : gramEig K i / 4 = 4⁻¹ * gramEig K i := by ring
            have hr2 : γ₁ = 4⁻¹ * (4 * γ₁) := by ring
            nth_rw 1 [hr1, hr2]
            rw [mul_min_of_nonneg _ _ (by norm_num)]
        simp_rw [h4]
        rw [← Finset.mul_sum, hK_Ψ,
          sum_min_gramEig_mul_transpose_eq Ψ zero_le_one (by positivity)]
        have hle_d : (∑ j : Fin d, min (gramEig ((1 : ℝ) • (Ψᵀ * Ψ)) j) (4 * γ₁)) ≤
            (d : ℝ) * (4 * γ₁) := by
          calc (∑ j : Fin d, min (gramEig ((1 : ℝ) • (Ψᵀ * Ψ)) j) (4 * γ₁))
              ≤ ∑ _j : Fin d, (4 * γ₁) := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
            _ = (d : ℝ) * (4 * γ₁) := by simp
        linarith
      have hrhs_le : ((γ₁ * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ₁) + γ₁ / 4 ≤
          5 * (d : ℝ) / (4 * (n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hmin_Ψ (by positivity : 0 ≤ (γ₁ * (n : ℝ))⁻¹)
        have hsimp : (γ₁ * (n : ℝ))⁻¹ * ((d : ℝ) * γ₁) + γ₁ / 4 =
            5 * (d : ℝ) / (4 * (n : ℝ)) := by
          dsimp only [γ₁]
          field_simp [hd_real.ne', hn_real.ne']
          ring
        linarith only [hm, hsimp]
      have h4 : γ_hat / 4 ≤ 5 * (d : ℝ) / (4 * (n : ℝ)) := by
        linarith only [hfirst_nn, hg_le, hrhs_le]
      calc γ_hat = 4 * (γ_hat / 4) := by ring
        _ ≤ 4 * (5 * (d : ℝ) / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 5 * (d : ℝ) / (n : ℝ) := by field_simp [hn_real.ne']
  have hK_eig : ∀ r : Fin d, K *ᵥ v r = (dotProduct (v r) (v r) * c r) • v r := fun r ↦ by
    ext i
    simp only [mulVec, dotProduct, hK_eq, Pi.smul_apply, smul_eq_mul]
    have hswap : (∑ j : Fin n, (∑ s : Fin d, c s * v s i * v s j) * v r j) =
        ∑ s : Fin d, c s * v s i * (∑ j : Fin n, v s j * v r j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc (∑ j : Fin n, c s * v s i * v s j * v r j)
          = ∑ j : Fin n, (c s * v s i) * (v s j * v r j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c s * v s i * ∑ j : Fin n, v s j * v r j := (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.sum_eq_single r]
    · ring
    · intro s _ hsr
      have h0 : (∑ j : Fin n, v s j * v r j) = 0 := horth s r hsr
      rw [h0, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  let H := ridgeHatMatrix K γ_hat
  have hH_eig : ∀ r ∈ S_hit, ∃ α_r : ℝ, (4 / 5 : ℝ) ≤ α_r ∧ H *ᵥ v r = α_r • v r := by
    intro r hr
    have hNr : 1 ≤ dotProduct (v r) (v r) := (Finset.mem_filter.1 hr).2
    let lam := dotProduct (v r) (v r) * c r
    have hlam_ge : c_min ≤ lam :=
      (hc_min r).trans
        ((one_mul (c r)).symm.le.trans (mul_le_mul_of_nonneg_right hNr (hc_pos r).le))
    have hlam_pos : 0 < lam := lt_of_lt_of_le (hc_pos r)
      (by calc c r = 1 * c r := (one_mul _).symm
            _ ≤ dotProduct (v r) (v r) * c r := mul_le_mul_of_nonneg_right hNr (hc_pos r).le)
    by_cases hle0 : γ_hat ≤ 0
    · refine ⟨1, by norm_num, ?_⟩
      have hHK : H * K = K := by
        dsimp only [H]
        rw [ridgeHatMatrix_spectral_of_posSemidef hK_psd γ_hat]
        simp only [hle0, ↓reduceIte]
        let hKs := isHermitian_symmMat K
        let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
        have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hKs.eigenvectorUnitary
        have hK_sp : K = U * Matrix.diagonal hKs.eigenvalues * star U := by
          nth_rw 1 [← hKs_eq]
          simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
            using hKs.spectral_theorem
        conv_lhs => rhs; rw [hK_sp]
        conv_rhs => rw [hK_sp]
        calc (U * Matrix.diagonal (fun s ↦ if 0 < hKs.eigenvalues s then (1 : ℝ) else 0) * star U) *
                (U * Matrix.diagonal hKs.eigenvalues * star U)
            = U * Matrix.diagonal (fun s ↦ if 0 < hKs.eigenvalues s then (1 : ℝ) else 0) *
                (star U * U) * Matrix.diagonal hKs.eigenvalues * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun s ↦ if 0 < hKs.eigenvalues s then (1 : ℝ) else 0) *
                Matrix.diagonal hKs.eigenvalues) * star U := by
              rw [hstar_U, mul_one, Matrix.mul_assoc U]
          _ = U * Matrix.diagonal hKs.eigenvalues * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag :
                  (fun s ↦ (if 0 < hKs.eigenvalues s then (1 : ℝ) else 0) * hKs.eigenvalues s) =
                    hKs.eigenvalues := by
                ext s
                have hnn : 0 ≤ hKs.eigenvalues s :=
                  (hKs_eq.symm ▸ hK_psd).eigenvalues_nonneg s
                split_ifs with hp
                · exact one_mul _
                · exact (zero_mul _).trans (le_antisymm (not_lt.1 hp) hnn).symm
              rw [hdiag]
      have h1 : H *ᵥ (lam • v r) = lam • v r := by
        rw [← hK_eig r, mulVec_mulVec, hHK, hK_eig r]
      rw [mulVec_smul] at h1
      rw [one_smul]
      exact (smul_right_injective _ hlam_pos.ne') h1
    · have hγ_pos : 0 < γ_hat := not_le.1 hle0
      let α_r := lam / (lam + γ_hat)
      have hden_pos : 0 < lam + γ_hat := by linarith
      have hα_ge : (4 / 5 : ℝ) ≤ α_r := by
        have hγ_le_lam4 : γ_hat ≤ lam / 4 :=
          hγ_le_5d.trans (h5d.trans (div_le_div_of_nonneg_right hlam_ge (by norm_num)))
        dsimp only [α_r]
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        linarith
      refine ⟨α_r, hα_ge, ?_⟩
      let M := symmMat K + γ_hat • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hM_pd : M.PosDef := posDef_add_smul_one_of_posSemidef (hKs_eq.symm ▸ hK_psd) hγ_pos
      have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM_pd.isUnit
      have hMv : M *ᵥ v r = (lam + γ_hat) • v r := by
        dsimp only [M]
        rw [add_mulVec, hKs_eq, hK_eig r, smul_mulVec, one_mulVec, ← add_smul]
      have hMinv_v : M⁻¹ *ᵥ v r = (lam + γ_hat)⁻¹ • v r := by
        have h2 := congrArg (fun w ↦ M⁻¹ *ᵥ w) hMv
        rw [mulVec_mulVec, nonsing_inv_mul M hM_det, one_mulVec, mulVec_smul] at h2
        have h3 := congrArg (fun w ↦ (lam + γ_hat)⁻¹ • w) h2.symm
        rwa [smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul] at h3
      have hH_def : H = K * M⁻¹ := by
        dsimp only [H, M]
        rw [ridgeHatMatrix_eq_of_pos K hγ_pos, hKs_eq]
      rw [hH_def, ← mulVec_mulVec, hMinv_v, mulVec_smul, hK_eig r, smul_smul]
      congr 1
      dsimp only [α_r]
      ring
  let u : Fin d → Fin n → ℝ := fun r i ↦ (Real.sqrt (dotProduct (v r) (v r)))⁻¹ * v r i
  have hu_norm : ∀ r ∈ S_hit, dotProduct (u r) (u r) = 1 := fun r hr ↦ by
    have hNr : 1 ≤ dotProduct (v r) (v r) := (Finset.mem_filter.1 hr).2
    have hpos : 0 < dotProduct (v r) (v r) := lt_of_lt_of_le zero_lt_one hNr
    dsimp only [u, dotProduct]
    calc (∑ i : Fin n, ((Real.sqrt (dotProduct (v r) (v r)))⁻¹ * v r i) *
            ((Real.sqrt (dotProduct (v r) (v r)))⁻¹ * v r i))
        = (Real.sqrt (dotProduct (v r) (v r)) ^ 2)⁻¹ * dotProduct (v r) (v r) := by
          dsimp only [dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by
          rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hu_orth : ∀ r₁ ∈ S_hit, ∀ r₂ ∈ S_hit, r₁ ≠ r₂ → dotProduct (u r₁) (u r₂) = 0 :=
    fun r₁ _ r₂ _ hne ↦ by
      have h0 : dotProduct (v r₁) (v r₂) = 0 := horth r₁ r₂ hne
      calc dotProduct (u r₁) (u r₂)
          = ((Real.sqrt (dotProduct (v r₁) (v r₁)))⁻¹ *
              (Real.sqrt (dotProduct (v r₂) (v r₂)))⁻¹) * dotProduct (v r₁) (v r₂) := by
            dsimp only [u, dotProduct]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [h0, mul_zero]
  have hbessel_row : ∀ i : Fin n,
      (∑ r ∈ S_hit, (H *ᵥ u r) i ^ 2) ≤ ∑ j : Fin n, H i j ^ 2 := fun i ↦ by
    have hHu_eq : ∀ r : Fin d, (H *ᵥ u r) i = ∑ j : Fin n, H i j * u r j := fun _ ↦ rfl
    have hnonneg : 0 ≤ ∑ j : Fin n, (H i j - ∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : (∑ j : Fin n, (H i j - ∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) ^ 2) =
        (∑ j : Fin n, H i j ^ 2) - ∑ r ∈ S_hit, (H *ᵥ u r) i ^ 2 := by
      have hpt : ∀ j : Fin n, (H i j - ∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) ^ 2 =
          H i j ^ 2 - 2 * (H i j * ∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) +
            (∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) * (∑ s ∈ S_hit, (H *ᵥ u s) i * u s j) :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcross : (∑ j : Fin n, H i j * ∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) =
          ∑ r ∈ S_hit, (H *ᵥ u r) i ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrw : (∑ j : Fin n, H i j * ((H *ᵥ u r) i * u r j)) =
            (H *ᵥ u r) i * ∑ j : Fin n, H i j * u r j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrw, ← hHu_eq r, sq]
      have hquad : (∑ j : Fin n,
            (∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) * (∑ s ∈ S_hit, (H *ᵥ u s) i * u s j)) =
          ∑ r ∈ S_hit, (H *ᵥ u r) i ^ 2 := by
        have h1 : ∀ j : Fin n,
            (∑ r ∈ S_hit, (H *ᵥ u r) i * u r j) * (∑ s ∈ S_hit, (H *ᵥ u s) i * u s j) =
              ∑ r ∈ S_hit, ∑ s ∈ S_hit, ((H *ᵥ u r) i * (H *ᵥ u s) i) * (u r j * u s j) :=
          fun j ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · rw [← Finset.mul_sum]
          change ((H *ᵥ u r) i * (H *ᵥ u r) i) * dotProduct (u r) (u r) = _
          rw [hu_norm r hr, mul_one, sq]
        · intro s hs hsr
          rw [← Finset.mul_sum]
          change ((H *ᵥ u r) i * (H *ᵥ u s) i) * dotProduct (u r) (u s) = 0
          rw [hu_orth r hr s hs hsr.symm, mul_zero]
        · intro hnot; exact (hnot hr).elim
      rw [hcross, hquad]
      ring
    linarith
  have hHu_norm_ge : ∀ r ∈ S_hit, (16 / 25 : ℝ) ≤ ∑ i : Fin n, (H *ᵥ u r) i ^ 2 := by
    intro r hr
    obtain ⟨α_r, hα_ge, hHv⟩ := hH_eig r hr
    have hu_smul : u r = (Real.sqrt (dotProduct (v r) (v r)))⁻¹ • v r := rfl
    have hHu : H *ᵥ u r = α_r • u r := by
      rw [hu_smul, mulVec_smul, hHv, smul_comm]
    rw [hHu]
    have hsum_eq : (∑ i : Fin n, (α_r • u r) i ^ 2) = α_r ^ 2 * dotProduct (u r) (u r) := by
      dsimp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum_eq, hu_norm r hr, mul_one]
    nlinarith
  calc (16 / 25 : ℝ) * (S_hit.card : ℝ)
      = ∑ _r ∈ S_hit, (16 / 25 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ r ∈ S_hit, ∑ i : Fin n, (H *ᵥ u r) i ^ 2 := Finset.sum_le_sum hHu_norm_ge
    _ = ∑ i : Fin n, ∑ r ∈ S_hit, (H *ᵥ u r) i ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 := Finset.sum_le_sum fun i _ ↦ hbessel_row i
    _ = ∑ j : Fin n, ∑ i : Fin n, H i j ^ 2 := Finset.sum_comm

private lemma cor2_expected_hit_coords_ge {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    let P_dn : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ discUnif4Pos n
    let hitFn : (ℕ → ℕ) → ℝ := fun ω ↦
      ∑ r : Fin d, ({ω' : ℕ → ℕ | ∃ i : Fin n, ω' i / 4 = r.1}).indicator (fun _ ↦ (1 : ℝ)) ω
    Integrable hitFn P_dn ∧ (d : ℝ) / 2 ≤ ∫ ω, hitFn ω ∂P_dn := by
  intro P_dn hitFn
  have : IsProbabilityMeasure P_dn := by dsimp only [P_dn]; infer_instance
  have hn1 : 1 ≤ n := hd.trans hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let A_set : Fin d → Set (ℕ → ℕ) := fun r ↦ {ω | ∃ i : Fin n, ω i / 4 = r.1}
  have hA_m : ∀ r : Fin d, MeasurableSet (A_set r) := fun r ↦ by
    have heq : A_set r = ⋃ i : Fin n, (fun ω : ℕ → ℕ ↦ ω i.1) ⁻¹' {t : ℕ | t / 4 = r.1} := by
      ext ω; simp [A_set]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i.1) trivial
  have hhit_int : Integrable hitFn P_dn :=
    integrable_finsetSum Finset.univ fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hA_m r)
  refine ⟨hhit_int, ?_⟩
  dsimp only [hitFn]
  rw [integral_finsetSum Finset.univ fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hA_m r)]
  have hr_ge : ∀ r : Fin d, (2⁻¹ : ℝ) ≤
      ∫ ω, (A_set r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P_dn := fun r ↦ by
    have hind_eq : ∫ ω, (A_set r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P_dn = P_dn.real (A_set r) := by
      rw [integral_indicator (hA_m r), setIntegral_const, smul_eq_mul, mul_one]
    rw [hind_eq]
    have hsum1 : P_dn.real (A_set r) + P_dn.real (A_set r)ᶜ = 1 := by
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl (hA_m r), measure_univ, ENNReal.toReal_one]
    have hcompl_eq : (A_set r)ᶜ = ⋂ k ∈ Finset.range n, {ω : ℕ → ℕ | ω k / 4 ≠ r.1} := by
      ext ω
      simp only [A_set, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_iInter,
        Finset.mem_range]
      exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h i ↦ h i.1 i.2⟩
    have hc_indep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℕ) ↦ ω k) P_dn :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hprod_meas : P_dn (A_set r)ᶜ =
        ∏ k ∈ Finset.range n, P_dn {ω : ℕ → ℕ | ω k / 4 ≠ r.1} := by
      rw [hcompl_eq]
      exact hc_indep.meas_biInter fun k _ ↦ ⟨{t : ℕ | t / 4 ≠ r.1}, trivial, rfl⟩
    have hcoord_prob : ∀ k : ℕ, P_dn.real {ω : ℕ → ℕ | ω k / 4 ≠ r.1} = 1 - (n : ℝ)⁻¹ :=
      fun k ↦ by
        let E_k : Set (ℕ → ℕ) := (fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {t : ℕ | t / 4 = r.1}
        have hEk_m : MeasurableSet E_k :=
          (measurable_pi_apply (X := fun _ : ℕ ↦ ℕ) k) trivial
        have hEk_sum : P_dn.real E_k + P_dn.real E_kᶜ = 1 := by
          rw [Measure.real_def, Measure.real_def,
            ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            measure_add_measure_compl hEk_m, measure_univ, ENNReal.toReal_one]
        have hEk_val : P_dn.real E_k = (n : ℝ)⁻¹ := by
          have hi1 : P_dn.real E_k = ∫ ω, E_k.indicator (fun _ ↦ (1 : ℝ)) ω ∂P_dn := by
            rw [integral_indicator hEk_m, setIntegral_const, smul_eq_mul, mul_one]
          let φ_r : ℕ → ℝ := fun t ↦ if t / 4 = r.1 then (1 : ℝ) else 0
          have hfn : E_k.indicator (fun _ ↦ (1 : ℝ)) = fun ω : ℕ → ℕ ↦ φ_r (ω k) := by
            ext ω; by_cases h : ω k / 4 = r.1 <;> simp [E_k, φ_r, h]
          have hmap_k : P_dn.map (fun ω : ℕ → ℕ ↦ ω k) = discUnif4 n := by
            dsimp only [P_dn]
            rw [Measure.infinitePi_map_eval, discUnif4Pos_eq hn1]
          have hint_m : ∫ ω, φ_r (ω k) ∂P_dn = ∫ t, φ_r t ∂(P_dn.map (fun ω : ℕ → ℕ ↦ ω k)) :=
            (integral_map (measurable_pi_apply (X := fun _ : ℕ ↦ ℕ) k).aemeasurable
              (measurable_from_top : Measurable φ_r).aestronglyMeasurable).symm
          rw [hi1, hfn, hint_m, hmap_k, integral_discUnif4, sum_range_four_mul, smul_eq_mul]
          dsimp only [φ_r]
          have h4_eq : ∀ m : ℕ,
              (if (4 * m) / 4 = r.1 then (1 : ℝ) else 0) +
                (if (4 * m + 1) / 4 = r.1 then (1 : ℝ) else 0) +
                (if (4 * m + 2) / 4 = r.1 then (1 : ℝ) else 0) +
                (if (4 * m + 3) / 4 = r.1 then (1 : ℝ) else 0) =
                if m = r.1 then 4 else 0 := fun m ↦ by
            rw [show (4 * m) / 4 = m by omega, show (4 * m + 1) / 4 = m by omega,
              show (4 * m + 2) / 4 = m by omega, show (4 * m + 3) / 4 = m by omega]
            by_cases hm : m = r.1 <;> simp [hm]; norm_num
          simp_rw [h4_eq]
          have hr_mem : r.1 ∈ Finset.range n := Finset.mem_range.2 (r.2.trans_le hdn)
          rw [Finset.sum_eq_single r.1]
          · simp only [↓reduceIte]; field_simp [hn_pos.ne']
          · intro m _ hmr; simp [hmr]
          · intro hnot; exact (hnot hr_mem).elim
        have hc_set : {ω : ℕ → ℕ | ω k / 4 ≠ r.1} = E_kᶜ := rfl
        rw [hc_set]; linarith
    have hcompl_real : P_dn.real (A_set r)ᶜ = (1 - (n : ℝ)⁻¹) ^ n := by
      rw [Measure.real_def, hprod_meas, ENNReal.toReal_prod]
      calc (∏ k ∈ Finset.range n, (P_dn {ω : ℕ → ℕ | ω k / 4 ≠ r.1}).toReal)
          = ∏ k ∈ Finset.range n, P_dn.real {ω : ℕ → ℕ | ω k / 4 ≠ r.1} := rfl
        _ = ∏ _k ∈ Finset.range n, (1 - (n : ℝ)⁻¹) :=
            Finset.prod_congr rfl fun k _ ↦ hcoord_prob k
        _ = (1 - (n : ℝ)⁻¹) ^ n := by simp
    have hpow_le : (1 - (n : ℝ)⁻¹) ^ n ≤ 2⁻¹ := by
      have h1_nn : 0 ≤ 1 - (n : ℝ)⁻¹ := by
        have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
        linarith
      have hexp_inv : 1 - (n : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ)⁻¹) := by
        have h := Real.add_one_le_exp (-(n : ℝ)⁻¹); linarith
      calc (1 - (n : ℝ)⁻¹) ^ n
          ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ h1_nn hexp_inv n
        _ = Real.exp (-1) := by
            rw [← Real.exp_nat_mul, mul_neg, mul_inv_cancel₀ hn_pos.ne']
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 2⁻¹ := by
            refine inv_anti₀ zero_lt_two ?_
            have h := Real.add_one_le_exp 1; linarith
    linarith
  calc (d : ℝ) / 2
      = ∑ _r : Fin d, (2⁻¹ : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ r : Fin d, ∫ ω, (A_set r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P_dn :=
        Finset.sum_le_sum fun r _ ↦ hr_ge r

private lemma cor2_mspe_eq_frob_of_zero_op {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {X_seq : ℕ → Ω → ℝ} {Z_seq : ℕ → Ω → SeqL2} {n : ℕ}
    (hX : ∀ k, Measurable (X_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hindep : iIndepFun (fun k ω ↦ (X_seq k ω, Z_seq k ω)) P₀)
    (hX_abs1 : ∀ k ω, |X_seq k ω| = 1)
    (hε_lp2 : ∀ k, MemLp (fun ω ↦ X_seq k ω - (0 : HSOp SeqL2 ℝ).op (Z_seq k ω)) 2 P₀)
    (hε_ce : ∀ k,
      P₀[(fun ω ↦ X_seq k ω - (0 : HSOp SeqL2 ℝ).op (Z_seq k ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k)] =ᵐ[P₀] 0) :
    let Z_vec : Ω → Fin n → SeqL2 := fun ω k ↦ Z_seq k ω
    Integrable (fun ω ↦ ∑ j : Fin n, ∑ i : Fin n,
      ridgeHatMatrix (normGramMatrix (Z_vec ω))
        (ridgeGCVGamma (normGramMatrix (Z_vec ω))) i j ^ 2) P₀ ∧
    (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(0 : HSOp SeqL2 ℝ).op (Z_seq i ω) -
          ridgeGCVFitted (Z_vec ω) (fun k ↦ X_seq k ω) i‖ ^ 2) ∂P₀) =
      (n : ℝ)⁻¹ * ∫ ω, (∑ j : Fin n, ∑ i : Fin n,
        ridgeHatMatrix (normGramMatrix (Z_vec ω))
          (ridgeGCVGamma (normGramMatrix (Z_vec ω))) i j ^ 2) ∂P₀ := by
  intro Z_vec
  have hZ_vec_m : Measurable Z_vec := Measurable.of_eval fun k : Fin n ↦ hZ k
  have hmZn : MeasurableSpace.comap Z_vec inferInstance ≤ m₀ := hZ_vec_m.comap_le
  let H_entry : Fin n → Fin n → Ω → ℝ := fun i j ω ↦
    ridgeHatMatrix (normGramMatrix (Z_vec ω)) (ridgeGCVGamma (normGramMatrix (Z_vec ω))) i j
  have hH_sm_mZn : ∀ i j : Fin n,
      StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance] (H_entry i j) := fun i j ↦ by
    have hm1 : Measurable (fun z : Fin n → SeqL2 ↦
        ridgeHatMatrix (normGramMatrix z) (ridgeGCVGamma (normGramMatrix z)) i j) :=
      (measurable_ridgeHatMatrix_normGram_entry i j).comp
        (measurable_id.prodMk measurable_ridgeGCVGamma_normGram)
    exact (hm1.comp (comap_measurable Z_vec)).stronglyMeasurable
  have hH_m : ∀ i j : Fin n, Measurable (H_entry i j) := fun i j ↦
    ((hH_sm_mZn i j).mono hmZn).measurable
  have hH_bd : ∀ ω i j, |H_entry i j ω| ≤ 1 := fun ω i j ↦
    ridgeHatMatrix_entry_abs_le_one (normGramMatrix_posSemidef (Z_vec ω)) _ i j
  have hfrob_int : Integrable (fun ω ↦ ∑ j : Fin n, ∑ i : Fin n, H_entry i j ω ^ 2) P₀ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        Integrable.of_bound ((hH_m i j).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            nlinarith [hH_bd ω i j, abs_nonneg (H_entry i j ω)])
  have hjl_int : ∀ j l : Fin n,
      Integrable (fun ω ↦ (∑ i : Fin n, H_entry i j ω * H_entry i l ω) *
        (X_seq j ω * X_seq l ω)) P₀ := fun j l ↦ by
    have hm : Measurable (fun ω ↦ (∑ i : Fin n, H_entry i j ω * H_entry i l ω) *
        (X_seq j ω * X_seq l ω)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hH_m i j).mul (hH_m i l)).mul
        ((hX j).mul (hX l))
    refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hX_abs1 j ω, hX_abs1 l ω, mul_one, mul_one]
    calc |∑ i : Fin n, H_entry i j ω * H_entry i l ω|
        ≤ ∑ i : Fin n, |H_entry i j ω * H_entry i l ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hH_bd ω i j) (hH_bd ω i l) (abs_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
      _ = (n : ℝ) := by simp
  have hdecomp : ∀ ω,
      (∑ i : Fin n, ‖(0 : HSOp SeqL2 ℝ).op (Z_seq i ω) -
          ridgeGCVFitted (Z_vec ω) (fun k ↦ X_seq k ω) i‖ ^ 2) =
        ∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * (X_seq j ω * X_seq l ω) := fun ω ↦ by
    have hpt : ∀ i : Fin n,
        ‖(0 : HSOp SeqL2 ℝ).op (Z_seq i ω) -
            ridgeGCVFitted (Z_vec ω) (fun k ↦ X_seq k ω) i‖ ^ 2 =
          ∑ j : Fin n, ∑ l : Fin n, (H_entry i j ω * H_entry i l ω) * (X_seq j ω * X_seq l ω) :=
      fun i ↦ by
        simp only [HSOp.op_zero, zero_apply, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs,
          ridgeGCVFitted, ridgeFitted, smul_eq_mul]
        change (∑ j : Fin n, H_entry i j ω * X_seq j ω) ^ 2 = _
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul]
  have hjl_eval : ∀ j l : Fin n,
      (∫ ω, (∑ i : Fin n, H_entry i j ω * H_entry i l ω) * (X_seq j ω * X_seq l ω) ∂P₀) =
        if j = l then ∫ ω, (∑ i : Fin n, H_entry i j ω ^ 2) ∂P₀ else 0 := fun j l ↦ by
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hx2 : X_seq j ω * X_seq j ω = 1 := by
        rw [← sq, ← sq_abs, hX_abs1 j ω, one_pow]
      dsimp only
      rw [hx2, mul_one]
      exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    · simp only [hjl, ↓reduceIte]
      have hcoef_sm : StronglyMeasurable[MeasurableSpace.comap Z_vec inferInstance]
          (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) := by
        have heq : (fun ω ↦ ∑ i : Fin n, H_entry i j ω * H_entry i l ω) =
            ∑ i : Fin n, (H_entry i j * H_entry i l) := by
          ext ω; simp [Finset.sum_apply]
        rw [heq]
        exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
          (hH_sm_mZn i j).mul (hH_sm_mZn i l)
      have hX_jl_int : Integrable (fun ω ↦ X_seq j ω * X_seq l ω) P₀ :=
        Integrable.of_bound ((hX j).mul (hX l)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, hX_abs1 j ω, hX_abs1 l ω, mul_one])
      have hpull := condExp_mul_of_stronglyMeasurable_left hcoef_sm (hjl_int j l) hX_jl_int
      have h0 := condExp_inner_ne_given_sample_Z (0 : HSOp SeqL2 ℝ) hX hZ hindep hε_lp2 hε_ce n hjl
      have hinner_eq : (fun ω ↦
          ⟪X_seq j ω - (0 : HSOp SeqL2 ℝ).op (Z_seq j ω),
            X_seq l ω - (0 : HSOp SeqL2 ℝ).op (Z_seq l ω)⟫_ℝ) =
          fun ω ↦ X_seq j ω * X_seq l ω := by
        ext ω
        simp [RCLike.inner_apply, mul_comm]
      rw [hinner_eq] at h0
      have hce0 : P₀[(fun ω ↦ (∑ i : Fin n, H_entry i j ω * H_entry i l ω) *
          (X_seq j ω * X_seq l ω)) | MeasurableSpace.comap Z_vec inferInstance] =ᵐ[P₀] 0 := by
        filter_upwards [hpull, h0] with ω h1 h2
        change P₀[((fun ω' ↦ ∑ i : Fin n, H_entry i j ω' * H_entry i l ω') *
            (fun ω' ↦ X_seq j ω' * X_seq l ω')) |
          MeasurableSpace.comap Z_vec inferInstance] ω = 0
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
      rw [← integral_condExp hmZn, integral_congr_ae hce0, Pi.zero_def, integral_zero]
  refine ⟨hfrob_int, ?_⟩
  simp_rw [hdecomp]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hjl_int j l]
  congr 1
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦
      Integrable.of_bound ((hH_m i j).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [hH_bd ω i j, abs_nonneg (H_entry i j ω)])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hjl_int j l]
  simp_rw [hjl_eval]
  simp

private abbrev Cor2WitΘ : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2}

private noncomputable def cor2WitP (θ : Cor2WitΘ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ discUnif4Pos θ.1.2

private instance isProbabilityMeasure_cor2WitP (θ : Cor2WitΘ) :
    IsProbabilityMeasure (cor2WitP θ) := by
  dsimp only [cor2WitP]
  infer_instance

private lemma cor2_witness_family_props {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P := cor2WitP
    let X_seq : ℕ → Cor2WitΘ → (ℕ → ℕ) → ℝ := fun k _ ω ↦ cor2WitEps (ω k)
    let Z_seq : ℕ → Cor2WitΘ → (ℕ → ℕ) → SeqL2 := fun k θ ω ↦ cor2WitZVal a b θ.1.1 θ.1.2 (ω k)
    let X : Cor2WitΘ → (ℕ → ℕ) → ℝ := fun _ ω ↦ cor2WitEps (ω 0)
    let Z : Cor2WitΘ → (ℕ → ℕ) → SeqL2 := fun θ ω ↦ cor2WitZVal a b θ.1.1 θ.1.2 (ω 0)
    let S : Cor2WitΘ → HSOp SeqL2 ℝ := fun _ ↦ 0
    let μ : Cor2WitΘ → ℕ → ℝ := fun θ k ↦
      if k < θ.1.1 then a * Real.exp (-b * ((k : ℝ) + 1)) else 0
    (∀ k θ, Measurable (X_seq k θ)) ∧
    (∀ k θ, Measurable (Z_seq k θ)) ∧
    (∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ)) ∧
    (∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ)) ∧
    (∀ θ, MemLp (Z θ) 2 (P θ)) ∧
    (∀ θ, ∫ ω, Z θ ω ∂P θ = 0) ∧
    (∀ θ k, covOp (P θ) (Z θ) (seqL2Basis k) = (μ θ k) • seqL2Basis k) ∧
    (∀ θ (k : ℕ), μ θ k ≤ a * Real.exp (-b * ((k : ℝ) + 1))) ∧
    (∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ)) ∧
    (∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0) ∧
    (∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ (1 : ℝ)) := by
  intro P X_seq Z_seq X Z S μ
  have hm_ge1 : ∀ θ : Cor2WitΘ, 1 ≤ θ.1.2 := fun θ ↦ θ.2.1.trans θ.2.2
  have heps_m : Measurable cor2WitEps := measurable_from_top
  have hz_m : ∀ θ : Cor2WitΘ, Measurable (cor2WitZVal a b θ.1.1 θ.1.2) :=
    fun _ ↦ measurable_from_top
  have hX_seq_m : ∀ k θ, Measurable (X_seq k θ) := fun k _ ↦ heps_m.comp (measurable_pi_apply k)
  have hZ_seq_m : ∀ k θ, Measurable (Z_seq k θ) := fun k θ ↦ (hz_m θ).comp (measurable_pi_apply k)
  have hmap_coord : ∀ (θ : Cor2WitΘ) (k : ℕ), (P θ).map (fun ω : ℕ → ℕ ↦ ω k) = discUnif4 θ.1.2 :=
    fun θ k ↦ by
      dsimp only [P, cor2WitP]
      rw [Measure.infinitePi_map_eval, discUnif4Pos_eq (hm_ge1 θ)]
  have hindep : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ) := fun θ ↦ by
    have hc : iIndepFun (fun (k : ℕ) (ω : ℕ → ℕ) ↦ ω k) (P θ) := by
      dsimp only [P, cor2WitP]
      exact iIndepFun_infinitePi fun _ ↦ measurable_id
    exact hc.comp (fun _ t ↦ (cor2WitEps t, cor2WitZVal a b θ.1.1 θ.1.2 t))
      (fun _ ↦ heps_m.prodMk (hz_m θ))
  have hident : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ) := fun k θ ↦ by
    have hmk : Measurable (fun t : ℕ ↦ (cor2WitEps t, cor2WitZVal a b θ.1.1 θ.1.2 t)) :=
      heps_m.prodMk (hz_m θ)
    refine ⟨(hmk.comp (measurable_pi_apply k)).aemeasurable,
      (hmk.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 : (P θ).map (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω)) =
        ((P θ).map (fun ω : ℕ → ℕ ↦ ω k)).map
          (fun t : ℕ ↦ (cor2WitEps t, cor2WitZVal a b θ.1.1 θ.1.2 t)) :=
      (Measure.map_map hmk (measurable_pi_apply k)).symm
    have h2 : (P θ).map (fun ω ↦ (X θ ω, Z θ ω)) =
        ((P θ).map (fun ω : ℕ → ℕ ↦ ω 0)).map
          (fun t : ℕ ↦ (cor2WitEps t, cor2WitZVal a b θ.1.1 θ.1.2 t)) :=
      (Measure.map_map hmk (measurable_pi_apply 0)).symm
    rw [h1, h2, hmap_coord θ k, hmap_coord θ 0]
  have hint_coord : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (θ : Cor2WitΘ) (k : ℕ) (φ : ℕ → E),
      ∫ ω, φ (ω k) ∂P θ =
        ((4 * (θ.1.2 : ℝ))⁻¹) • ∑ t ∈ Finset.range (4 * θ.1.2), φ t := fun θ k φ ↦ by
    have hφ_m : Measurable φ := measurable_from_top
    have h1 : ∫ ω, φ (ω k) ∂P θ = ∫ t, φ t ∂((P θ).map (fun ω : ℕ → ℕ ↦ ω k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable hφ_m.aestronglyMeasurable).symm
    rw [h1, hmap_coord θ k, integral_discUnif4]
  have hzSign_abs : ∀ t : ℕ, |cor2WitZSign t| = 1 := fun t ↦ by
    dsimp only [cor2WitZSign]; split_ifs <;> norm_num
  have heps_abs : ∀ t : ℕ, |cor2WitEps t| = 1 := fun t ↦ by
    dsimp only [cor2WitEps]; split_ifs <;> norm_num
  have hZ_bd : ∀ (θ : Cor2WitΘ) (t : ℕ), ‖cor2WitZVal a b θ.1.1 θ.1.2 t‖ ≤
      Real.sqrt ((θ.1.2 : ℝ) * a) := fun θ t ↦ by
    dsimp only [cor2WitZVal]
    split_ifs with hlt
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, hzSign_abs t, one_mul,
        seqL2Basis.orthonormal.1 (t / 4), mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hexp_le : Real.exp (-b * (((t / 4 : ℕ) : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hb, Nat.cast_nonneg (α := ℝ) (t / 4)])
      calc (θ.1.2 : ℝ) * a * Real.exp (-b * (((t / 4 : ℕ) : ℝ) + 1))
          ≤ (θ.1.2 : ℝ) * a * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (θ.1.2 : ℝ) * a := mul_one _
    · rw [norm_zero]; exact Real.sqrt_nonneg _
  have hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ) := fun θ ↦
    MemLp.of_bound (hZ_seq_m 0 θ).aestronglyMeasurable (Real.sqrt ((θ.1.2 : ℝ) * a))
      (Eventually.of_forall fun ω ↦ hZ_bd θ (ω 0))
  have hquad_z : ∀ (d m r : ℕ),
      cor2WitZVal a b d m (4 * r + 1) = cor2WitZVal a b d m (4 * r) ∧
      cor2WitZVal a b d m (4 * r + 3) = cor2WitZVal a b d m (4 * r + 2) ∧
      cor2WitZVal a b d m (4 * r) + cor2WitZVal a b d m (4 * r + 2) = 0 := fun d m r ↦ by
    have hs0 : cor2WitZSign (4 * r) = 1 := by
      dsimp only [cor2WitZSign]; rw [show ((4 * r) / 2) % 2 = 0 by omega]; simp
    have hs1 : cor2WitZSign (4 * r + 1) = 1 := by
      dsimp only [cor2WitZSign]; rw [show ((4 * r + 1) / 2) % 2 = 0 by omega]; simp
    have hs2 : cor2WitZSign (4 * r + 2) = -1 := by
      dsimp only [cor2WitZSign]; rw [show ((4 * r + 2) / 2) % 2 = 1 by omega]; simp
    have hs3 : cor2WitZSign (4 * r + 3) = -1 := by
      dsimp only [cor2WitZSign]; rw [show ((4 * r + 3) / 2) % 2 = 1 by omega]; simp
    dsimp only [cor2WitZVal]
    rw [show (4 * r) / 4 = r by omega, show (4 * r + 1) / 4 = r by omega,
      show (4 * r + 2) / 4 = r by omega, show (4 * r + 3) / 4 = r by omega, hs0, hs1, hs2, hs3]
    refine ⟨rfl, rfl, ?_⟩
    split_ifs
    · rw [one_mul, neg_one_mul, neg_smul, add_neg_cancel]
    · simp
  have hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0 := fun θ ↦ by
    change ∫ ω, cor2WitZVal a b θ.1.1 θ.1.2 (ω 0) ∂P θ = 0
    rw [hint_coord θ 0, sum_range_four_mul]
    have h0 : ∀ r ∈ Finset.range θ.1.2,
        cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) + cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 1) +
          cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2) + cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 3) =
          0 := fun r _ ↦ by
      obtain ⟨h1, h2, h3⟩ := hquad_z θ.1.1 θ.1.2 r
      rw [h1, h2]
      calc cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) + cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) +
              cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2) +
              cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2)
          = (cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) + cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2)) +
              (cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) +
                cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2)) := by abel
        _ = 0 := by rw [h3, add_zero]
    rw [Finset.sum_eq_zero h0, smul_zero]
  have hcoveig : ∀ θ k, covOp (P θ) (Z θ) (seqL2Basis k) = (μ θ k) • seqL2Basis k :=
    fun θ k ↦ by
      have hm_pos : (0 : ℝ) < θ.1.2 := Nat.cast_pos.2 (hm_ge1 θ)
      refine ext_inner_right ℝ fun x ↦ ?_
      have h1 := inner_crossCovOp (hZ_lp2 θ) (hZ_lp2 θ) x (seqL2Basis k)
      rw [hZ_mean θ] at h1
      simp only [sub_zero] at h1
      have hcomm : (∫ ω, ⟪Z θ ω, x⟫_ℝ * ⟪Z θ ω, seqL2Basis k⟫_ℝ ∂P θ) =
          ∫ ω, ⟪Z θ ω, seqL2Basis k⟫_ℝ * ⟪Z θ ω, x⟫_ℝ ∂P θ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [show covOp (P θ) (Z θ) = crossCovOp (P θ) (Z θ) (Z θ) from rfl, h1, hcomm]
      change (∫ ω, ⟪cor2WitZVal a b θ.1.1 θ.1.2 (ω 0), seqL2Basis k⟫_ℝ *
          ⟪cor2WitZVal a b θ.1.1 θ.1.2 (ω 0), x⟫_ℝ ∂P θ) = ⟪(μ θ k) • seqL2Basis k, x⟫_ℝ
      rw [hint_coord θ 0 (fun t ↦ ⟪cor2WitZVal a b θ.1.1 θ.1.2 t, seqL2Basis k⟫_ℝ *
          ⟪cor2WitZVal a b θ.1.1 θ.1.2 t, x⟫_ℝ),
        sum_range_four_mul, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
      have hterm_r : ∀ r : ℕ,
          let ψ := fun t : ℕ ↦ ⟪cor2WitZVal a b θ.1.1 θ.1.2 t, seqL2Basis k⟫_ℝ *
            ⟪cor2WitZVal a b θ.1.1 θ.1.2 t, x⟫_ℝ
          ψ (4 * r) + ψ (4 * r + 1) + ψ (4 * r + 2) + ψ (4 * r + 3) =
            if r < θ.1.1 ∧ r = k then
              4 * (θ.1.2 : ℝ) * a * Real.exp (-b * ((k : ℝ) + 1)) * ⟪seqL2Basis k, x⟫_ℝ
            else 0 := fun r ↦ by
        intro ψ
        obtain ⟨h1z, h2z, h3z⟩ := hquad_z θ.1.1 θ.1.2 r
        have hψ1 : ψ (4 * r + 1) = ψ (4 * r) := by dsimp only [ψ]; rw [h1z]
        have hψ2 : ψ (4 * r + 2) = ψ (4 * r) := by
          dsimp only [ψ]
          have hneg : cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2) =
              -cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) := eq_neg_of_add_eq_zero_right h3z
          rw [hneg, inner_neg_left, inner_neg_left, neg_mul_neg]
        have hψ3 : ψ (4 * r + 3) = ψ (4 * r) := by dsimp only [ψ]; rw [h2z]; exact hψ2
        rw [hψ1, hψ2, hψ3]
        have hs0 : cor2WitZSign (4 * r) = 1 := by
          dsimp only [cor2WitZSign]; rw [show ((4 * r) / 2) % 2 = 0 by omega]; simp
        dsimp only [ψ, cor2WitZVal]
        rw [show (4 * r) / 4 = r by omega, hs0, one_mul]
        by_cases hr_lt : r < θ.1.1
        · simp only [hr_lt, ↓reduceIte, true_and, inner_smul_left, RCLike.conj_to_real]
          by_cases hrk : r = k
          · subst hrk
            simp only [↓reduceIte]
            rw [real_inner_self_eq_norm_sq, seqL2Basis.orthonormal.1 r, one_pow, mul_one]
            have hsq : Real.sqrt ((θ.1.2 : ℝ) * a * Real.exp (-b * ((r : ℝ) + 1))) *
                Real.sqrt ((θ.1.2 : ℝ) * a * Real.exp (-b * ((r : ℝ) + 1))) =
                (θ.1.2 : ℝ) * a * Real.exp (-b * ((r : ℝ) + 1)) :=
              Real.mul_self_sqrt (by positivity)
            calc _ = 4 * ((Real.sqrt ((θ.1.2 : ℝ) * a * Real.exp (-b * ((r : ℝ) + 1))) *
                    Real.sqrt ((θ.1.2 : ℝ) * a * Real.exp (-b * ((r : ℝ) + 1)))) *
                  ⟪seqL2Basis r, x⟫_ℝ) := by ring
              _ = _ := by rw [hsq]; ring
          · simp [seqL2Basis.orthonormal.2 hrk, hrk]
        · simp [hr_lt]
      simp_rw [hterm_r]
      dsimp only [μ]
      by_cases hk_lt : k < θ.1.1
      · simp only [hk_lt, ↓reduceIte]
        have hk_mem : k ∈ Finset.range θ.1.2 := Finset.mem_range.2 (hk_lt.trans_le θ.2.2)
        rw [Finset.sum_eq_single k]
        · simp only [hk_lt, and_self, ↓reduceIte]; field_simp [hm_pos.ne']
        · intro r _ hrk; simp [hrk]
        · intro hnot; exact (hnot hk_mem).elim
      · simp only [hk_lt, ↓reduceIte, zero_mul]
        have h0 : ∀ r ∈ Finset.range θ.1.2,
            (if r < θ.1.1 ∧ r = k then
              4 * (θ.1.2 : ℝ) * a * Real.exp (-b * ((k : ℝ) + 1)) * ⟪seqL2Basis k, x⟫_ℝ
            else 0) = 0 := fun r _ ↦ by
          split_ifs with h
          · exact (hk_lt (h.2 ▸ h.1)).elim
          · rfl
        rw [Finset.sum_eq_zero h0, mul_zero]
  have hμ_exp : ∀ θ (k : ℕ), μ θ k ≤ a * Real.exp (-b * ((k : ℝ) + 1)) := fun θ k ↦ by
    dsimp only [μ]; split_ifs <;> [exact le_rfl; positivity]
  have hε_lp2 : ∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ) :=
    fun k θ ↦
      MemLp.of_bound ((hX_seq_m k θ).aestronglyMeasurable.sub aestronglyMeasurable_const) 1
        (Eventually.of_forall fun ω ↦ by
          simp only [S, HSOp.op_zero, zero_apply, sub_zero, X_seq]
          rw [Real.norm_eq_abs, heps_abs])
  have hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0 := fun k θ ↦ by
    classical
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (hZ_seq_m k θ).comap_le
      ((hε_lp2 k θ).integrable one_le_two) (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn)
      ?_ stronglyMeasurable_zero.aestronglyMeasurable
    intro s hs _; rcases hs with ⟨B, hB, rfl⟩
    simp only [Pi.zero_apply, integral_zero]; symm
    rw [← integral_indicator ((hZ_seq_m k θ) hB)]
    have hfn : ((Z_seq k θ ⁻¹' B).indicator fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) =
        fun ω ↦ (if cor2WitZVal a b θ.1.1 θ.1.2 (ω k) ∈ B then cor2WitEps (ω k) else 0) := by
      ext ω
      by_cases hm : cor2WitZVal a b θ.1.1 θ.1.2 (ω k) ∈ B <;>
        simp [Z_seq, X_seq, S, Set.mem_preimage, hm]
    rw [hfn,
      hint_coord θ k (fun t ↦ if cor2WitZVal a b θ.1.1 θ.1.2 t ∈ B then cor2WitEps t else 0),
      sum_range_four_mul]
    have h0 : ∀ r ∈ Finset.range θ.1.2,
        (if cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) ∈ B then cor2WitEps (4 * r) else 0) +
          (if cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 1) ∈ B then cor2WitEps (4 * r + 1) else 0) +
          (if cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2) ∈ B then cor2WitEps (4 * r + 2) else 0) +
          (if cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 3) ∈ B then cor2WitEps (4 * r + 3) else 0) =
          0 := fun r _ ↦ by
      obtain ⟨h1z, h2z, _⟩ := hquad_z θ.1.1 θ.1.2 r
      have he0 : cor2WitEps (4 * r) = 1 := by
        dsimp only [cor2WitEps]; rw [show (4 * r) % 2 = 0 by omega]; simp
      have he1 : cor2WitEps (4 * r + 1) = -1 := by
        dsimp only [cor2WitEps]; rw [show (4 * r + 1) % 2 = 1 by omega]; simp
      have he2 : cor2WitEps (4 * r + 2) = 1 := by
        dsimp only [cor2WitEps]; rw [show (4 * r + 2) % 2 = 0 by omega]; simp
      have he3 : cor2WitEps (4 * r + 3) = -1 := by
        dsimp only [cor2WitEps]; rw [show (4 * r + 3) % 2 = 1 by omega]; simp
      rw [h1z, h2z, he0, he1, he2, he3]
      by_cases hB1 : cor2WitZVal a b θ.1.1 θ.1.2 (4 * r) ∈ B <;>
        by_cases hB2 : cor2WitZVal a b θ.1.1 θ.1.2 (4 * r + 2) ∈ B <;> simp [hB1, hB2]
    rw [Finset.sum_eq_zero h0, smul_zero]
  have hε_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
        (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ (1 : ℝ) :=
    fun k θ ↦ by
      have h1 : (fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω
        simp only [S, HSOp.op_zero, zero_apply, sub_zero, X_seq]
        rw [Real.norm_eq_abs, heps_abs, one_pow]
      rw [h1, condExp_const (hZ_seq_m k θ).comap_le (1 : ℝ)]
  exact ⟨hX_seq_m, hZ_seq_m, hindep, hident, hZ_lp2, hZ_mean, hcoveig, hμ_exp, hε_lp2, hε_ce,
    hε_var⟩

/-- **End-to-end probabilistic counterexample to the literal $o(\log n / n)$ statement of
Corollary 2 (`article.tex:3634`)**: for **every** $a > 0$ and $b > 0$, there exists a non-empty
family of probability distributions $\{P_\theta\}_{\theta \in \Theta}$ of $(X, Z) \in \mathbb{R}
\times \mathrm{SeqL2}$ satisfying **every** hypothesis of Corollary 2 (and Lemma 19, with
$\mathscr{S}_\theta = 0$, $C = 1$, $\sigma^2 = 1$, and $\mu_{\theta, k} \le a e^{-b(k+1)}$ for all
$\theta \in \Theta, k \in \mathbb{N}$) for which the uniform in-sample GCV ridge MSPE itself is
**not** $o(\log n / n)$. -/
theorem cor2_literal_littleO_counterexample {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (Θ Ω : Type) (_ : Nonempty Θ) (_ : MeasurableSpace Ω)
      (P : Θ → Measure Ω) (_ : ∀ θ, IsProbabilityMeasure (P θ))
      (X : Θ → Ω → ℝ) (Z : Θ → Ω → SeqL2)
      (X_seq : ℕ → Θ → Ω → ℝ) (Z_seq : ℕ → Θ → Ω → SeqL2)
      (S : Θ → HSOp SeqL2 ℝ) (μ : Θ → ℕ → ℝ),
      (∀ θ, ‖S θ‖ ≤ 1) ∧
      (∀ k θ, Measurable (X_seq k θ)) ∧
      (∀ k θ, Measurable (Z_seq k θ)) ∧
      (∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ)) ∧
      (∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
        (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ)) ∧
      (∀ θ, MemLp (Z θ) 2 (P θ)) ∧
      (∀ θ, ∫ ω, Z θ ω ∂P θ = 0) ∧
      (∀ θ k, covOp (P θ) (Z θ) (seqL2Basis k) = (μ θ k) • seqL2Basis k) ∧
      (∀ θ (k : ℕ), μ θ k ≤ a * Real.exp (-b * ((k : ℝ) + 1))) ∧
      (∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ)) ∧
      (∀ k θ,
        (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) |
          (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] =ᵐ[P θ] 0) ∧
      (∀ k θ,
        (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
          (inferInstance : MeasurableSpace SeqL2).comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ (1 : ℝ)) ∧
      ¬ ((fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
          ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(S θ).op (Z_seq i θ ω) -
              ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ)) =o[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) := by
  have hΘ_ne : Nonempty Cor2WitΘ := ⟨⟨(1, 1), le_rfl, le_rfl⟩⟩
  let P := cor2WitP
  let X_seq : ℕ → Cor2WitΘ → (ℕ → ℕ) → ℝ := fun k _ ω ↦ cor2WitEps (ω k)
  let Z_seq : ℕ → Cor2WitΘ → (ℕ → ℕ) → SeqL2 := fun k θ ω ↦ cor2WitZVal a b θ.1.1 θ.1.2 (ω k)
  let X : Cor2WitΘ → (ℕ → ℕ) → ℝ := fun _ ω ↦ cor2WitEps (ω 0)
  let Z : Cor2WitΘ → (ℕ → ℕ) → SeqL2 := fun θ ω ↦ cor2WitZVal a b θ.1.1 θ.1.2 (ω 0)
  let S : Cor2WitΘ → HSOp SeqL2 ℝ := fun _ ↦ 0
  let μ : Cor2WitΘ → ℕ → ℝ := fun θ k ↦
    if k < θ.1.1 then a * Real.exp (-b * ((k : ℝ) + 1)) else 0
  obtain ⟨hX_seq_m, hZ_seq_m, hindep, hident, hZ_lp2, hZ_mean, hcoveig, hμ_exp, hε_lp2, hε_ce,
      hε_var⟩ :=
    cor2_witness_family_props ha hb
  have hzSign_abs : ∀ t : ℕ, |cor2WitZSign t| = 1 := fun t ↦ by
    dsimp only [cor2WitZSign]; split_ifs <;> norm_num
  have heps_abs : ∀ t : ℕ, |cor2WitEps t| = 1 := fun t ↦ by
    dsimp only [cor2WitEps]; split_ifs <;> norm_num
  refine ⟨Cor2WitΘ, ℕ → ℕ, hΘ_ne, inferInstance, P, inferInstance, X, Z, X_seq, Z_seq, S, μ,
    fun _ ↦ by simp [S], hX_seq_m, hZ_seq_m, hindep, hident, hZ_lp2, hZ_mean, hcoveig, hμ_exp,
    hε_lp2, hε_ce, hε_var, ?_⟩
  intro ho
  have hbd := (Asymptotics.isLittleO_iff.1 ho) (by positivity : 0 < (100 * b)⁻¹)
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_ge (Real.exp (max (max (8 * b) (40 / (a * b))) (1 / b) + 1) + 1)
  have hlow_ev : ∀ᶠ (n : ℕ) in atTop,
      0 < Real.log (n : ℝ) / (n : ℝ) ∧
        (50 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤
          sSup (Set.range fun θ : Cor2WitΘ ↦
            ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖(S θ).op (Z_seq i θ ω) -
                ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) := by
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn_m
    have hn1 : 1 ≤ n := le_trans (by norm_num) (le_of_max_le_right hn_m)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hn_ge : Real.exp (max (max (8 * b) (40 / (a * b))) (1 / b) + 1) ≤ (n : ℝ) := by
      have h := hN₀.trans (Nat.cast_le.2 (le_of_max_le_left hn_m)); linarith
    have hlog_ge : max (max (8 * b) (40 / (a * b))) (1 / b) + 1 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hn_ge; rwa [Real.log_exp] at h
    have hlog_8b : 8 * b ≤ Real.log (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (by linarith)
    have hlog_ab : 40 / (a * b) ≤ Real.log (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (by linarith)
    have hlog_1b : 1 / b ≤ Real.log (n : ℝ) := (le_max_right _ _).trans (by linarith)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hb, hlog_8b]
    let d : ℕ := Nat.floor (Real.log (n : ℝ) / (4 * b))
    have hd_le_log : (d : ℝ) ≤ Real.log (n : ℝ) / (4 * b) := Nat.floor_le (by positivity)
    have hd_ge_log : Real.log (n : ℝ) / (8 * b) ≤ (d : ℝ) := by
      have h1 : Real.log (n : ℝ) / (4 * b) - 1 < (d : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h2 : 2 ≤ Real.log (n : ℝ) / (4 * b) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hlog_8b]
      have h3 : Real.log (n : ℝ) / (8 * b) = (Real.log (n : ℝ) / (4 * b)) / 2 := by ring
      linarith only [h1, h2, h3]
    have hd1 : 1 ≤ d := by
      have h : (1 : ℝ) ≤ (d : ℝ) :=
        ((le_div_iff₀ (by positivity)).2 (by linarith only [hlog_8b])).trans hd_ge_log
      exact_mod_cast h
    have hdn : d ≤ n := by
      have he1 : Real.log (n : ℝ) / 2 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
        have h := Real.add_one_le_exp (Real.log (n : ℝ) / 2); linarith only [h]
      have he2 : 1 / (2 * b) ≤ Real.exp (Real.log (n : ℝ) / 2) := by
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) / 2)
        have h2 : 1 / (2 * b) ≤ Real.log (n : ℝ) / 2 := by
          have hrw : 1 / (2 * b) = (1 / b) / 2 := by ring
          rw [hrw]; exact div_le_div_of_nonneg_right hlog_1b (by norm_num)
        linarith only [h1, h2]
      have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
        calc (d : ℝ)
            ≤ Real.log (n : ℝ) / (4 * b) := hd_le_log
          _ = (Real.log (n : ℝ) / 2) * (1 / (2 * b)) := by ring
          _ ≤ Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 2) :=
              mul_le_mul he1 he2 (by positivity) (Real.exp_nonneg _)
          _ = (n : ℝ) := by
              rw [← Real.exp_add, add_halves, Real.exp_log hn_pos]
      exact_mod_cast hd_le_n
    let θ_n : Cor2WitΘ := ⟨(d, n), hd1, hdn⟩
    have h5d_cmin : 5 * (d : ℝ) / (n : ℝ) ≤ (a * Real.exp (-(Real.log (n : ℝ) / 4))) / 4 := by
      have he2 : Real.log (n : ℝ) / 2 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
        have h := Real.add_one_le_exp (Real.log (n : ℝ) / 2); linarith only [h]
      have he4 : 10 / (a * b) ≤ Real.exp (Real.log (n : ℝ) / 4) := by
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) / 4)
        have h2 : 10 / (a * b) ≤ Real.log (n : ℝ) / 4 := by
          rw [show 10 / (a * b) = (40 / (a * b)) / 4 by ring]
          exact div_le_div_of_nonneg_right hlog_ab (by norm_num)
        linarith only [h1, h2]
      have hn_prod : (n : ℝ) = Real.exp (Real.log (n : ℝ) / 4) *
          (Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add,
          show Real.log (n : ℝ) / 4 + (Real.log (n : ℝ) / 2 + Real.log (n : ℝ) / 4) =
            Real.log (n : ℝ) by ring,
          Real.exp_log hn_pos]
      have hprod_ge : Real.exp (Real.log (n : ℝ) / 4) * (5 * Real.log (n : ℝ) / (a * b)) ≤
          (n : ℝ) := by
        refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans_eq hn_prod.symm
        calc 5 * Real.log (n : ℝ) / (a * b)
            = (Real.log (n : ℝ) / 2) * (10 / (a * b)) := by ring
          _ ≤ Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 4) :=
              mul_le_mul he2 he4 (by positivity) (Real.exp_nonneg _)
      have h5log : 5 * Real.log (n : ℝ) / (4 * b * (n : ℝ)) ≤
          (a * Real.exp (-(Real.log (n : ℝ) / 4))) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        calc 5 * Real.log (n : ℝ) * 4
            = (4 * a * b) * (Real.exp (Real.log (n : ℝ) / 4) *
                Real.exp (-(Real.log (n : ℝ) / 4))) *
                (5 * Real.log (n : ℝ) / (a * b)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
              field_simp [ha.ne', hb.ne']
          _ = a * Real.exp (-(Real.log (n : ℝ) / 4)) * (4 * b *
                (Real.exp (Real.log (n : ℝ) / 4) * (5 * Real.log (n : ℝ) / (a * b)))) := by ring
          _ ≤ a * Real.exp (-(Real.log (n : ℝ) / 4)) * (4 * b * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprod_ge (by positivity)) (by positivity)
      refine le_trans ?_ h5log
      calc 5 * (d : ℝ) / (n : ℝ)
          ≤ 5 * (Real.log (n : ℝ) / (4 * b)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hd_le_log]) hn_pos.le
        _ = 5 * Real.log (n : ℝ) / (4 * b * (n : ℝ)) := by ring
    have ⟨hfrob_int, hmspe_eq⟩ := cor2_mspe_eq_frob_of_zero_op (P₀ := P θ_n) (n := n)
      (hX_seq_m · θ_n) (hZ_seq_m · θ_n) (hindep θ_n) (fun k ω ↦ heps_abs (ω k))
      (hε_lp2 · θ_n) (hε_ce · θ_n)
    have ⟨hhit_int, hhit_ge⟩ := cor2_expected_hit_coords_ge hd1 hdn
    have hpt_frob : ∀ ω : ℕ → ℕ,
        (16 / 25 : ℝ) *
            (∑ r : Fin d,
              ({ω' : ℕ → ℕ | ∃ i : Fin n, ω' i / 4 = r.1}).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
          ∑ j : Fin n, ∑ i : Fin n,
            ridgeHatMatrix (normGramMatrix (fun k : Fin n ↦ Z_seq k θ_n ω))
              (ridgeGCVGamma (normGramMatrix (fun k : Fin n ↦ Z_seq k θ_n ω))) i j ^ 2 :=
      fun ω ↦ by
        let c : Fin d → ℝ := fun r ↦ a * Real.exp (-b * ((r.1 : ℝ) + 1))
        let v : Fin d → Fin n → ℝ := fun r i ↦
          if ω i / 4 = r.1 then cor2WitZSign (ω i) else 0
        have hc_min : ∀ r : Fin d, a * Real.exp (-(Real.log (n : ℝ) / 4)) ≤ c r := fun r ↦ by
          dsimp only [c]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha.le
          have hr1 : (r.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
          have h1 : b * ((r.1 : ℝ) + 1) ≤ b * (Real.log (n : ℝ) / (4 * b)) :=
            mul_le_mul_of_nonneg_left (hr1.trans hd_le_log) hb.le
          have h2 : b * (Real.log (n : ℝ) / (4 * b)) = Real.log (n : ℝ) / 4 := by
            field_simp [hb.ne']
          linarith only [h1, h2]
        have horth : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → dotProduct (v r₁) (v r₂) = 0 :=
          fun r₁ r₂ hne ↦ by
            dsimp only [dotProduct, v]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases h1 : ω i / 4 = r₁.1
            · have h12 : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
              simp [h1, h12]
            · simp [h1]
        have hK_eq : ∀ p q : Fin n,
            normGramMatrix (fun k : Fin n ↦ Z_seq k θ_n ω) p q =
              ∑ r : Fin d, c r * v r p * v r q := fun p q ↦ by
          dsimp only [normGramMatrix, Z_seq, cor2WitZVal, θ_n, v, c]
          by_cases hp_lt : ω p / 4 < d
          · simp only [hp_lt, ↓reduceIte]
            by_cases hpq : ω q / 4 = ω p / 4
            · have hq_lt : ω q / 4 < d := hpq ▸ hp_lt
              simp only [hq_lt, ↓reduceIte]
              rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hpq,
                real_inner_self_eq_norm_sq, seqL2Basis.orthonormal.1 (ω p / 4), one_pow, mul_one]
              let r₀ : Fin d := ⟨ω p / 4, hp_lt⟩
              rw [Finset.sum_eq_single r₀]
              · simp only [r₀, ↓reduceIte]
                have hsq : Real.sqrt ((n : ℝ) * a *
                      Real.exp (-b * (((ω p / 4 : ℕ) : ℝ) + 1))) *
                    Real.sqrt ((n : ℝ) * a *
                      Real.exp (-b * (((ω p / 4 : ℕ) : ℝ) + 1))) =
                    (n : ℝ) * a * Real.exp (-b * (((ω p / 4 : ℕ) : ℝ) + 1)) :=
                  Real.mul_self_sqrt (by positivity)
                calc _ = (cor2WitZSign (ω p) * cor2WitZSign (ω q) *
                        (Real.sqrt ((n : ℝ) * a * Real.exp (-b * (((ω p / 4 : ℕ) : ℝ) + 1))) *
                          Real.sqrt ((n : ℝ) * a * Real.exp (-b * (((ω p / 4 : ℕ) : ℝ) + 1))))) /
                        (n : ℝ) := by ring
                  _ = _ := by rw [hsq]; field_simp [hn_pos.ne']
              · intro r _ hrr₀
                have hne : ω p / 4 ≠ r.1 := fun h ↦ hrr₀ (Fin.ext h.symm)
                simp [hne]
              · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
            · by_cases hq_lt : ω q / 4 < d
              · simp only [hq_lt, ↓reduceIte, inner_smul_left, inner_smul_right,
                  RCLike.conj_to_real, seqL2Basis.orthonormal.2 (Ne.symm hpq), mul_zero, zero_div]
                symm
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                by_cases hpr : ω p / 4 = r.1
                · have hqr : ω q / 4 ≠ r.1 := fun h ↦ hpq (h.trans hpr.symm)
                  simp [hpr, hqr]
                · simp [hpr]
              · simp only [hq_lt, ↓reduceIte, inner_zero_right, zero_div]
                symm
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                have hqr : ω q / 4 ≠ r.1 := fun h ↦ hq_lt (h ▸ r.2)
                simp [hqr]
          · simp only [hp_lt, ↓reduceIte, inner_zero_left, zero_div]
            symm
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hpr : ω p / 4 ≠ r.1 := fun h ↦ hp_lt (h ▸ r.2)
            simp [hpr]
        have hfrob := cor2_frob_lower_of_orth_cols hn1 hd1 (fun r ↦ by dsimp only [c]; positivity)
          hc_min v horth h5d_cmin hK_eq
        refine (le_of_eq ?_).trans hfrob
        congr 1
        have hhit_iff : ∀ r : Fin d,
            (1 ≤ dotProduct (v r) (v r)) ↔ ∃ i : Fin n, ω i / 4 = r.1 := fun r ↦ by
          dsimp only [dotProduct, v]
          constructor
          · intro h1
            by_contra hnot
            push Not at hnot
            have h0 : (∑ i : Fin n,
                (if ω i / 4 = r.1 then cor2WitZSign (ω i) else 0) *
                  (if ω i / 4 = r.1 then cor2WitZSign (ω i) else 0)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp [hnot i]
            linarith only [h1, h0]
          · rintro ⟨i₀, hi₀⟩
            have hsq1 : ∀ i : Fin n,
                (if ω i / 4 = r.1 then cor2WitZSign (ω i) else 0) *
                  (if ω i / 4 = r.1 then cor2WitZSign (ω i) else 0) =
                  if ω i / 4 = r.1 then 1 else 0 := fun i ↦ by
              by_cases h : ω i / 4 = r.1
              · rw [ite_eq_left h, ite_eq_left h, ← sq, ← sq_abs, hzSign_abs, one_pow]
              · simp [h]
            simp_rw [hsq1]
            have hle := Finset.single_le_sum
              (f := fun i : Fin n ↦ if ω i / 4 = r.1 then (1 : ℝ) else 0)
              (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
            simpa [hi₀] using hle
        calc (∑ r : Fin d,
                ({ω' : ℕ → ℕ | ∃ i : Fin n, ω' i / 4 = r.1}).indicator (fun _ ↦ (1 : ℝ)) ω)
            = ∑ r : Fin d, if ∃ i : Fin n, ω i / 4 = r.1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun r _ ↦ by
                by_cases h : ∃ i : Fin n, ω i / 4 = r.1 <;> simp [Set.mem_ofPred_eq, h]
          _ = ∑ r : Fin d, if 1 ≤ dotProduct (v r) (v r) then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun r _ ↦ by simp [hhit_iff r]
          _ = ((Finset.univ.filter fun r : Fin d ↦ 1 ≤ dotProduct (v r) (v r)).card : ℝ) := by
              simp [Finset.sum_boole]
    have hint_frob_ge : (16 / 25 : ℝ) * ((d : ℝ) / 2) ≤
        ∫ ω, (∑ j : Fin n, ∑ i : Fin n,
          ridgeHatMatrix (normGramMatrix (fun k : Fin n ↦ Z_seq k θ_n ω))
            (ridgeGCVGamma (normGramMatrix (fun k : Fin n ↦ Z_seq k θ_n ω))) i j ^ 2) ∂P θ_n := by
      let hitFn : (ℕ → ℕ) → ℝ := fun ω ↦
        ∑ r : Fin d, ({ω' : ℕ → ℕ | ∃ i : Fin n, ω' i / 4 = r.1}).indicator (fun _ ↦ (1 : ℝ)) ω
      have hhit_int' : Integrable hitFn (P θ_n) := hhit_int
      have hm1 := integral_mono (hhit_int'.const_mul (16 / 25 : ℝ)) hfrob_int hpt_frob
      rw [integral_const_mul] at hm1
      have hhit_ge' : (d : ℝ) / 2 ≤ ∫ ω, hitFn ω ∂P θ_n := hhit_ge
      exact (mul_le_mul_of_nonneg_left hhit_ge' (by norm_num)).trans hm1
    have hθn_ge : (50 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ_n).op (Z_seq i θ_n ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ_n ω) (fun k ↦ X_seq k θ_n ω) i‖ ^ 2) ∂P θ_n := by
      dsimp only [S]
      rw [hmspe_eq]
      calc (50 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ))
          ≤ (25 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (by linarith only [hb])) (div_nonneg hlog_pos.le hn_pos.le)
        _ = (n : ℝ)⁻¹ * ((16 / 25 : ℝ) * ((Real.log (n : ℝ) / (8 * b)) / 2)) := by ring
        _ ≤ (n : ℝ)⁻¹ * ((16 / 25 : ℝ) * ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hd_ge_log zero_le_two) (by norm_num))
              (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hint_frob_ge (by positivity)
    have hbdd_sup : BddAbove (Set.range fun θ : Cor2WitΘ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) := by
      have h19 := (lemma19_ridge_gcv_mspe_upper_bound P S zero_lt_one zero_lt_one
        (fun _ ↦ by simp [S]) hX_seq_m hZ_seq_m hindep hident hZ_lp2 hZ_mean
        (fun _ ↦ seqL2Basis) hcoveig hε_lp2 hε_ce hε_var hn1).2.1
      have hsum_e : Summable (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) :=
        summable_exp_decay hb
      refine ⟨1 * ((n : ℝ)⁻¹ * (∑' k : ℕ, a * Real.exp (-b * ((k : ℝ) + 1))) + 1), ?_⟩
      rintro _ ⟨θ, rfl⟩
      refine (h19 θ).trans ?_
      rw [one_pow, max_self, one_mul]
      have hμ0 : ∀ k, 0 ≤ μ θ k := fun k ↦ by
        dsimp only [μ]; split_ifs <;> [positivity; exact le_rfl]
      have hbdd_inf : BddBelow ((fun γ : ℝ ↦
          (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (μ θ k) γ) + γ) '' Set.Ioi 0) :=
        ⟨0, by
          rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
          have hts : 0 ≤ ∑' k : ℕ, min (μ θ k) γ := tsum_nonneg fun k ↦ le_min (hμ0 k) hγ.le
          positivity⟩
      refine (csInf_le hbdd_inf ⟨1, zero_lt_one, rfl⟩).trans ?_
      dsimp only; rw [one_mul]
      have hs_min : Summable (fun k : ℕ ↦ min (μ θ k) 1) :=
        Summable.of_nonneg_of_le (fun k ↦ le_min (hμ0 k) zero_le_one)
          (fun k ↦ (min_le_left _ _).trans (hμ_exp θ k)) hsum_e
      have hts_le : (∑' k : ℕ, min (μ θ k) 1) ≤
          ∑' k : ℕ, a * Real.exp (-b * ((k : ℝ) + 1)) :=
        Summable.tsum_le_tsum (fun k ↦ (min_le_left _ _).trans (hμ_exp θ k)) hs_min hsum_e
      have hm := mul_le_mul_of_nonneg_left hts_le (by positivity : 0 ≤ (n : ℝ)⁻¹)
      linarith only [hm]
    exact ⟨div_pos hlog_pos hn_pos, hθn_ge.trans (le_csSup hbdd_sup ⟨θ_n, rfl⟩)⟩
  obtain ⟨n, hn_up, hn_pos_g, hn_low⟩ := (hbd.and hlow_ev).exists
  have hsup_nn : 0 ≤ sSup (Set.range fun θ : Cor2WitΘ ↦
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(S θ).op (Z_seq i θ ω) -
          ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) :=
    (mul_nonneg (by positivity) hn_pos_g.le).trans hn_low
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, Real.norm_eq_abs, abs_of_pos hn_pos_g] at hn_up
  have h100_lt_50 : (100 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) <
      (50 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) :=
    mul_lt_mul_of_pos_right (inv_strictAnti₀ (by positivity) (by linarith only [hb])) hn_pos_g
  linarith only [hn_up, hn_low, h100_lt_50]

end Corollary2Counterexample

end Papers.arxiv_2101_07108
