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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2101_07108.GHCMUniformLevel
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Linear Function-on-Function Ridge Regression and Closed-Ray GCV Bounds (§4.3, §C.4)

Formalization of **Section 4.3 (`article.tex:849–889`)** and **Appendix C.4
(`article.tex:3318–3598`)** of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence
Testing in Hilbert Spaces with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Equations (16)–(18) (`article.tex:851–860`)**: Hilbertian linear regression model
  `eq16_17_condExp_hilbertian_linear_model` and square-summable kernel / Hilbert–Schmidt norm
  equivalence `eq18_hsNorm_sq_double_tsum`.
- **Lemma 16 (`lem:representer-theorem`, `article.tex:3323–3363`)**: `lemma16_representer_theorem`.
- **Equations (19), (21), (22) (`article.tex:862–888`)**: basis-free operator ridge estimator
  `ridgeOperator`, unique global optimality `eq19_ridgeOperator_unique_minimizer`, shrinkage matrix
  `ridgeHatMatrix`, and fitted-value identity `eq21_22_ridgeOperator_fitted_eq`.
- **Equation (20) (`article.tex:869–875, 3576`)**: Borel-measurable closed-ray $[0, \infty)$ GCV
  selector `ridgeGCVGamma` and open-ray emptiness counterexample
  `eq20_open_ray_argmin_empty_counterexample`.
- **Lemma 17 (`lem:deterministic-regression-mse-bound`, `article.tex:3365–3451`)**:
  `lemma17_ridge_conditional_mspe_bound` and `lemma17_ridge_conditional_mspe_data_driven`.
- **Lemma 18 (`lem:koltchinskii`, `article.tex:3455–3559`)**:
  `lemma18_koltchinskii_expected_min_eigenvalues` and `lemma18_koltchinskii_mercer_nat`.
- **Lemma 19 (`lem:regression-gamma-hat-upper-bound`, `article.tex:3564–3597`)**:
  `lemma19_ridge_gcv_mspe_upper_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Equations (16)–(18): Hilbertian Linear Model and Hilbert–Schmidt Kernel Expansion -/

/-- **Equations (16)–(17) (`eq:x_mod`, `eq:y_mod`, `article.tex:851–855`)**: under the Hilbertian
linear model $X = \mathscr{S}(Z) + \varepsilon$ with $\mathscr{S} \in \mathrm{HS}(\mathcal{H}_Z,
\mathcal{H}_X)$, integrable $Z$, and $\mathbb{E}[\varepsilon \mid Z] =^{\mathrm{a.s.}} 0$, the
conditional expectation satisfies $\mathbb{E}[X \mid Z] =^{\mathrm{a.s.}} \mathscr{S}(Z)$. -/
theorem eq16_17_condExp_hilbertian_linear_model {Ω H_Z H_X : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (S : HSOp H_Z H_X) {Z : Ω → H_Z} {ε : Ω → H_X}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z P) (hε_int : Integrable ε P)
    (hε_ce : P[ε | mZ.comap Z] =ᵐ[P] 0) :
    P[(fun ω ↦ S.op (Z ω) + ε ω) | mZ.comap Z] =ᵐ[P] fun ω ↦ S.op (Z ω) := by
  have hSZ_int : Integrable (fun ω ↦ S.op (Z ω)) P := S.op.integrable_comp hZ_int
  have hSZ_sm : StronglyMeasurable[mZ.comap Z] (fun ω ↦ S.op (Z ω)) :=
    S.op.continuous.comp_stronglyMeasurable (comap_measurable Z).stronglyMeasurable
  filter_upwards [condExp_add hSZ_int hε_int (mZ.comap Z), hε_ce] with ω hadd h0
  rw [Pi.add_apply] at hadd
  change P[(fun ω' ↦ S.op (Z ω')) + ε | mZ.comap Z] ω = S.op (Z ω)
  rw [hadd, condExp_of_stronglyMeasurable hZ_meas.comap_le hSZ_sm hSZ_int, h0, Pi.zero_apply,
    add_zero]

/-- **Equation (18) (`eq:process-linear-operator`, `article.tex:856–860`)**: for any Hilbert–Schmidt
operator $\mathscr{S} \in \mathrm{HS}(\mathcal{H}_Z, \mathcal{H}_X)$ and orthonormal bases
$(e_j)$ of $\mathcal{H}_Z$ and $(f_k)$ of $\mathcal{H}_X$ (e.g. $L^2([0, 1], \mathbb{R})$),
the squared Hilbert–Schmidt norm equals the double $L^2$ kernel sum
$\lVert \mathscr{S} \rVert_{\mathrm{HS}}^2 = \sum_k \sum_j \langle \mathscr{S}(e_j), f_k \rangle^2
= \sum_k \lVert \mathscr{S}^*(f_k) \rVert^2$. -/
theorem eq18_hsNorm_sq_double_tsum {ι_Z ι_X H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    (S : HSOp H_Z H_X) (b_Z : HilbertBasis ι_Z ℝ H_Z) (b_X : HilbertBasis ι_X ℝ H_X) :
    Summable (fun k : ι_X ↦ ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) ∧
    (∑' k : ι_X, ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) = ‖S‖ ^ 2 ∧
    (∑' k : ι_X, ∑' j : ι_Z, ⟪S.op (b_Z j), b_X k⟫_ℝ ^ 2) = ‖S‖ ^ 2 := by
  have hadj_parseval : ∀ k : ι_X,
      HasSum (fun j : ι_Z ↦ ⟪S.op (b_Z j), b_X k⟫_ℝ ^ 2)
        (‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) := fun k ↦ by
    have h1 := b_Z.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint S.op (b_X k))
      (ContinuousLinearMap.adjoint S.op (b_X k))
    simp only [real_inner_self_eq_norm_sq] at h1
    refine h1.congr_fun fun j ↦ ?_
    rw [real_inner_comm (ContinuousLinearMap.adjoint S.op (b_X k)) (b_Z j), ← sq,
      adjoint_inner_left, real_inner_comm]
  have hcol_parseval : ∀ j : ι_Z,
      HasSum (fun k : ι_X ↦ ⟪S.op (b_Z j), b_X k⟫_ℝ ^ 2) (‖S.op (b_Z j)‖ ^ 2) := fun j ↦ by
    simpa only [real_inner_comm (S.op (b_Z j)) (b_X _), ← sq, real_inner_self_eq_norm_sq] using
      b_X.hasSum_inner_mul_inner (S.op (b_Z j)) (S.op (b_Z j))
  have henn_eq :
      (∑' k : ι_X, ENNReal.ofReal (‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2)) =
        S.op.hilbertSchmidtEnergy b_Z := by
    calc (∑' k : ι_X, ENNReal.ofReal (‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2))
        = ∑' k : ι_X, ∑' j : ι_Z, ENNReal.ofReal (⟪S.op (b_Z j), b_X k⟫_ℝ ^ 2) := by
          refine tsum_congr fun k ↦ ?_
          rw [← (hadj_parseval k).tsum_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hadj_parseval k).summable]
      _ = ∑' j : ι_Z, ∑' k : ι_X, ENNReal.ofReal (⟪S.op (b_Z j), b_X k⟫_ℝ ^ 2) :=
          tsum_comm
      _ = S.op.hilbertSchmidtEnergy b_Z := by
          rw [hilbertSchmidtEnergy_def]
          refine tsum_congr fun j ↦ ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hcol_parseval j).summable,
            (hcol_parseval j).tsum_eq, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hne_top : S.op.hilbertSchmidtEnergy b_Z ≠ ⊤ :=
    (isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S.op b_Z).1 S.isHS
  have hsum_adj : Summable (fun k : ι_X ↦ ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) := by
    have hs := ENNReal.summable_toReal (henn_eq ▸ hne_top)
    exact hs.congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hcol_enn :
      (∑' j : ι_Z, ENNReal.ofReal (‖S.op (b_Z j)‖ ^ 2)) = S.op.hilbertSchmidtEnergy b_Z := by
    rw [hilbertSchmidtEnergy_def]
    exact tsum_congr fun j ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hsum_col : Summable (fun j : ι_Z ↦ ‖S.op (b_Z j)‖ ^ 2) := by
    have hs := ENNReal.summable_toReal (hcol_enn ▸ hne_top)
    exact hs.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hS_norm_sq : (∑' j : ι_Z, ‖S.op (b_Z j)‖ ^ 2) = ‖S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, HSOp.inner_eq_tsum S S b_Z]
    exact tsum_congr fun j ↦ (real_inner_self_eq_norm_sq _).symm
  have hval_adj : (∑' k : ι_X, ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) = ‖S‖ ^ 2 := by
    have h1 : ENNReal.ofReal (∑' k : ι_X, ‖ContinuousLinearMap.adjoint S.op (b_X k)‖ ^ 2) =
        ENNReal.ofReal (∑' j : ι_Z, ‖S.op (b_Z j)‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_adj,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_col, henn_eq, hcol_enn]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _), hS_norm_sq] at h2
  refine ⟨hsum_adj, hval_adj, ?_⟩
  rw [← hval_adj]
  exact tsum_congr fun k ↦ (hadj_parseval k).tsum_eq

/-! ## 2. Gram Matrices, Ordered Clamped Eigenvalues, and Lemma 16 (Representer Theorem) -/

/-- Unnormalized Gram matrix $K_{\mathrm{raw}} \in \mathbb{R}^{n \times n}$ with entries
$(K_{\mathrm{raw}})_{ij} = \langle z_i, z_j \rangle$ (`article.tex:3325, 3368`). -/
@[expose] noncomputable def rawGramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ⟪z i, z j⟫_ℝ

/-- Sample-size-normalized Gram matrix $K \in \mathbb{R}^{n \times n}$ with entries
$K_{ij} = \langle z_i, z_j \rangle / n$ (`article.tex:872, 3460`). -/
@[expose] noncomputable def normGramMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (z : Fin n → H) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ⟪z i, z j⟫_ℝ / (n : ℝ)

/-- Symmetric part $\frac{1}{2}(K + K^\top)$ of a real $n \times n$ matrix. -/
noncomputable def symmMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2⁻¹ : ℝ) • (K + Kᵀ)

theorem isHermitian_symmMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (symmMat K).IsHermitian := by
  ext i j
  simp only [symmMat, conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem symmMat_eq_self {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    symmMat K = K := by
  ext i j
  have hij : Kᵀ i j = K i j := by
    have h := congrFun (congrFun hK.eq i) j
    simpa only [conjTranspose_apply, star_trivial, Matrix.transpose_apply] using h
  simp only [symmMat, Matrix.smul_apply, Matrix.add_apply, hij, smul_eq_mul]
  ring

/-- Ordered non-negative eigenvalues $\hat{\mu}_1 \ge \dots \ge \hat{\mu}_n \ge 0$ of the symmetric
part of $K \in \mathbb{R}^{n \times n}$, coinciding with `hK.isHermitian.eigenvalues₀` whenever $K$
is positive semidefinite (`article.tex:872, 3460`). -/
noncomputable def gramEig {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  max ((isHermitian_symmMat K).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) 0

theorem gramEig_nonneg {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ gramEig K i :=
  le_max_right _ _

theorem gramEig_antitone {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Antitone (gramEig K) := fun _ _ hij ↦
  max_le_max_right 0 ((isHermitian_symmMat K).eigenvalues₀_antitone hij)

theorem gramEig_eq_eigenvalues₀ {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (i : Fin n) :
    gramEig K i = hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  dsimp only [gramEig]
  have heq : (isHermitian_symmMat K).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) =
      hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
    congr 1
    exact symmMat_eq_self hK.isHermitian
  rw [heq, max_eq_left (hK.eigenvalues₀_nonneg _)]

@[simp]
theorem gramEig_zero {n : ℕ} (i : Fin n) : gramEig (0 : Matrix (Fin n) (Fin n) ℝ) i = 0 := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.zero
  rw [gramEig_eq_eigenvalues₀ h0]
  have hz := h0.isHermitian.abs_eigenvalues₀_le_of_entry_le (β := 0) (fun _ _ ↦ by simp)
    (Fin.cast (Fintype.card_fin n).symm i)
  simpa using hz

theorem gramEig_smul_of_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    gramEig (c • K) i = c * gramEig K i := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hcK : (c • K).PosSemidef := hK.smul hc
    rw [gramEig_eq_eigenvalues₀ hcK, gramEig_eq_eigenvalues₀ hK]
    let hsymK := isSymmetric_toEuclideanLin_iff.mpr hK.isHermitian
    let hsymc := isSymmetric_toEuclideanLin_iff.mpr hcK.isHermitian
    let w : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      hsymK.eigenvectorBasis finrank_euclideanSpace
    have hwc : ∀ idx : Fin (Fintype.card (Fin n)),
        (c • K).toEuclideanLin (w idx) =
          ((c * hK.isHermitian.eigenvalues₀ idx : ℝ) : ℝ) • w idx := fun idx ↦ by
      have hlin : (c • K).toEuclideanLin (w idx) = c • K.toEuclideanLin (w idx) := by
        simp [Matrix.toEuclideanLin]
      rw [hlin, hsymK.apply_eigenvectorBasis finrank_euclideanSpace idx, smul_smul]
      rfl
    have hant : Antitone (fun idx ↦ c * hK.isHermitian.eigenvalues₀ idx) :=
      fun a b hab ↦ mul_le_mul_of_nonneg_left (hK.isHermitian.eigenvalues₀_antitone hab) hc
    have heq := hsymc.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hant hwc
    exact congrFun heq (Fin.cast (Fintype.card_fin n).symm i)

theorem continuous_gramEig {n : ℕ} (i : Fin n) :
    Continuous (fun K : Matrix (Fin n) (Fin n) ℝ ↦ gramEig K i) := by
  have hg : Continuous (fun A : Fin n → Fin n → ℝ ↦ gramEig (Matrix.of A) i) := by
    dsimp only [gramEig]
    refine Continuous.max ?_ continuous_const
    rw [Metric.continuous_iff]
    intro K₁ ε hε
    refine ⟨ε / ((n : ℝ) + 1), by positivity, fun K₂ hdist ↦ ?_⟩
    have hentry : ∀ p q : Fin n,
        ‖symmMat (Matrix.of K₂) p q - symmMat (Matrix.of K₁) p q‖ ≤ dist K₂ K₁ := fun p q ↦ by
      have h1 : ‖K₂ p q - K₁ p q‖ ≤ dist K₂ K₁ := by
        simpa only [dist_eq_norm] using
          (dist_le_pi_dist (K₂ p) (K₁ p) q).trans (dist_le_pi_dist K₂ K₁ p)
      have h2 : ‖K₂ q p - K₁ q p‖ ≤ dist K₂ K₁ := by
        simpa only [dist_eq_norm] using
          (dist_le_pi_dist (K₂ q) (K₁ q) p).trans (dist_le_pi_dist K₂ K₁ q)
      simp only [symmMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Real.norm_eq_abs] at h1 h2 ⊢
      have hrewrite : 2⁻¹ * (K₂ p q + K₂ q p) - 2⁻¹ * (K₁ p q + K₁ q p) =
          2⁻¹ * (K₂ p q - K₁ p q) + 2⁻¹ * (K₂ q p - K₁ q p) := by ring
      rw [hrewrite]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        linarith)
    have hbd := (isHermitian_symmMat (Matrix.of K₂)).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_symmMat (Matrix.of K₁)) hentry (Fin.cast (Fintype.card_fin n).symm i)
    have hcard_cast : ((Fintype.card (Fin n) : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Fintype.card_fin n
    rw [hcard_cast] at hbd
    rw [Real.dist_eq]
    calc |(isHermitian_symmMat (Matrix.of K₂)).eigenvalues₀ _ -
            (isHermitian_symmMat (Matrix.of K₁)).eigenvalues₀ _|
        ≤ (n : ℝ) * dist K₂ K₁ := hbd
      _ ≤ ((n : ℝ) + 1) * dist K₂ K₁ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hg.comp (continuous_pi fun p ↦ continuous_pi fun q ↦ continuous_id.matrix_elem p q)

theorem rawGramMatrix_isHermitian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) : (rawGramMatrix z).IsHermitian := by
  ext i j
  simp [rawGramMatrix, real_inner_comm]

theorem rawGramMatrix_quadForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) (α : Fin n → ℝ) :
    dotProduct α ((rawGramMatrix z).mulVec α) = ‖∑ i : Fin n, α i • z i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, dotProduct,
    mulVec, rawGramMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem rawGramMatrix_posSemidef {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) : (rawGramMatrix z).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (rawGramMatrix_isHermitian z) fun α ↦ ?_
  rw [star_trivial, rawGramMatrix_quadForm]
  exact sq_nonneg _

theorem normGramMatrix_eq_smul_raw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) :
    normGramMatrix z = (n : ℝ)⁻¹ • rawGramMatrix z := by
  ext i j
  simp [normGramMatrix, rawGramMatrix, div_eq_inv_mul]

theorem normGramMatrix_posSemidef {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (z : Fin n → H) : (normGramMatrix z).PosSemidef := by
  rw [normGramMatrix_eq_smul_raw]
  exact (rawGramMatrix_posSemidef z).smul (by positivity)

/-- Scalar-on-function penalised squared-error objective $L_1(\beta) = \sum_{i=1}^n (x_i -
\langle \beta, z_i \rangle)^2 + \gamma \lVert \beta \rVert^2$ in **Lemma 16**
(`article.tex:3327`). -/
noncomputable def ridgeScalarLoss1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → ℝ) (z : Fin n → H) (γ : ℝ) (β : H) : ℝ :=
  (∑ i : Fin n, (x i - ⟪β, z i⟫_ℝ) ^ 2) + γ * ‖β‖ ^ 2

/-- Finite-dimensional Gram-matrix objective $L_2(\alpha) = \lVert x - K \alpha \rVert_2^2 +
\gamma \alpha^\top K \alpha$ in **Lemma 16** (`article.tex:3331`). -/
noncomputable def ridgeScalarLoss2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → ℝ) (z : Fin n → H) (γ : ℝ) (α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - ((rawGramMatrix z).mulVec α) i) ^ 2) +
    γ * dotProduct α ((rawGramMatrix z).mulVec α)

theorem mem_span_range_fin_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (z : Fin n → H) (u : H) :
    u ∈ Submodule.span ℝ (Set.range z) ↔ ∃ α : Fin n → ℝ, u = ∑ i : Fin n, α i • z i := by
  refine ⟨fun hu ↦ Submodule.span_induction
    (p := fun w _ ↦ ∃ α : Fin n → ℝ, w = ∑ i : Fin n, α i • z i) ?_ ?_ ?_ ?_ hu, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    simp
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
    exact ⟨α₁ + α₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro c _ _ ⟨α, rfl⟩
    exact ⟨c • α, by simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma ridgeScalarLoss1_sum_eq_loss2 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → ℝ) (z : Fin n → H) (γ : ℝ) (α : Fin n → ℝ) :
    ridgeScalarLoss1 x z γ (∑ j : Fin n, α j • z j) = ridgeScalarLoss2 x z γ α := by
  dsimp only [ridgeScalarLoss1, ridgeScalarLoss2]
  rw [rawGramMatrix_quadForm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, mulVec, dotProduct, rawGramMatrix]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (z j) (z i), mul_comm]

/-- **Lemma 16 (`lem:representer-theorem`, `article.tex:3323–3363`)**: for any Hilbert space
$\mathcal{H}$, $x_1, \dots, x_n \in \mathbb{R}$, $z_1, \dots, z_n \in \mathcal{H}$, and $\gamma >
0$, $\hat{\beta} \in \mathcal{H}$ minimises $L_1(\beta) = \sum_{i=1}^n (x_i - \langle \beta, z_i
\rangle)^2 + \gamma \lVert \beta \rVert^2$ over $\mathcal{H}$ if and only if
$\hat{\beta} = \sum_{i=1}^n \hat{\alpha}_i z_i$ for some $\hat{\alpha} \in \mathbb{R}^n$ that
minimises $L_2(\alpha) = \lVert x - K \alpha \rVert_2^2 + \gamma \alpha^\top K \alpha$ over
$\mathbb{R}^n$. -/
theorem lemma16_representer_theorem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → ℝ) (z : Fin n → H) {γ : ℝ} (hγ : 0 < γ) (β_hat : H) :
    IsMinOn (ridgeScalarLoss1 x z γ) Set.univ β_hat ↔
      ∃ α_hat : Fin n → ℝ, β_hat = ∑ i : Fin n, α_hat i • z i ∧
        IsMinOn (ridgeScalarLoss2 x z γ) Set.univ α_hat := by
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range z)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hdecomp : ∀ β : H,
      ridgeScalarLoss1 x z γ β =
        ridgeScalarLoss1 x z γ (U.starProjection β) + γ * ‖β - U.starProjection β‖ ^ 2 :=
    fun β ↦ by
      let u := U.starProjection β
      let v := β - u
      have hu : u ∈ U := U.starProjection_apply_mem β
      have hv : v ∈ Uᗮ := U.sub_starProjection_mem_orthogonal β
      have hinner_z : ∀ i : Fin n, ⟪β, z i⟫_ℝ = ⟪u, z i⟫_ℝ := fun i ↦ by
        have hzi : z i ∈ U := Submodule.subset_span ⟨i, rfl⟩
        have hvz : ⟪v, z i⟫_ℝ = 0 := U.starProjection_inner_eq_zero β (z i) hzi
        have hsum : β = u + v := (add_sub_cancel u β).symm
        rw [hsum, inner_add_left, hvz, add_zero]
      have huv0 : ⟪u, v⟫_ℝ = 0 := (Submodule.mem_orthogonal U v).1 hv u hu
      have hpyth : ‖β‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        have hsum : β = u + v := (add_sub_cancel u β).symm
        rw [hsum, @norm_add_sq_real H, huv0]
        ring
      dsimp only [ridgeScalarLoss1, u, v]
      simp_rw [hinner_z, hpyth]
      ring
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ (U.starProjection β_hat))
    change ridgeScalarLoss1 x z γ β_hat ≤ ridgeScalarLoss1 x z γ (U.starProjection β_hat) at hle
    have heq := hdecomp β_hat
    have hv_zero : β_hat - U.starProjection β_hat = 0 := by
      have hsq0 : ‖β_hat - U.starProjection β_hat‖ ^ 2 ≤ 0 := by nlinarith
      have hnorm0 : ‖β_hat - U.starProjection β_hat‖ = 0 := by
        nlinarith [sq_nonneg ‖β_hat - U.starProjection β_hat‖,
          norm_nonneg (β_hat - U.starProjection β_hat)]
      exact norm_eq_zero.1 hnorm0
    have hβ_mem : β_hat ∈ U := by
      rw [sub_eq_zero.1 hv_zero]
      exact U.starProjection_apply_mem β_hat
    obtain ⟨α_hat, hα_eq⟩ := (mem_span_range_fin_iff z β_hat).1 hβ_mem
    refine ⟨α_hat, hα_eq, fun α _ ↦ ?_⟩
    change ridgeScalarLoss2 x z γ α_hat ≤ ridgeScalarLoss2 x z γ α
    rw [← ridgeScalarLoss1_sum_eq_loss2, ← hα_eq, ← ridgeScalarLoss1_sum_eq_loss2]
    exact hmin (Set.mem_univ _)
  · rintro ⟨α_hat, rfl, hmin2⟩ β _
    change ridgeScalarLoss1 x z γ (∑ i, α_hat i • z i) ≤ ridgeScalarLoss1 x z γ β
    obtain ⟨α, hα⟩ := (mem_span_range_fin_iff z (U.starProjection β)).1
      (U.starProjection_apply_mem β)
    rw [ridgeScalarLoss1_sum_eq_loss2, hdecomp β, hα, ridgeScalarLoss1_sum_eq_loss2]
    have h1 : ridgeScalarLoss2 x z γ α_hat ≤ ridgeScalarLoss2 x z γ α := hmin2 (Set.mem_univ α)
    nlinarith [sq_nonneg ‖β - U.starProjection β‖]

/-! ## 3. Equations (19), (21), (22): Operator Ridge Estimator and Shrinkage Hat Matrix -/

section OperatorRidgeEstimator

theorem posDef_add_smul_one_of_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    (K + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (hK.isHermitian.add (IsSelfAdjoint.smul (.of_nonneg hγ.le) isHermitian_one)) fun v hv ↦ ?_
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 ≤ dotProduct v (K *ᵥ v) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.1 hv
  have h2 : 0 < dotProduct v v := by
    dsimp only [dotProduct]
    have hterm_pos : 0 < v i₀ * v i₀ := mul_self_pos.2 hi₀
    have hrest_nn : ∀ i : Fin n, 0 ≤ v i * v i := fun i ↦ mul_self_nonneg (v i)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hrest_nn i) (Finset.mem_univ i₀))
  nlinarith

/-- Tikhonov-regularised operator ridge regression objective (`article.tex:862–865`, Eq. 19):
$\sum_{i=1}^n \lVert x_i - \mathscr{S}(z_i) \rVert^2 + \gamma_{\mathrm{raw}} \lVert \mathscr{S}
\rVert_{\mathrm{HS}}^2$. -/
noncomputable def ridgeCriterion {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) (γ_raw : ℝ) (S : HSOp H_Z H_X) : ℝ :=
  (∑ i : Fin n, ‖x i - S.op (z i)‖ ^ 2) + γ_raw * ‖S‖ ^ 2

/-- Closed-form basis-free Hilbert–Schmidt ridge estimator
$\hat{\mathscr{S}}_{\gamma_{\mathrm{raw}}} = \sum_{i, j=1}^n ((K_{\mathrm{raw}} +
\gamma_{\mathrm{raw}} I)^{-1})_{ij} (z_i \otimes x_j)$ for $\gamma_{\mathrm{raw}} > 0$, totalized to
`0 : HSOp H_Z H_X` when $\gamma_{\mathrm{raw}} \le 0$ (`article.tex:863, 874`). -/
noncomputable def ridgeOperator {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) (γ_raw : ℝ) : HSOp H_Z H_X :=
  if γ_raw ≤ 0 then 0
  else
    ∑ i : Fin n, ∑ j : Fin n,
      ((rawGramMatrix z + γ_raw • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ i j) • hsOuter (z i) (x j)

/-- **Equation (19) (`eq:penalised-likelihood-criterion-hilbertian-linear-model`,
`article.tex:862–865`)**: for every $\gamma_{\mathrm{raw}} > 0$, `ridgeOperator z x γ_raw` satisfies
the exact quadratic decomposition of `ridgeCriterion z x γ_raw` and is its unique global minimizer
over $\mathrm{HS}(\mathcal{H}_Z, \mathcal{H}_X)$. -/
theorem eq19_ridgeOperator_unique_minimizer {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) {γ_raw : ℝ} (hγ : 0 < γ_raw) :
    IsMinOn (ridgeCriterion z x γ_raw) Set.univ (ridgeOperator z x γ_raw) ∧
      ∀ S : HSOp H_Z H_X,
        ridgeCriterion z x γ_raw S ≤ ridgeCriterion z x γ_raw (ridgeOperator z x γ_raw) →
          S = ridgeOperator z x γ_raw := by
  let K_raw := rawGramMatrix z
  let M := K_raw + γ_raw • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM_pd : M.PosDef := posDef_add_smul_one_of_posSemidef (rawGramMatrix_posSemidef z) hγ
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM_pd.isUnit
  have hMR : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
  let S_hat := ridgeOperator z x γ_raw
  have hS_hat_eq : S_hat = ∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) • hsOuter (z i) (x j) := by
    dsimp only [S_hat, ridgeOperator, M, K_raw]
    rw [ite_eq_right (not_le.2 hγ)]
  have hS_hat_apply : ∀ k : Fin n,
      S_hat.op (z k) = ∑ j : Fin n, ((K_raw * M⁻¹) k j) • x j := fun k ↦ by
    rw [hS_hat_eq]
    simp only [HSOp.op_sum, HSOp.op_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, hsOuter_op_apply, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, K_raw, rawGramMatrix]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (z i) (z k), mul_comm]
  have hres_eq : ∀ k : Fin n,
      x k - S_hat.op (z k) = ∑ j : Fin n, (γ_raw * M⁻¹ k j) • x j := fun k ↦ by
    rw [hS_hat_apply k]
    have hx_sum : x k = ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) k j) • x j := by
      simp [Matrix.one_apply]
    nth_rw 1 [hx_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]
    congr 1
    have hentry := congrFun (congrFun hMR k) j
    have hexp : (M * M⁻¹) k j = (K_raw * M⁻¹) k j + γ_raw * M⁻¹ k j := by
      simp only [M, add_mul, smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  have hquad : ∀ S : HSOp H_Z H_X,
      ridgeCriterion z x γ_raw S =
        ridgeCriterion z x γ_raw S_hat +
          (∑ k : Fin n, ‖(S - S_hat).op (z k)‖ ^ 2) + γ_raw * ‖S - S_hat‖ ^ 2 := fun S ↦ by
    let Δ := S - S_hat
    have hS_split : S = S_hat + Δ := (add_sub_cancel S_hat S).symm
    have hcross : (∑ k : Fin n, ⟪x k - S_hat.op (z k), Δ.op (z k)⟫_ℝ) =
        γ_raw * ⟪S_hat, Δ⟫_ℝ := by
      have hrhs : γ_raw * ⟪S_hat, Δ⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, (γ_raw * M⁻¹ i j) * ⟪x j, Δ.op (z i)⟫_ℝ := by
        rw [hS_hat_eq, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_hsOuter_left, real_inner_comm (Δ.op (z i)),
          mul_assoc]
      rw [hrhs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hres_eq k, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    have hterm1 : (∑ k : Fin n, ‖x k - S.op (z k)‖ ^ 2) =
        (∑ k : Fin n, ‖x k - S_hat.op (z k)‖ ^ 2) -
          2 * (∑ k : Fin n, ⟪x k - S_hat.op (z k), Δ.op (z k)⟫_ℝ) +
          (∑ k : Fin n, ‖Δ.op (z k)‖ ^ 2) := by
      have hpt : ∀ k : Fin n,
          ‖x k - S.op (z k)‖ ^ 2 =
            ‖x k - S_hat.op (z k)‖ ^ 2 - 2 * ⟪x k - S_hat.op (z k), Δ.op (z k)⟫_ℝ +
              ‖Δ.op (z k)‖ ^ 2 := fun k ↦ by
        have hrw : x k - S.op (z k) = (x k - S_hat.op (z k)) - Δ.op (z k) := by
          rw [hS_split, HSOp.op_add, add_apply, sub_add_eq_sub_sub]
        rw [hrw, @norm_sub_sq_real H_X]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hterm2 : γ_raw * ‖S‖ ^ 2 =
        γ_raw * ‖S_hat‖ ^ 2 + 2 * (γ_raw * ⟪S_hat, Δ⟫_ℝ) + γ_raw * ‖Δ‖ ^ 2 := by
      nth_rw 1 [hS_split]
      rw [@norm_add_sq_real (HSOp H_Z H_X)]
      ring
    dsimp only [ridgeCriterion, Δ] at hterm1 hterm2 hcross ⊢
    linarith
  refine ⟨fun S _ ↦ ?_, fun S hle ↦ ?_⟩
  · change ridgeCriterion z x γ_raw S_hat ≤ ridgeCriterion z x γ_raw S
    rw [hquad S]
    have h1 : 0 ≤ ∑ k : Fin n, ‖(S - S_hat).op (z k)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg ‖S - S_hat‖]
  · have hq := hquad S
    have h1 : 0 ≤ ∑ k : Fin n, ‖(S - S_hat).op (z k)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq0 : ‖S - S_hat‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖S - S_hat‖ = 0 := by
      nlinarith [sq_nonneg ‖S - S_hat‖, norm_nonneg (S - S_hat)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- Shrinkage / fitted-value hat matrix $H_\gamma(K) \in \mathbb{R}^{n \times n}$
(**Equation 22**, `article.tex:886`): equals $K_{\mathrm{sym}}(K_{\mathrm{sym}} + \gamma I)^{-1}$
for $\gamma > 0$, and the spectral Moore–Penrose orthogonal projection $K_{\mathrm{sym}}
K_{\mathrm{sym}}^+$ onto $\mathrm{range}(K_{\mathrm{sym}})$ for $\gamma \le 0$ (which vanishes when
$K_{\mathrm{sym}} = 0$, matching `article.tex:874`, and equals $\lim_{\gamma \downarrow 0}
K_{\mathrm{sym}}(K_{\mathrm{sym}} + \gamma I)^{-1}$ on PSD matrices). -/
noncomputable def ridgeHatMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let hKs := isHermitian_symmMat K
  let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  if γ ≤ 0 then
    U * Matrix.diagonal (fun r : Fin n ↦ if 0 < hKs.eigenvalues r then (1 : ℝ) else 0) * star U
  else
    symmMat K * (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

theorem ridgeHatMatrix_eq_of_pos {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ridgeHatMatrix K γ = symmMat K * (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  dsimp only [ridgeHatMatrix]
  exact ite_eq_right (not_le.2 hγ)

/-- In-sample ridge fitted values $\hat{f}_\gamma(z_i) = \sum_{j=1}^n H_\gamma(K)_{ij} x_j$
for normalized tuning parameter $\gamma \ge 0$ (`article.tex:881–888`, Eqs. 21–22). -/
@[expose] noncomputable def ridgeFitted {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) (γ : ℝ) (i : Fin n) : H_X :=
  ∑ j : Fin n, ridgeHatMatrix (normGramMatrix z) γ i j • x j

theorem ridgeHatMatrix_spectral_of_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (γ : ℝ) :
    let hKs := isHermitian_symmMat K
    let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    ridgeHatMatrix K γ =
      U * Matrix.diagonal (fun r : Fin n ↦
        if γ ≤ 0 then (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0)
        else hKs.eigenvalues r / (hKs.eigenvalues r + γ)) * star U := by
  intro hKs U
  by_cases hγ : γ ≤ 0
  · simp only [ridgeHatMatrix, hγ, ↓reduceIte]; rfl
  · have hγ_pos : 0 < γ := not_le.1 hγ
    simp only [ridgeHatMatrix, hγ, ↓reduceIte]
    have hKs_eq : symmMat K = K := symmMat_eq_self hK.isHermitian
    have hKs_psd : (symmMat K).PosSemidef := hKs_eq.symm ▸ hK
    have hlam_nn : ∀ r : Fin n, 0 ≤ hKs.eigenvalues r := fun r ↦ hKs_psd.eigenvalues_nonneg r
    have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hKs.eigenvectorUnitary
    have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self hKs.eigenvectorUnitary
    have hspec : symmMat K = U * Matrix.diagonal hKs.eigenvalues * star U := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hKs.spectral_theorem
    have hM_spec : symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * Matrix.diagonal (fun r ↦ hKs.eigenvalues r + γ) * star U := by
      have hd : Matrix.diagonal (fun _ : Fin n ↦ γ) =
          γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext p q
        by_cases hpq : p = q
        · subst hpq; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hpq]
      have h1 : γ • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun _ : Fin n ↦ γ) * star U := by
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU_mul_star]
      nth_rw 1 [hspec]
      rw [h1, ← add_mul, ← mul_add, Matrix.diagonal_add]
    let R_spec := U * Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U
    have hM_mul_R : (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * R_spec = 1 := by
      rw [hM_spec]
      dsimp only [R_spec]
      calc (U * Matrix.diagonal (fun r ↦ hKs.eigenvalues r + γ) * star U) *
              (U * Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U)
          = U * Matrix.diagonal (fun r ↦ hKs.eigenvalues r + γ) * (star U * U) *
              Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun r ↦ hKs.eigenvalues r + γ) *
              Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹)) * star U := by
            rw [hstar_mul_U, mul_one, Matrix.mul_assoc U]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag1 : (fun r : Fin n ↦ (hKs.eigenvalues r + γ) * (hKs.eigenvalues r + γ)⁻¹) =
                fun _ ↦ (1 : ℝ) := by
              ext r
              exact mul_inv_cancel₀ (by linarith [hlam_nn r])
            rw [hdiag1, Matrix.diagonal_one, mul_one, hU_mul_star]
    have hM_pd := posDef_add_smul_one_of_posSemidef hKs_psd hγ_pos
    have hM_det : IsUnit (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      (isUnit_iff_isUnit_det _).1 hM_pd.isUnit
    have hinv_eq : (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = R_spec := by
      calc (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
          = (symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
              ((symmMat K + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * R_spec) := by
            rw [hM_mul_R, mul_one]
        _ = R_spec := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hM_det, one_mul]
    rw [hinv_eq]
    nth_rw 1 [hspec]
    dsimp only [R_spec]
    calc (U * Matrix.diagonal hKs.eigenvalues * star U) *
            (U * Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U)
        = U * (Matrix.diagonal hKs.eigenvalues *
            Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹)) * star U := by
          calc (U * Matrix.diagonal hKs.eigenvalues * star U) *
                  (U * Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U)
              = U * Matrix.diagonal hKs.eigenvalues * (star U * U) *
                  Matrix.diagonal (fun r ↦ (hKs.eigenvalues r + γ)⁻¹) * star U := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hstar_mul_U, mul_one, Matrix.mul_assoc U]
      _ = U * Matrix.diagonal (fun r ↦ hKs.eigenvalues r / (hKs.eigenvalues r + γ)) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          simp_rw [div_eq_mul_inv]

@[simp]
theorem ridgeHatMatrix_zero {n : ℕ} (γ : ℝ) :
    ridgeHatMatrix (0 : Matrix (Fin n) (Fin n) ℝ) γ = 0 := by
  rw [ridgeHatMatrix_spectral_of_posSemidef PosSemidef.zero γ]
  have hsym0 : symmMat (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
    symmMat_eq_self isHermitian_zero
  have heig0 : ∀ r : Fin n, (isHermitian_symmMat (0 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues r =
      0 := fun r ↦ by
    have h1 := (isHermitian_symmMat (0 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues_eq_zero_iff.2 hsym0
    exact congrFun h1 r
  have hdiag0 : (Matrix.diagonal fun r : Fin n ↦
      if γ ≤ 0 then (if 0 < (isHermitian_symmMat (0 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues r
        then (1 : ℝ) else 0)
      else (isHermitian_symmMat (0 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues r /
        ((isHermitian_symmMat (0 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues r + γ)) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig0]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag0, mul_zero, zero_mul]

/-- **Equations (21)–(22) (`eq:hatf_hatg`, `article.tex:874, 881–888`)**:
(i) for every $\gamma > 0$ and $n \ge 1$, the fitted values of the operator ridge estimator
`ridgeOperator z x (n * γ)` coincide with the shrinkage matrix formula `ridgeFitted z x γ` where
`ridgeHatMatrix (normGramMatrix z) γ = K (K + γ I)⁻¹`;
(ii) when $K = 0$, `ridgeFitted z x γ = 0` for all $\gamma \in \mathbb{R}$. -/
theorem eq21_22_ridgeOperator_fitted_eq {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) :
    (∀ {γ : ℝ}, 0 < γ → 1 ≤ n →
      ridgeHatMatrix (normGramMatrix z) γ =
        normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ∧
      ∀ i : Fin n, (ridgeOperator z x ((n : ℝ) * γ)).op (z i) = ridgeFitted z x γ i) ∧
    (normGramMatrix z = 0 → ∀ (γ : ℝ) (i : Fin n), ridgeFitted z x γ i = 0) := by
  refine ⟨fun {γ} hγ hn ↦ ?_, fun hK0 γ i ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hK_psd := normGramMatrix_posSemidef z
    have hhat : ridgeHatMatrix (normGramMatrix z) γ =
        normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      simp only [ridgeHatMatrix, not_le.2 hγ, ↓reduceIte, symmMat_eq_self hK_psd.isHermitian]
    refine ⟨hhat, fun i ↦ ?_⟩
    have hnγ_pos : 0 < (n : ℝ) * γ := mul_pos hn_pos hγ
    dsimp only [ridgeOperator, ridgeFitted]
    rw [ite_eq_right (not_le.2 hnγ_pos), hhat]
    simp only [HSOp.op_sum, HSOp.op_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, hsOuter_op_apply, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hraw_eq : rawGramMatrix z = (n : ℝ) • normGramMatrix z := by
      ext p q; simp [normGramMatrix, rawGramMatrix, mul_div_cancel₀ _ hn_pos.ne']
    have hmat_scale : rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (n : ℝ) • (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [hraw_eq, smul_add, smul_smul]
    have hpd_norm := posDef_add_smul_one_of_posSemidef hK_psd hγ
    have hdet_norm : IsUnit (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      (isUnit_iff_isUnit_det _).1 hpd_norm.isUnit
    have hpd_raw := posDef_add_smul_one_of_posSemidef (rawGramMatrix_posSemidef z) hnγ_pos
    have hdet_raw :
        IsUnit (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      (isUnit_iff_isUnit_det _).1 hpd_raw.isUnit
    have hprod_eq :
        rawGramMatrix z * (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
          normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      have hmul_cancel :
          (normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *
            (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            rawGramMatrix z := by
        rw [hmat_scale, Matrix.mul_smul, Matrix.mul_assoc,
          nonsing_inv_mul _ hdet_norm, mul_one, hraw_eq]
      calc rawGramMatrix z * (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
          = ((normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *
              (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ))) *
              (rawGramMatrix z + ((n : ℝ) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
            rw [hmul_cancel]
        _ = normGramMatrix z * (normGramMatrix z + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
            rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet_raw, mul_one]
    rw [← hprod_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rawGramMatrix, real_inner_comm (z k) (z i), mul_comm]
  · dsimp only [ridgeFitted]
    simp [hK0]

theorem ridgeHatMatrix_entry_abs_le_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (γ : ℝ) (i j : Fin n) :
    |ridgeHatMatrix K γ i j| ≤ 1 := by
  rw [ridgeHatMatrix_spectral_of_posSemidef hK γ]
  let hKs := isHermitian_symmMat K
  let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hKs_psd : (symmMat K).PosSemidef := (symmMat_eq_self hK.isHermitian).symm ▸ hK
  let d : Fin n → ℝ := fun r ↦
    if γ ≤ 0 then (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0)
    else hKs.eigenvalues r / (hKs.eigenvalues r + γ)
  have hd_bd : ∀ r : Fin n, |d r| ≤ 1 := fun r ↦ by
    dsimp only [d]
    split_ifs with hγ hpos
    · norm_num
    · norm_num
    · have hnn : 0 ≤ hKs.eigenvalues r := hKs_psd.eigenvalues_nonneg r
      have hγ_pos : 0 < γ := not_le.1 hγ
      rw [abs_of_nonneg (div_nonneg hnn (by linarith)), div_le_one (by linarith)]
      linarith
  have hU_row : ∀ p : Fin n, ∑ r : Fin n, U p r ^ 2 = 1 := fun p ↦ by
    have hUU : (U * star U) p p = 1 := by simp [U]
    rw [← hUU, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [sq]
  have hentry : (U * Matrix.diagonal d * star U) i j = ∑ r : Fin n, d r * U i r * U j r := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp [mul_comm]
  rw [hentry]
  calc |∑ r : Fin n, d r * U i r * U j r|
      ≤ ∑ r : Fin n, |d r * U i r * U j r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n, |U i r| * |U j r| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |d r| * |U i r| * |U j r|
            ≤ 1 * |U i r| * |U j r| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hd_bd r) (abs_nonneg _)) (abs_nonneg _)
          _ = |U i r| * |U j r| := by ring
    _ ≤ Real.sqrt ((∑ r : Fin n, |U i r| ^ 2) * (∑ r : Fin n, |U j r| ^ 2)) :=
        finset_sum_mul_le_sqrt_sum_sq Finset.univ (fun r ↦ |U i r|) (fun r ↦ |U j r|)
          (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    _ = 1 := by
        simp only [sq_abs, hU_row i, hU_row j, mul_one, Real.sqrt_one]

theorem continuous_normGramMatrix {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] {n : ℕ} :
    Continuous (fun z : Fin n → H_Z ↦ normGramMatrix z) := by
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [normGramMatrix]
  exact ((continuous_apply i).inner (continuous_apply j)).div_const (n : ℝ)

theorem tendsto_ridgeHatMatrix_entry_of_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (i j : Fin n) :
    Tendsto (fun m : ℕ ↦ ridgeHatMatrix K (((m : ℝ) + 1)⁻¹) i j) atTop
      (𝓝 (ridgeHatMatrix K 0 i j)) := by
  let hKs := isHermitian_symmMat K
  let U : Matrix (Fin n) (Fin n) ℝ := (hKs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hKs_psd : (symmMat K).PosSemidef := (symmMat_eq_self hK.isHermitian).symm ▸ hK
  have hexp_entry : ∀ (d : Fin n → ℝ),
      (U * Matrix.diagonal d * star U) i j = ∑ r : Fin n, d r * (U i r * U j r) := fun d ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp only [star_apply, star_trivial]
    ring
  have h0_eq : ridgeHatMatrix K 0 i j =
      ∑ r : Fin n, (if 0 < hKs.eigenvalues r then (1 : ℝ) else 0) * (U i r * U j r) := by
    have h0 := ridgeHatMatrix_spectral_of_posSemidef hK 0
    simp only [le_refl, ↓reduceIte] at h0
    rw [h0]; exact hexp_entry _
  have hm_eq : ∀ m : ℕ, ridgeHatMatrix K (((m : ℝ) + 1)⁻¹) i j =
      ∑ r : Fin n,
        (hKs.eigenvalues r / (hKs.eigenvalues r + ((m : ℝ) + 1)⁻¹)) * (U i r * U j r) :=
    fun m ↦ by
      have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      have hm := ridgeHatMatrix_spectral_of_posSemidef hK (((m : ℝ) + 1)⁻¹)
      simp only [not_le.2 hpos, ↓reduceIte] at hm
      rw [hm]; exact hexp_entry _
  rw [h0_eq]
  simp_rw [hm_eq]
  have hinv_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
  refine Tendsto.mul_const (U i r * U j r) ?_
  rcases eq_or_lt_of_le (hKs_psd.eigenvalues_nonneg r) with hlam0 | hlam_pos
  · simp [← hlam0]
  · simp only [hlam_pos, ↓reduceIte]
    have hden : Tendsto (fun m : ℕ ↦ hKs.eigenvalues r + ((m : ℝ) + 1)⁻¹) atTop
        (𝓝 (hKs.eigenvalues r)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
    simpa only [Pi.div_def, div_self hlam_pos.ne'] using
      (tendsto_const_nhds (x := hKs.eigenvalues r)).div hden hlam_pos.ne'

/-- Joint Borel measurability of `(z, γ) ↦ ridgeHatMatrix (normGramMatrix z) γ i j` on
`(Fin n → H_Z) × ℝ`, covering both $\gamma > 0$ and the $\gamma \le 0$ boundary. -/
theorem measurable_ridgeHatMatrix_normGram_entry {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [SecondCountableTopology H_Z]
    [MeasurableSpace H_Z] [OpensMeasurableSpace H_Z]
    {n : ℕ} (i j : Fin n) :
    Measurable (fun p : (Fin n → H_Z) × ℝ ↦ ridgeHatMatrix (normGramMatrix p.1) p.2 i j) := by
  let M_fn : (Fin n → H_Z) × ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ symmMat (normGramMatrix p.1) + p.2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM_cont : Continuous M_fn := by
    have hKs_cont : Continuous (fun p : (Fin n → H_Z) × ℝ ↦ symmMat (normGramMatrix p.1)) :=
      ((continuous_id.add continuous_id.matrix_transpose).const_smul (2⁻¹ : ℝ)).comp
        (continuous_normGramMatrix.comp continuous_fst)
    exact hKs_cont.add (continuous_snd.smul continuous_const)
  have hpos_branch : Measurable (fun p : (Fin n → H_Z) × ℝ ↦
      (symmMat (normGramMatrix p.1) * (M_fn p)⁻¹) i j) := by
    have hfn : (fun p : (Fin n → H_Z) × ℝ ↦ (symmMat (normGramMatrix p.1) * (M_fn p)⁻¹) i j) =
        fun p ↦ ∑ k : Fin n, symmMat (normGramMatrix p.1) i k *
          ((M_fn p).det⁻¹ * (M_fn p).adjugate k j) := by
      ext p
      simp only [Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
        smul_eq_mul]
    rw [hfn]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have h1 : Continuous (fun p : (Fin n → H_Z) × ℝ ↦ symmMat (normGramMatrix p.1) i k) :=
      (((continuous_id.add continuous_id.matrix_transpose).const_smul (2⁻¹ : ℝ)).comp
        (continuous_normGramMatrix.comp continuous_fst)).matrix_elem i k
    have hdet : Measurable (fun p : (Fin n → H_Z) × ℝ ↦ (M_fn p).det⁻¹) :=
      hM_cont.matrix_det.measurable.inv
    have hadj : Continuous (fun p : (Fin n → H_Z) × ℝ ↦ (M_fn p).adjugate k j) :=
      (hM_cont.matrix_adjugate).matrix_elem k j
    exact h1.measurable.mul (hdet.mul hadj.measurable)
  have hzero_z : Measurable (fun z : Fin n → H_Z ↦ ridgeHatMatrix (normGramMatrix z) 0 i j) := by
    refine measurable_of_tendsto_metrizable (fun m ↦ ?_)
      (tendsto_pi_nhds.2 fun z ↦
        tendsto_ridgeHatMatrix_entry_of_posSemidef (normGramMatrix_posSemidef z) i j)
    have h_eq : (fun z : Fin n → H_Z ↦ ridgeHatMatrix (normGramMatrix z) (((m : ℝ) + 1)⁻¹) i j) =
        (fun p : (Fin n → H_Z) × ℝ ↦ (symmMat (normGramMatrix p.1) * (M_fn p)⁻¹) i j) ∘
          (fun z : Fin n → H_Z ↦ (z, ((m : ℝ) + 1)⁻¹)) := by
      ext z
      have hp : ¬ (((m : ℝ) + 1)⁻¹) ≤ 0 := not_le.2 (by positivity)
      simp only [Function.comp_apply, ridgeHatMatrix, hp, ↓reduceIte, M_fn]
    rw [h_eq]
    exact hpos_branch.comp (measurable_id.prodMk measurable_const)
  have hfn : (fun p : (Fin n → H_Z) × ℝ ↦ ridgeHatMatrix (normGramMatrix p.1) p.2 i j) =
      fun p ↦ if p.2 ≤ 0 then ridgeHatMatrix (normGramMatrix p.1) 0 i j
        else (symmMat (normGramMatrix p.1) * (M_fn p)⁻¹) i j := by
    ext p
    by_cases hγ : p.2 ≤ 0
    · simp only [hγ, ↓reduceIte, ridgeHatMatrix, le_refl]
    · simp only [hγ, ↓reduceIte, ridgeHatMatrix, M_fn]
  rw [hfn]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (hzero_z.comp measurable_fst) hpos_branch

end OperatorRidgeEstimator

/-! ## 4. Equation (20): Closed-Ray $[0, \infty)$ GCV Selector and Open-Ray Counterexample -/

section ClosedRayGCV

/-- Closed-ray $[0, \infty)$ GCV objective (**Equation 20**, `article.tex:870, 3576`), extending
$(\gamma n)^{-1} \sum_{i=1}^n \min(\hat{\mu}_i / 4, \gamma) + \gamma / 4$ continuously to its right
limit $|\{i : \hat{\mu}_i > 0\}| / n = \mathrm{rank}(K) / n$ at $\gamma = 0$. -/
@[expose] noncomputable def ridgeGCVObj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : ℝ :=
  if γ ≤ 0 then
    ((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig K i).card : ℝ) / (n : ℝ)
  else
    ((γ * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ) + γ / 4

private noncomputable def gcvTailMean {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), gramEig K i / 4

private noncomputable def gcvCandidates {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : List ℝ :=
  0 :: List.ofFn (fun k : Fin (n + 1) ↦ 2 * Real.sqrt (gcvTailMean K k.1))

/-- Explicit Borel-measurable closed-ray $[0, \infty)$ GCV regularisation selector $\hat{\gamma}(K)$
(**Equation 20**, `article.tex:870, 874, 3576`), minimizing `ridgeGCVObj K` over $[0, \infty)$ by
evaluating the $n + 2$ closed-form stationary/boundary candidates and returning $\hat{\gamma}(0) =
0$. -/
noncomputable def ridgeGCVGamma {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (gcvCandidates K).foldl
    (fun best c ↦ if ridgeGCVObj K c < ridgeGCVObj K best then c else best) 0

/-- Data-driven GCV ridge fitted values $\hat{f}_{\hat{\gamma}}(z_i)$ (`article.tex:881–883`). -/
@[expose] noncomputable def ridgeGCVFitted {H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    {n : ℕ} (z : Fin n → H_Z) (x : Fin n → H_X) (i : Fin n) : H_X :=
  ridgeFitted z x (ridgeGCVGamma (normGramMatrix z)) i

private lemma antitone_filter_ge_eq_lt_card {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (γ : ℝ) :
    Finset.univ.filter (fun i : Fin n ↦ γ ≤ a i) =
      Finset.univ.filter (fun i : Fin n ↦
        i.1 < (Finset.univ.filter (fun j : Fin n ↦ γ ≤ a j)).card) := by
  let S := Finset.univ.filter (fun j : Fin n ↦ γ ≤ a j)
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < S.card) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hIic : Finset.Iic i ⊆ S := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (ha (Finset.mem_Iic.1 hj))
    have hcard := Finset.card_le_card hIic
    rw [Fin.card_Iic] at hcard
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle_n : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcard_rhs : (Finset.univ.filter (fun i : Fin n ↦ i.1 < S.card)).card = S.card := by
    let f : Fin S.card ↪ {i : Fin n // i.1 < S.card} :=
      ⟨fun r ↦ ⟨⟨r.1, r.2.trans_le hle_n⟩, r.2⟩,
        fun r₁ r₂ h ↦ Fin.ext (congrArg (fun u : {i : Fin n // i.1 < S.card} ↦ u.1.1) h)⟩
    have hbij : Function.Surjective f := fun ⟨i, hi⟩ ↦ ⟨⟨i.1, hi⟩, rfl⟩
    rw [← Fintype.card_subtype]
    exact (Fintype.card_of_bijective ⟨f.injective, hbij⟩).symm.trans (Fintype.card_fin S.card)
  rw [hcard_rhs]

theorem antitone_filter_gt_eq_lt_card {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (r : ℝ) :
    Finset.univ.filter (fun i : Fin n ↦ r < a i) =
      Finset.univ.filter (fun i : Fin n ↦
        i.1 < (Finset.univ.filter (fun j : Fin n ↦ r < a j)).card) := by
  let S := Finset.univ.filter (fun j : Fin n ↦ r < a j)
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < S.card) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hIic : Finset.Iic i ⊆ S := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans_le (ha (Finset.mem_Iic.1 hj))
    have hcard := Finset.card_le_card hIic
    rw [Fin.card_Iic] at hcard
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle_n : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcard_rhs : (Finset.univ.filter (fun i : Fin n ↦ i.1 < S.card)).card = S.card := by
    let f : Fin S.card ↪ {i : Fin n // i.1 < S.card} :=
      ⟨fun r ↦ ⟨⟨r.1, r.2.trans_le hle_n⟩, r.2⟩,
        fun r₁ r₂ h ↦ Fin.ext (congrArg (fun u : {i : Fin n // i.1 < S.card} ↦ u.1.1) h)⟩
    have hbij : Function.Surjective f := fun ⟨i, hi⟩ ↦ ⟨⟨i.1, hi⟩, rfl⟩
    rw [← Fintype.card_subtype]
    exact (Fintype.card_of_bijective ⟨f.injective, hbij⟩).symm.trans (Fintype.card_fin S.card)
  rw [hcard_rhs]

private lemma foldl_gcv_prop {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (L : List ℝ) (init : ℝ), 0 ≤ init → (∀ c ∈ L, 0 ≤ c) →
      let res := L.foldl
        (fun best c ↦ if ridgeGCVObj K c < ridgeGCVObj K best then c else best) init
      0 ≤ res ∧ ridgeGCVObj K res ≤ ridgeGCVObj K init ∧
        ∀ c ∈ L, ridgeGCVObj K res ≤ ridgeGCVObj K c
  | [], init, hinit, _ => ⟨hinit, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | c :: cs, init, hinit, hL => by
      let next := if ridgeGCVObj K c < ridgeGCVObj K init then c else init
      have hnext_nn : 0 ≤ next := by
        dsimp only [next]; split_ifs
        · exact hL c List.mem_cons_self
        · exact hinit
      have hnext_le_init : ridgeGCVObj K next ≤ ridgeGCVObj K init := by
        dsimp only [next]; split_ifs with hlt
        · exact hlt.le
        · exact le_rfl
      have hnext_le_c : ridgeGCVObj K next ≤ ridgeGCVObj K c := by
        dsimp only [next]; split_ifs with hlt
        · exact le_rfl
        · exact not_lt.1 hlt
      obtain ⟨h1, h2, h3⟩ := foldl_gcv_prop K cs next hnext_nn
        (fun x hx ↦ hL x (List.mem_cons_of_mem c hx))
      refine ⟨h1, h2.trans hnext_le_init, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact h2.trans hnext_le_c
      · exact h3 x hmem

theorem ridgeGCVGamma_nonneg {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ ridgeGCVGamma K := by
  refine (foldl_gcv_prop K (gcvCandidates K) 0 le_rfl fun c hc ↦ ?_).1
  rcases List.mem_cons.1 hc with rfl | hmem
  · exact le_rfl
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hmem
    exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)

@[simp]
theorem ridgeGCVGamma_zero {n : ℕ} :
    ridgeGCVGamma (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have htail0 : ∀ k : ℕ, gcvTailMean (0 : Matrix (Fin n) (Fin n) ℝ) k = 0 := fun k ↦ by
    simp [gcvTailMean]
  have hall0 : ∀ c ∈ gcvCandidates (0 : Matrix (Fin n) (Fin n) ℝ), c = 0 := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hmem
    · rfl
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hmem
      simp [htail0]
  have hfold0 : ∀ (L : List ℝ), (∀ c ∈ L, c = 0) →
      L.foldl (fun best c ↦
        if ridgeGCVObj (0 : Matrix (Fin n) (Fin n) ℝ) c <
          ridgeGCVObj (0 : Matrix (Fin n) (Fin n) ℝ) best then c else best) 0 = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons c cs ih =>
        intro hL
        rw [List.foldl_cons, hL c List.mem_cons_self, ite_eq_right (lt_irrefl _)]
        exact ih fun x hx ↦ hL x (List.mem_cons_of_mem c hx)
  exact hfold0 _ hall0

/-- `ridgeGCVGamma K` globally minimizes `ridgeGCVObj K` over the closed ray $[0, \infty)$. -/
theorem ridgeGCVGamma_isMinOn_Ici {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    IsMinOn (ridgeGCVObj K) (Set.Ici 0) (ridgeGCVGamma K) := by
  have ⟨_, _, hcand_le⟩ := foldl_gcv_prop K (gcvCandidates K) 0 le_rfl fun c hc ↦ by
    rcases List.mem_cons.1 hc with rfl | hmem
    · exact le_rfl
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hmem
      exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  intro γ hγ
  change ridgeGCVObj K (ridgeGCVGamma K) ≤ ridgeGCVObj K γ
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ γ from hγ) with rfl | hγ_pos
  · exact hcand_le 0 List.mem_cons_self
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0_le : ridgeGCVObj K 0 ≤ ridgeGCVObj K γ := by
        simp only [ridgeGCVObj, le_refl, not_le.2 hγ_pos, ↓reduceIte, Nat.cast_zero, div_zero,
          mul_zero, _root_.inv_zero, zero_mul, zero_add]
        linarith
      exact (hcand_le 0 List.mem_cons_self).trans h0_le
    · have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      let a : Fin n → ℝ := fun i ↦ gramEig K i / 4
      have ha_anti : Antitone a := fun i j hij ↦
        div_le_div_of_nonneg_right (gramEig_antitone K hij) (by norm_num)
      let S := Finset.univ.filter (fun i : Fin n ↦ γ ≤ a i)
      let k : ℕ := S.card
      have hk_le : k ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hS_eq : S = Finset.univ.filter (fun i : Fin n ↦ i.1 < k) :=
        antitone_filter_ge_eq_lt_card ha_anti γ
      let B := Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1)
      have hSB_disj : Disjoint S B := by
        rw [hS_eq, Finset.disjoint_filter]
        intro i _ hlt hge; omega
      have hSB_union : S ∪ B = Finset.univ := by
        ext i
        rw [Finset.mem_union, hS_eq]
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.1 k
      have hG_γ : ridgeGCVObj K γ = (k : ℝ) / (n : ℝ) + gcvTailMean K k / γ + γ / 4 := by
        simp only [ridgeGCVObj, not_le.2 hγ_pos, ↓reduceIte, gcvTailMean]
        nth_rw 1 [← hSB_union]
        rw [Finset.sum_union hSB_disj]
        have hsum_S : (∑ i ∈ S, min (gramEig K i / 4) γ) = (k : ℝ) * γ := by
          calc (∑ i ∈ S, min (gramEig K i / 4) γ)
              = ∑ _i ∈ S, γ := Finset.sum_congr rfl fun i hi ↦
                  min_eq_right (Finset.mem_filter.1 hi).2
            _ = (k : ℝ) * γ := by simp [k]
        have hsum_B : (∑ i ∈ B, min (gramEig K i / 4) γ) = ∑ i ∈ B, gramEig K i / 4 := by
          refine Finset.sum_congr rfl fun i hi ↦ min_eq_left ?_
          have hni : i ∉ S := Finset.disjoint_right.1 hSB_disj hi
          exact (not_le.1 (by simpa [S, a] using hni)).le
        rw [hsum_S, hsum_B]
        dsimp only [B]
        field_simp [hγ_pos.ne', hn_real.ne']
      have hSk_nn : 0 ≤ gcvTailMean K k :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ div_nonneg (gramEig_nonneg K i) (by norm_num))
      let k_fin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
      let ck : ℝ := 2 * Real.sqrt (gcvTailMean K k)
      have hck_mem : ck ∈ gcvCandidates K :=
        List.mem_cons_of_mem 0 (List.mem_ofFn.2 ⟨k_fin, rfl⟩)
      refine (hcand_le ck hck_mem).trans ?_
      rcases eq_or_lt_of_le hSk_nn with hSk0 | hSk_pos
      · have hck0 : ck = 0 := by simp [ck, ← hSk0]
        rw [hck0, hG_γ, ← hSk0, zero_div, add_zero]
        simp only [ridgeGCVObj, le_refl, ↓reduceIte]
        have hpos_sub : Finset.univ.filter (fun i : Fin n ↦ 0 < gramEig K i) ⊆ S := fun i hi ↦ by
          by_contra hni
          have hiB : i ∈ B := by
            have hu : i ∈ S ∪ B := hSB_union.symm ▸ Finset.mem_univ i
            exact (Finset.mem_union.1 hu).resolve_left hni
          have hsum0 : ∑ j ∈ B, gramEig K j / 4 = 0 := by
            have h1 := hSk0.symm
            dsimp only [gcvTailMean] at h1
            exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hn_real.ne')
          have hai_le : gramEig K i / 4 ≤ ∑ j ∈ B, gramEig K j / 4 :=
            Finset.single_le_sum (fun j _ ↦ div_nonneg (gramEig_nonneg K j) (by norm_num)) hiB
          have hgt : 0 < gramEig K i / 4 := by
            linarith [(Finset.mem_filter.1 hi).2]
          linarith
        have hcard_le : (Finset.univ.filter (fun i : Fin n ↦ 0 < gramEig K i)).card ≤ k :=
          Finset.card_le_card hpos_sub
        have hdiv_le :
            ((Finset.univ.filter (fun i : Fin n ↦ 0 < gramEig K i)).card : ℝ) / (n : ℝ) ≤
              (k : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.2 hcard_le) hn_real.le
        linarith
      · have hck_pos : 0 < ck := mul_pos zero_lt_two (Real.sqrt_pos.2 hSk_pos)
        have hG_ck_le : ridgeGCVObj K ck ≤ (k : ℝ) / (n : ℝ) + Real.sqrt (gcvTailMean K k) := by
          simp only [ridgeGCVObj, not_le.2 hck_pos, ↓reduceIte]
          nth_rw 1 [← hSB_union]
          rw [Finset.sum_union hSB_disj]
          have hle_S : (∑ i ∈ S, min (gramEig K i / 4) ck) ≤ (k : ℝ) * ck := by
            calc (∑ i ∈ S, min (gramEig K i / 4) ck)
                ≤ ∑ _i ∈ S, ck := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
              _ = (k : ℝ) * ck := by simp [k]
          have hle_B : (∑ i ∈ B, min (gramEig K i / 4) ck) ≤ (n : ℝ) * gcvTailMean K k := by
            calc (∑ i ∈ B, min (gramEig K i / 4) ck)
                ≤ ∑ i ∈ B, gramEig K i / 4 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
              _ = (n : ℝ) * gcvTailMean K k := by
                  dsimp only [gcvTailMean, B]; field_simp [hn_real.ne']
          have hdiv1 : (ck * (n : ℝ))⁻¹ * ((k : ℝ) * ck + (n : ℝ) * gcvTailMean K k) + ck / 4 =
              (k : ℝ) / (n : ℝ) + Real.sqrt (gcvTailMean K k) := by
            have hrt_ne : Real.sqrt (gcvTailMean K k) ≠ 0 := (Real.sqrt_pos.2 hSk_pos).ne'
            have hsq : Real.sqrt (gcvTailMean K k) ^ 2 = gcvTailMean K k := Real.sq_sqrt hSk_nn
            dsimp only [ck]
            field_simp [hrt_ne, hn_real.ne']
            nlinarith [hsq]
          calc (ck * (n : ℝ))⁻¹ *
                  ((∑ i ∈ S, min (gramEig K i / 4) ck) + (∑ i ∈ B, min (gramEig K i / 4) ck)) +
                ck / 4
              ≤ (ck * (n : ℝ))⁻¹ * ((k : ℝ) * ck + (n : ℝ) * gcvTailMean K k) + ck / 4 := by
                have hinv_nn : 0 ≤ (ck * (n : ℝ))⁻¹ := by positivity
                nlinarith
            _ = (k : ℝ) / (n : ℝ) + Real.sqrt (gcvTailMean K k) := hdiv1
        refine hG_ck_le.trans ?_
        rw [hG_γ]
        have hsq : Real.sqrt (gcvTailMean K k) ^ 2 = gcvTailMean K k := Real.sq_sqrt hSk_nn
        have hamgm : Real.sqrt (gcvTailMean K k) ≤ gcvTailMean K k / γ + γ / 4 := by
          rw [← sub_nonneg]
          have hrw : gcvTailMean K k / γ + γ / 4 - Real.sqrt (gcvTailMean K k) =
              (γ - 2 * Real.sqrt (gcvTailMean K k)) ^ 2 / (4 * γ) := by
            field_simp [hγ_pos.ne']
            nlinarith [hsq]
          rw [hrw]
          exact div_nonneg (sq_nonneg _) (by positivity)
        linarith

theorem ridgeGCVObj_gamma_le_of_pos {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    ridgeGCVObj K (ridgeGCVGamma K) ≤
      ((γ * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K i / 4) γ) + γ / 4 := by
  have hle : ridgeGCVObj K (ridgeGCVGamma K) ≤ ridgeGCVObj K γ :=
    ridgeGCVGamma_isMinOn_Ici K hγ.le
  simpa only [ridgeGCVObj, not_le.2 hγ, ↓reduceIte] using hle

private lemma measurable_ridgeGCVObj_normGram_comp {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [SecondCountableTopology H_Z]
    [MeasurableSpace H_Z] [OpensMeasurableSpace H_Z] {n : ℕ}
    {c : (Fin n → H_Z) → ℝ} (hc : Measurable c) :
    Measurable (fun z : Fin n → H_Z ↦ ridgeGCVObj (normGramMatrix z) (c z)) := by
  have heig_m : ∀ i : Fin n, Measurable (fun z : Fin n → H_Z ↦ gramEig (normGramMatrix z) i) :=
    fun i ↦ ((continuous_gramEig i).comp continuous_normGramMatrix).measurable
  have hcard_eq : ∀ z : Fin n → H_Z,
      ((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig (normGramMatrix z) i).card : ℝ) =
        ∑ i : Fin n, if 0 < gramEig (normGramMatrix z) i then (1 : ℝ) else 0 := fun _ ↦ by
    simp [Finset.sum_boole]
  have hzero_br : Measurable (fun z : Fin n → H_Z ↦
      ((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig (normGramMatrix z) i).card : ℝ) /
        (n : ℝ)) := by
    simp_rw [hcard_eq]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const (n : ℝ)
    exact Measurable.ite (measurableSet_lt measurable_const (heig_m i))
      measurable_const measurable_const
  have hpos_br : Measurable (fun z : Fin n → H_Z ↦
      ((c z * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig (normGramMatrix z) i / 4) (c z)) +
        c z / 4) := by
    refine (((hc.mul_const (n : ℝ)).inv).mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).add (hc.div_const 4)
    exact (((heig_m i).div_const 4).min hc)
  have hfn : (fun z : Fin n → H_Z ↦ ridgeGCVObj (normGramMatrix z) (c z)) =
      fun z ↦ if c z ≤ 0
        then ((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig (normGramMatrix z) i).card : ℝ) /
          (n : ℝ)
        else ((c z * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig (normGramMatrix z) i / 4) (c z)) +
          c z / 4 := rfl
  rw [hfn]
  exact Measurable.ite (measurableSet_le hc measurable_const) hzero_br hpos_br

private lemma foldl_eval_fn {α : Type*} (step : α → ℝ → ℝ → ℝ) :
    ∀ (L : List (α → ℝ)) (init : α → ℝ) (x : α),
      (L.map fun f ↦ f x).foldl (step x) (init x) =
        L.foldl (fun acc f y ↦ step y (acc y) (f y)) init x
  | [], _, _ => rfl
  | f :: fs, init, x => foldl_eval_fn step fs (fun y ↦ step y (init y) (f y)) x

/-- Borel measurability of `z ↦ ridgeGCVGamma (normGramMatrix z)` on `Fin n → H_Z`. -/
theorem measurable_ridgeGCVGamma_normGram {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [SecondCountableTopology H_Z]
    [MeasurableSpace H_Z] [OpensMeasurableSpace H_Z] {n : ℕ} :
    Measurable (fun z : Fin n → H_Z ↦ ridgeGCVGamma (normGramMatrix z)) := by
  let step : (Fin n → H_Z) → ℝ → ℝ → ℝ := fun z best cand ↦
    if ridgeGCVObj (normGramMatrix z) cand < ridgeGCVObj (normGramMatrix z) best then cand else best
  let stepFn : ((Fin n → H_Z) → ℝ) → ((Fin n → H_Z) → ℝ) → ((Fin n → H_Z) → ℝ) :=
    fun best cand z ↦ step z (best z) (cand z)
  have hstep_meas : ∀ {b c : (Fin n → H_Z) → ℝ}, Measurable b → Measurable c →
      Measurable (stepFn b c) := fun {b c} hb hc ↦
    Measurable.ite
      (measurableSet_lt (measurable_ridgeGCVObj_normGram_comp hc)
        (measurable_ridgeGCVObj_normGram_comp hb))
      hc hb
  have hfold_idx : ∀ (L : List ((Fin n → H_Z) → ℝ)) (init : (Fin n → H_Z) → ℝ),
      Measurable init → (∀ f ∈ L, Measurable f) →
      Measurable (fun z ↦ L.foldl (fun acc f ↦ stepFn acc f) init z) := by
    intro L
    induction L with
    | nil => intro init hinit _; exact hinit
    | cons f fs ih =>
        intro init hinit hL
        exact ih (stepFn init f) (hstep_meas hinit (hL f List.mem_cons_self))
          (fun g hg ↦ hL g (List.mem_cons_of_mem f hg))
  let fnList : List ((Fin n → H_Z) → ℝ) :=
    (fun _ ↦ 0) :: List.ofFn (fun k : Fin (n + 1) ↦
      fun z ↦ 2 * Real.sqrt (gcvTailMean (normGramMatrix z) k.1))
  have hfn_eq : (fun z : Fin n → H_Z ↦ ridgeGCVGamma (normGramMatrix z)) =
      fun z ↦ fnList.foldl (fun acc f ↦ stepFn acc f) (fun _ ↦ 0) z := by
    ext z
    dsimp only [ridgeGCVGamma, gcvCandidates, fnList, stepFn]
    have hmap : (0 :: List.ofFn (fun k : Fin (n + 1) ↦
          2 * Real.sqrt (gcvTailMean (normGramMatrix z) k.1))) =
        fnList.map (fun f ↦ f z) := by
      simp only [fnList, List.map_cons, List.map_ofFn]; rfl
    rw [hmap]
    exact foldl_eval_fn step fnList (fun _ ↦ 0) z
  rw [hfn_eq]
  refine hfold_idx fnList (fun _ ↦ 0) measurable_const fun f hf ↦ ?_
  rcases List.mem_cons.1 hf with rfl | hmem
  · exact measurable_const
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hmem
    have htail_cont : Continuous (fun z : Fin n → H_Z ↦ gcvTailMean (normGramMatrix z) k.1) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((continuous_gramEig i).comp continuous_normGramMatrix).div_const 4)
    exact (continuous_const.mul (Real.continuous_sqrt.comp htail_cont)).measurable

/-- Strong measurability of `ridgeGCVFitted` with respect to $\sigma((X_k, Z_k)_{k < n})$,
discharging the regression measurability hypothesis of Theorems 2, 3, and 5. -/
theorem stronglyMeasurable_ridgeGCVFitted {Ω H_Z H_X : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [SecondCountableTopology H_Z]
    [MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [SecondCountableTopology H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    {n : ℕ} (X_fn : Fin n → Ω → H_X) (Z_fn : Fin n → Ω → H_Z) (i : Fin n) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω (k : Fin n) ↦ (X_fn k ω, Z_fn k ω))
      inferInstance]
      (fun ω ↦ ridgeGCVFitted (fun k ↦ Z_fn k ω) (fun k ↦ X_fn k ω) i) := by
  let S_space := Fin n → H_X × H_Z
  let z_of : S_space → Fin n → H_Z := fun s k ↦ (s k).2
  let x_of : S_space → Fin n → H_X := fun s k ↦ (s k).1
  have hz_m : Measurable z_of := Measurable.of_eval fun k ↦
    measurable_snd.comp (measurable_pi_apply k)
  have hx_m : ∀ j : Fin n, Measurable (fun s : S_space ↦ x_of s j) := fun j ↦
    measurable_fst.comp (measurable_pi_apply j)
  have hγ_m : Measurable (fun s : S_space ↦ ridgeGCVGamma (normGramMatrix (z_of s))) :=
    measurable_ridgeGCVGamma_normGram.comp hz_m
  have hfit_s : Measurable (fun s : S_space ↦ ridgeGCVFitted (z_of s) (x_of s) i) := by
    dsimp only [ridgeGCVFitted, ridgeFitted]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hij_m : Measurable (fun s : S_space ↦
        ridgeHatMatrix (normGramMatrix (z_of s))
          (ridgeGCVGamma (normGramMatrix (z_of s))) i j) :=
      (measurable_ridgeHatMatrix_normGram_entry i j).comp (hz_m.prodMk hγ_m)
    exact Continuous.measurable2 continuous_smul hij_m (hx_m j)
  exact (hfit_s.comp (comap_measurable
    (fun ω (k : Fin n) ↦ (X_fn k ω, Z_fn k ω)))).stronglyMeasurable

/-- **Machine-checked counterexample to the literal open-ray $(0, \infty)$ argmin in Equation (20)
(`article.tex:870, 874, 3576`)**: for $n = 1$ and the non-zero positive-definite $1 \times 1$ Gram
matrix $K = [8]$ ($\hat{\mu}_1 = 8 > 0$, so $K \neq 0$), the GCV objective
$G(\gamma) = \frac{1}{\gamma} \min(2, \gamma) + \frac{\gamma}{4}$ satisfies $G(\gamma) > 1$ for
every $\gamma > 0$ while $\inf_{\gamma > 0} G(\gamma) = 1 = G(0)$; hence
$\operatorname{argmin}_{\gamma > 0} G(\gamma) = \emptyset$ even though $K \neq 0$, whereas the
closed-ray $[0, \infty)$ selector `ridgeGCVGamma K = 0` attains the infimum. -/
theorem eq20_open_ray_argmin_empty_counterexample :
    ∃ K : Matrix (Fin 1) (Fin 1) ℝ,
      K.PosSemidef ∧ K ≠ 0 ∧
      (∀ γ : ℝ, 0 < γ → 1 < ridgeGCVObj K γ) ∧
      Tendsto (fun m : ℕ ↦ ridgeGCVObj K (((m : ℝ) + 1)⁻¹)) atTop (𝓝 (1 : ℝ)) ∧
      {γ : ℝ | 0 < γ ∧ IsMinOn (ridgeGCVObj K) (Set.Ioi 0) γ} = ∅ ∧
      ridgeGCVObj K (ridgeGCVGamma K) = 1 := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 8
  have hK_herm : K.IsHermitian := by ext i j; rfl
  have hK_psd : K.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hK_herm fun v ↦ ?_
    simp only [star_trivial, dotProduct, mulVec, K, Fin.sum_univ_one]
    nlinarith [sq_nonneg (v 0)]
  have hK_ne : K ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [K] at h00
  have heig8 : gramEig K 0 = 8 := by
    rw [gramEig_eq_eigenvalues₀ hK_psd 0]
    have htr := hK_psd.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    rw [pow_one] at htr
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_one, Matrix.trace,
      Matrix.diag, K] at htr
    have hcast : hK_psd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 1).symm 0) =
        hK_psd.isHermitian.eigenvalues 0 := by
      have h := hK_psd.isHermitian.eigenvalues_apply_equivOfCardEq
        (Fin.cast (Fintype.card_fin 1).symm 0)
      have h0 : Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))
          (Fin.cast (Fintype.card_fin 1).symm 0) = 0 := Subsingleton.elim _ _
      rw [h0] at h
      exact h.symm
    rw [hcast, ← htr]
  have hgt1 : ∀ γ : ℝ, 0 < γ → 1 < ridgeGCVObj K γ := fun γ hγ ↦ by
    simp only [ridgeGCVObj, not_le.2 hγ, ↓reduceIte, Nat.cast_one, mul_one, Fin.sum_univ_one,
      heig8]
    rw [show (8 : ℝ) / 4 = 2 by norm_num]
    by_cases hle2 : γ ≤ 2
    · rw [min_eq_right hle2, inv_mul_cancel₀ hγ.ne']
      linarith
    · have hgt2 : 2 < γ := not_le.1 hle2
      rw [min_eq_left hgt2.le]
      have hpos : 0 < γ⁻¹ * 2 + γ / 4 - 1 := by
        have hrw : γ⁻¹ * 2 + γ / 4 - 1 = ((γ - 2) ^ 2 + 4) / (4 * γ) := by
          field_simp [hγ.ne']; ring
        rw [hrw]
        exact div_pos (by positivity) (by positivity)
      linarith
  have htend : Tendsto (fun m : ℕ ↦ ridgeGCVObj K (((m : ℝ) + 1)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun m : ℕ ↦ ridgeGCVObj K (((m : ℝ) + 1)⁻¹)) =
        fun m : ℕ ↦ 1 + (((m : ℝ) + 1)⁻¹) / 4 := by
      ext m
      have hp : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      have hle2 : ((m : ℝ) + 1)⁻¹ ≤ 2 :=
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans (by norm_num)
      simp only [ridgeGCVObj, not_le.2 hp, ↓reduceIte, Nat.cast_one, mul_one, Fin.sum_univ_one,
        heig8]
      rw [show (8 : ℝ) / 4 = 2 by norm_num, min_eq_right hle2, inv_mul_cancel₀ hp.ne']
    rw [heq]
    have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hinv0.div_const 4)
  have hemp : {γ : ℝ | 0 < γ ∧ IsMinOn (ridgeGCVObj K) (Set.Ioi 0) γ} = ∅ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hγ hmin
    have hstrict := hgt1 γ hγ
    have hε : 0 < ridgeGCVObj K γ - 1 := sub_pos.2 hstrict
    obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.1 htend) (ridgeGCVObj K γ - 1) hε).exists
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hgt1 _ (by positivity)))] at hm
    have hle : ridgeGCVObj K γ ≤ ridgeGCVObj K (((m : ℝ) + 1)⁻¹) :=
      hmin (Set.mem_Ioi.2 (by positivity))
    linarith
  have hval0 : ridgeGCVObj K 0 = 1 := by
    simp only [ridgeGCVObj, le_refl, ↓reduceIte, Nat.cast_one, div_one]
    have hcard : (Finset.univ.filter fun i : Fin 1 ↦ 0 < gramEig K i) = {0} := by
      ext i; rw [Subsingleton.elim i 0]; simp [heig8]
    rw [hcard]; simp
  have hgcv1 : ridgeGCVObj K (ridgeGCVGamma K) = 1 := by
    apply le_antisymm
    · exact (ridgeGCVGamma_isMinOn_Ici K (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)).trans_eq hval0
    · rcases eq_or_lt_of_le (ridgeGCVGamma_nonneg K) with h0 | hpos
      · rw [← h0, hval0]
      · exact (hgt1 _ hpos).le
  exact ⟨K, hK_psd, hK_ne, hgt1, htend, hemp, hgcv1⟩

end ClosedRayGCV

end Papers.arxiv_2101_07108
