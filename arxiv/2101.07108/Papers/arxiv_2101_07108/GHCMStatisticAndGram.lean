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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.NormSqCdf
public import Papers.arxiv_2101_07108.TraceClassSpace

/-!
# GHCM Test Statistic, Gram Matrix, Lemma 9, and Algorithm 1 (§3.1 & §C.1)

Formalization of **Section 3.1 (`sec:GHCM`, `article.tex:529–623`)** and **Appendix C.1
(`sec:inner-product-version-of-test`, `article.tex:2812–2864`)** of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`):

- **Equations (4)–(9)**: `ghcmResidualOuter` ($\mathscr{R}_i$), `ghcmMeanResidualOuter`
  ($\bar{\mathscr{R}}$), `ghcmOpStat` ($\mathscr{T}_n$), `ghcmEmpCov` ($\hat{\mathscr{C}}$),
  `ghcmStat` ($T_n$), `ghcmGramMatrix` ($\Gamma$), `ghcmTest` ($\psi_n$).
- **Lemma 9 (`article.tex:2815–2828`)**: `lemma9_hilbert_sum_norm_sq`,
  `lemma9SumRankOneEigenspaceEquiv`, and `lemma9_sum_rankOne_nonzero_eigenvalues`.
- **Equation (7) & Algorithm 1 (`alg:ghcm`, `article.tex:608–623, 2848–2864`)**:
  `eq7_ghcmStat_inner_product_form`, `alg1GhcmCenteredGramMatrix`,
  `alg1_ghcmCenteredGramMatrix_eq_inner`, `alg1_ghcmEmpCov_nonzero_eigenvalues_eq`,
  `hilbertGaussianNormSqQuantile`, `alg1GhcmPValue`, and
  `alg1_ghcmTest_eq_one_iff_pvalue_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace
  Matrix

namespace Papers.arxiv_2101_07108

/-! ## 1. Equations (4)–(9), Lemma 9, and Algorithm 1 (`article.tex:531–623, 2815–2864`) -/

section GHCMDefinitionsAndGram

variable {H_X H_Y : Type*}
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]

/-- **Equation (4a) (`eq:scrT_n_def`, `article.tex:531`)**: individual outer-product residual
$\mathscr{R}_i := \hat{\varepsilon}_i \otimes \hat{\xi}_i \in \mathrm{HS}(\mathcal{H}_X,
\mathcal{H}_Y)$. -/
@[expose]
noncomputable def ghcmResidualOuter {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y)
    (i : Fin n) : HSOp H_X H_Y :=
  hsOuter (ε_hat i) (ξ_hat i)

/-- **Equation (4b) (`eq:scrT_n_def`, `article.tex:532`)**: empirical mean residual operator
$\bar{\mathscr{R}} := \frac{1}{n} \sum_{i=1}^n \mathscr{R}_i$. -/
@[expose]
noncomputable def ghcmMeanResidualOuter {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    HSOp H_X H_Y :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, ghcmResidualOuter ε_hat ξ_hat i

/-- **Equation (4c) (`eq:scrT_n_def`, `article.tex:531`)**: scaled GHCM operator statistic
$\mathscr{T}_n := \sqrt{n}\,\bar{\mathscr{R}} = \frac{1}{\sqrt{n}} \sum_{i=1}^n \mathscr{R}_i$. -/
@[expose]
noncomputable def ghcmOpStat {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    HSOp H_X H_Y :=
  ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, ghcmResidualOuter ε_hat ξ_hat i

theorem ghcmOpStat_eq_sqrt_smul_mean {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    ghcmOpStat ε_hat ξ_hat = Real.sqrt (n : ℝ) • ghcmMeanResidualOuter ε_hat ξ_hat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ghcmOpStat, ghcmMeanResidualOuter]
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [ghcmOpStat, ghcmMeanResidualOuter, smul_smul]
    congr 1
    have hrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_r).ne'
    calc (Real.sqrt (n : ℝ))⁻¹
        = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [hrt]
      _ = Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hn_r.le, div_eq_mul_inv]

/-- **Equation (5) (`eq:hat_scrC`, `article.tex:543`)**: empirical covariance operator
$\hat{\mathscr{C}} := \frac{1}{n-1} \sum_{i=1}^n (\mathscr{R}_i - \bar{\mathscr{R}})
\otimes_{\mathrm{HS}} (\mathscr{R}_i - \bar{\mathscr{R}}) \in \mathrm{TC}(\mathrm{HS}(\mathcal{H}_X,
\mathcal{H}_Y))$. -/
@[expose]
noncomputable def ghcmEmpCov {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    TraceClassOp (HSOp H_X H_Y) :=
  (((n : ℝ) - 1)⁻¹) • ∑ i : Fin n,
    tcOuter (ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat)
      (ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat)

theorem isPositive_ghcmEmpCov {n : ℕ} (hn : 2 ≤ n)
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    (ghcmEmpCov ε_hat ξ_hat).op.IsPositive := by
  rw [ghcmEmpCov, TraceClassOp.op_smul, TraceClassOp.op_sum]
  have hpos_c : 0 ≤ ((n : ℝ) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (by exact_mod_cast (show 1 ≤ n by omega)))
  exact (ContinuousLinearMap.isPositive_sum Finset.univ
    (fun _ _ ↦ isPositive_tcOuter_self _)).smul_of_nonneg hpos_c

/-- **Equation (6) (`eq:T_n_def`, `article.tex:557`)**: GHCM test statistic
$T_n := \lVert \mathscr{T}_n \rVert_{\mathrm{HS}}^2$. -/
@[expose]
noncomputable def ghcmStat {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) : ℝ :=
  ‖ghcmOpStat ε_hat ξ_hat‖ ^ 2

/-- **Equation (9) (`eq:Gamma`, `article.tex:587`)**: residual Gram matrix
$\Gamma \in \mathbb{R}^{n \times n}$ with entries
$\Gamma_{ij} := \langle \hat{\varepsilon}_i, \hat{\varepsilon}_j \rangle
\langle \hat{\xi}_i, \hat{\xi}_j \rangle$. -/
@[expose]
noncomputable def ghcmGramMatrix {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ⟪ε_hat i, ε_hat j⟫_ℝ * ⟪ξ_hat i, ξ_hat j⟫_ℝ

@[simp]
theorem ghcmGramMatrix_eq_inner_residualOuter {n : ℕ}
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) (i j : Fin n) :
    ghcmGramMatrix ε_hat ξ_hat i j =
      ⟪ghcmResidualOuter ε_hat ξ_hat i, ghcmResidualOuter ε_hat ξ_hat j⟫_ℝ := by
  simp [ghcmGramMatrix, ghcmResidualOuter]

/-- **Lemma 9, Part 1 (`article.tex:2815–2819`)**: for any $x_1, \dots, x_n$ in a real inner
product space $\mathcal{H}$,
\[
  \left\lVert \sum_{i=1}^n x_i \right\rVert^2 = \sum_{i=1}^n \sum_{j=1}^n \langle x_i, x_j \rangle.
\] -/
theorem lemma9_hilbert_sum_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) :
    ‖∑ i : Fin n, x i‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]

/-- **Lemma 9, Part 2a (`article.tex:2820–2847`, eigenspace isomorphism)**: for any
$x_1, \dots, x_n$ in a real Hilbert space $\mathcal{H}$, let
$\mathscr{A} := \sum_{i=1}^n x_i \otimes x_i : \mathcal{H} \to_L \mathcal{H}$ and let
$A \in \mathbb{R}^{n \times n}$ have entries $A_{ij} := \langle x_i, x_j \rangle$. Then for every
nonzero scalar $\mu \neq 0$, the map $\mathscr{B} h = (\langle x_i, h \rangle)_{i=1}^n$ restricts
to a linear isomorphism between the $\mu$-eigenspace of $\mathscr{A}$ and the $\mu$-eigenspace of
$A$ (hence their geometric/algebraic multiplicities `finrank` are equal). -/
noncomputable def lemma9SumRankOneEigenspaceEquiv {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (x : Fin n → H)
    {μ : ℝ} (hμ : μ ≠ 0) :
    let mathscrA : H →ₗ[ℝ] H :=
      (∑ i : Fin n, InnerProductSpace.rankOne ℝ (x i) (x i) : H →L[ℝ] H).toLinearMap
    let matA : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ ⟪x i, x j⟫_ℝ
    Module.End.eigenspace mathscrA μ ≃ₗ[ℝ] Module.End.eigenspace matA.toEuclideanLin μ := by
  intro mathscrA matA
  let B : H →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪x i, h⟫_ℝ)
      map_add' := fun h₁ h₂ ↦ by
        apply (WithLp.equiv 2 (Fin n → ℝ)).injective; ext i; exact inner_add_right _ _ _
      map_smul' := fun c h ↦ by
        apply (WithLp.equiv 2 (Fin n → ℝ)).injective; ext i; simp [inner_smul_right] }
  let B_star : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] H :=
    { toFun := fun v ↦ ∑ i : Fin n, v.ofLp i • x i
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hBstar_B : ∀ h : H, B_star (B h) = mathscrA h := fun h ↦ by
    dsimp only [B, B_star, mathscrA]
    simp [InnerProductSpace.rankOne_apply]
  have hB_Bstar : ∀ v : EuclideanSpace ℝ (Fin n), B (B_star v) = matA.toEuclideanLin v := fun v ↦ by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    ext i
    change ⟪x i, ∑ j : Fin n, v.ofLp j • x j⟫_ℝ = (matA.mulVec v.ofLp) i
    simp only [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, matA, mul_comm]
  have hB_mem : ∀ h : Module.End.eigenspace mathscrA μ,
      B h.1 ∈ Module.End.eigenspace matA.toEuclideanLin μ := fun h ↦ by
    rw [Module.End.mem_eigenspace_iff]
    rw [← hB_Bstar (B h.1), hBstar_B h.1, Module.End.mem_eigenspace_iff.1 h.2, map_smul]
  have hBs_mem : ∀ v : Module.End.eigenspace matA.toEuclideanLin μ,
      μ⁻¹ • B_star v.1 ∈ Module.End.eigenspace mathscrA μ := fun v ↦ by
    rw [Module.End.mem_eigenspace_iff, map_smul, ← hBstar_B (B_star v.1), hB_Bstar v.1,
      Module.End.mem_eigenspace_iff.1 v.2, map_smul, smul_comm μ]
  exact
    { toFun := fun h ↦ ⟨B h.1, hB_mem h⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext (map_add B h₁.1 h₂.1)
      map_smul' := fun c h ↦ Subtype.ext (map_smul B c h.1)
      invFun := fun v ↦ ⟨μ⁻¹ • B_star v.1, hBs_mem v⟩
      left_inv := fun h ↦ Subtype.ext <| by
        dsimp only
        rw [hBstar_B h.1, Module.End.mem_eigenspace_iff.1 h.2, inv_smul_smul₀ hμ]
      right_inv := fun v ↦ Subtype.ext <| by
        dsimp only
        rw [map_smul, hB_Bstar v.1, Module.End.mem_eigenspace_iff.1 v.2, inv_smul_smul₀ hμ] }

/-- **Lemma 9, Part 2b (`article.tex:2820–2828`)**: a nonzero scalar $\mu \neq 0$ is an eigenvalue
of $\mathscr{A} = \sum_{i=1}^n x_i \otimes x_i$ if and only if $\mu$ is an eigenvalue of the Gram
matrix $A_{ij} = \langle x_i, x_j \rangle$, with equal eigenspace dimensions. -/
theorem lemma9_sum_rankOne_nonzero_eigenvalues {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (x : Fin n → H)
    {μ : ℝ} (hμ : μ ≠ 0) :
    let mathscrA : H →ₗ[ℝ] H :=
      (∑ i : Fin n, InnerProductSpace.rankOne ℝ (x i) (x i) : H →L[ℝ] H).toLinearMap
    let matA : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ ⟪x i, x j⟫_ℝ
    (Module.End.HasEigenvalue mathscrA μ ↔ Module.End.HasEigenvalue matA.toEuclideanLin μ) ∧
      Module.finrank ℝ (Module.End.eigenspace mathscrA μ) =
        Module.finrank ℝ (Module.End.eigenspace matA.toEuclideanLin μ) := by
  intro mathscrA matA
  let e := lemma9SumRankOneEigenspaceEquiv x hμ
  refine ⟨?_, e.finrank_eq⟩
  rw [Module.End.HasEigenvalue, Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue,
    Module.End.HasUnifEigenvalue, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact e.toEquiv.nontrivial_congr

/-- **Equation (7) (`eq:T_n-inner-product-form`, `article.tex:563, 615, 2850`)**: inner-product /
Gram-matrix representation of the GHCM statistic $T_n$:
\[
  T_n = \frac{1}{n} \sum_{i=1}^n \sum_{j=1}^n \Gamma_{ij}
      = \frac{1}{n} \sum_{i=1}^n \sum_{j=1}^n
          \langle \hat{\varepsilon}_i, \hat{\varepsilon}_j \rangle
          \langle \hat{\xi}_i, \hat{\xi}_j \rangle.
\] -/
theorem eq7_ghcmStat_inner_product_form {n : ℕ} (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    ghcmStat ε_hat ξ_hat =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ghcmGramMatrix ε_hat ξ_hat i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ghcmStat, ghcmOpStat]
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [ghcmStat, ghcmOpStat, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hn_r)), mul_pow, inv_pow, Real.sq_sqrt hn_r.le,
      lemma9_hilbert_sum_norm_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ghcmGramMatrix_eq_inner_residualOuter ε_hat ξ_hat i j).symm

/-- Averaging matrix $J_n \in \mathbb{R}^{n \times n}$ with all entries equal to $1/n$
(`article.tex:585, 616`). -/
@[expose]
noncomputable def ghcmOnesMeanMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ ↦ (n : ℝ)⁻¹

/-- **Algorithm 1, Line 8 (`alg:ghcm`, `article.tex:583, 616`)**: centered Gram matrix
$A := \frac{1}{n-1}(\Gamma - J\Gamma - \Gamma J + J\Gamma J)$. -/
@[expose]
noncomputable def alg1GhcmCenteredGramMatrix {n : ℕ}
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) : Matrix (Fin n) (Fin n) ℝ :=
  let Γ := ghcmGramMatrix ε_hat ξ_hat
  let J := ghcmOnesMeanMatrix n
  (((n : ℝ) - 1)⁻¹) • (Γ - J * Γ - Γ * J + J * Γ * J)

/-- **Appendix C.1 centering identity (`article.tex:2858–2863`)**: for $n \ge 1$, the $(i, j)$
entry of the centered Gram matrix `alg1GhcmCenteredGramMatrix` equals
$\frac{1}{n-1} \langle \mathscr{R}_i - \bar{\mathscr{R}}, \mathscr{R}_j - \bar{\mathscr{R}}
\rangle_{\mathrm{HS}}$. -/
theorem alg1_ghcmCenteredGramMatrix_eq_inner {n : ℕ} (hn : 1 ≤ n)
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) (i j : Fin n) :
    alg1GhcmCenteredGramMatrix ε_hat ξ_hat i j =
      ((n : ℝ) - 1)⁻¹ *
        ⟪ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat,
          ghcmResidualOuter ε_hat ξ_hat j - ghcmMeanResidualOuter ε_hat ξ_hat⟫_ℝ := by
  have _ : 1 ≤ n := hn
  rw [alg1GhcmCenteredGramMatrix]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    ghcmOnesMeanMatrix, smul_eq_mul]
  congr 1
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ghcmMeanResidualOuter,
    inner_smul_right, inner_smul_left, RCLike.conj_to_real, inner_smul_left,
    RCLike.conj_to_real, inner_smul_right, inner_sum, sum_inner, sum_inner]
  simp_rw [inner_sum, ← ghcmGramMatrix_eq_inner_residualOuter]
  have hJG : ∑ k : Fin n, (n : ℝ)⁻¹ * ghcmGramMatrix ε_hat ξ_hat k j =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ghcmGramMatrix ε_hat ξ_hat k j := (Finset.mul_sum _ _ _).symm
  have hGJ : ∑ k : Fin n, ghcmGramMatrix ε_hat ξ_hat i k * (n : ℝ)⁻¹ =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ghcmGramMatrix ε_hat ξ_hat i k := by
    rw [← Finset.sum_mul, mul_comm]
  have hJGJ : ∑ a : Fin n, (∑ b : Fin n, (n : ℝ)⁻¹ * ghcmGramMatrix ε_hat ξ_hat b a) * (n : ℝ)⁻¹ =
      (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ b : Fin n, ∑ a : Fin n, ghcmGramMatrix ε_hat ξ_hat b a) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
    ring
  rw [hJG, hGJ, hJGJ]
  ring

/-- **Algorithm 1, Line 9 spectral equivalence (`article.tex:581–588, 617, 2852–2864`)**: for
$n \ge 2$, the nonzero eigenvalues (and eigenspace multiplicities) of the empirical covariance
operator $\hat{\mathscr{C}}$ equal those of the $n \times n$ centered Gram matrix $A$. -/
theorem alg1_ghcmEmpCov_nonzero_eigenvalues_eq {n : ℕ} (hn : 2 ≤ n)
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) {μ : ℝ} (hμ : μ ≠ 0) :
    let hatC : HSOp H_X H_Y →ₗ[ℝ] HSOp H_X H_Y := (ghcmEmpCov ε_hat ξ_hat).op.toLinearMap
    let matA := alg1GhcmCenteredGramMatrix ε_hat ξ_hat
    (Module.End.HasEigenvalue hatC μ ↔ Module.End.HasEigenvalue matA.toEuclideanLin μ) ∧
      Module.finrank ℝ (Module.End.eigenspace hatC μ) =
        Module.finrank ℝ (Module.End.eigenspace matA.toEuclideanLin μ) := by
  intro hatC matA
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  let c : ℝ := (Real.sqrt ((n : ℝ) - 1))⁻¹
  let x : Fin n → HSOp H_X H_Y := fun i ↦
    c • (ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat)
  have hc_sq : c * c = ((n : ℝ) - 1)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hn1_pos.le]
  have hhatC_eq : hatC =
      (∑ i : Fin n, InnerProductSpace.rankOne ℝ (x i) (x i) :
        HSOp H_X H_Y →L[ℝ] HSOp H_X H_Y).toLinearMap := by
    apply LinearMap.ext; intro T
    dsimp only [hatC, ghcmEmpCov, x]
    simp only [coe_coe, TraceClassOp.op_smul, TraceClassOp.op_sum, smul_apply,
      sum_apply, tcOuter_op_apply, InnerProductSpace.rankOne_apply,
      Finset.smul_sum, inner_smul_left, RCLike.conj_to_real, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    calc ((n : ℝ) - 1)⁻¹ *
          ⟪ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat, T⟫_ℝ
        = (c * c) *
          ⟪ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat, T⟫_ℝ := by
            rw [hc_sq]
      _ = c * ⟪ghcmResidualOuter ε_hat ξ_hat i - ghcmMeanResidualOuter ε_hat ξ_hat, T⟫_ℝ * c := by
            ring
  have hmatA_eq : matA = fun i j : Fin n ↦ ⟪x i, x j⟫_ℝ := by
    ext i j
    change alg1GhcmCenteredGramMatrix ε_hat ξ_hat i j = ⟪x i, x j⟫_ℝ
    rw [alg1_ghcmCenteredGramMatrix_eq_inner (by omega) ε_hat ξ_hat i j]
    dsimp only [x]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, hc_sq]
  rw [hhatC_eq, hmatA_eq]
  exact lemma9_sum_rankOne_nonzero_eigenvalues x hμ

end GHCMDefinitionsAndGram

/-! ## 2. Gaussian Norm-Squared Quantile Map, GHCM Test (Eq. 8), and Algorithm 1 $p$-Value -/

section GHCMQuantileAndTest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Distribution of $\lVert \mathcal{N}(0, \mathscr{C}) \rVert^2$ on $\mathbb{R}$ for any bounded
operator $\mathscr{C} : H \to_L H$ (totalizing to `Measure.dirac 0` when $\mathscr{C} = 0$ or
outside the positive trace-class cone). -/
@[expose]
noncomputable def hilbertGaussianNormSqLaw (C : H →L[ℝ] H) : Measure ℝ :=
  (hilbertGaussian (0 : H) C).map (fun z : H ↦ ‖z‖ ^ 2)

instance instIsProbabilityMeasureHilbertGaussianNormSqLaw (C : H →L[ℝ] H) :
    IsProbabilityMeasure (hilbertGaussianNormSqLaw C) :=
  (Measure.isProbabilityMeasure_map_iff
    (((continuous_pow 2).comp continuous_norm).aemeasurable)).2 inferInstance

/-- The $(1-\alpha)$-quantile map $q_\alpha(\mathscr{C})$ of the $\lVert \mathcal{N}(0,
\mathscr{C}) \rVert^2$ distribution (`article.tex:575, 2956`). -/
@[expose]
noncomputable def hilbertGaussianNormSqQuantile (α : ℝ) (C : H →L[ℝ] H) : ℝ :=
  ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (hilbertGaussianNormSqLaw C)) (1 - α)

section TestAndPValue

variable {H_X H_Y : Type*}
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [SecondCountableTopology H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
  [SecondCountableTopology H_Y]

/-- **Equation (8) (`eq:GHCM_test`, `article.tex:573`)**: the $\alpha$-level GHCM test
$\psi_n := \mathbf{1}_{\{T_n \ge q_\alpha(\hat{\mathscr{C}})\}}$ returning `1 : ℝ` on rejection and
`0 : ℝ` otherwise. -/
@[expose]
noncomputable def ghcmTest (α : ℝ) {n : ℕ}
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) : ℝ :=
  by
    classical
    exact if hilbertGaussianNormSqQuantile α (ghcmEmpCov ε_hat ξ_hat).op ≤
        ghcmStat ε_hat ξ_hat then 1 else 0

/-- **Algorithm 1, Line 10 (`alg:ghcm`, `article.tex:618–622`)**: the GHCM $p$-value
$p := \mathbb{P}(\lVert \mathcal{N}(0, \hat{\mathscr{C}}) \rVert_{\mathrm{HS}}^2 > T_n)$
(equivalently $\mathbb{P}(\sum_{k=1}^d \lambda_k \zeta_k^2 > T_n)$ by Karhunen–Loève and
`alg1_ghcmEmpCov_nonzero_eigenvalues_eq`). -/
@[expose]
noncomputable def alg1GhcmPValue {n : ℕ}
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) : ℝ :=
  (hilbertGaussianNormSqLaw (ghcmEmpCov ε_hat ξ_hat).op).real
    (Set.Ioi (ghcmStat ε_hat ξ_hat))

/-- Exact finite-sample equivalence between **Equation (8)** (`ghcmTest`) and **Algorithm 1**
(`alg1GhcmPValue`): for every $\alpha \in (0, 1)$, $\psi_n = 1$ if and only if $p \le \alpha$. -/
theorem alg1_ghcmTest_eq_one_iff_pvalue_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    (ε_hat : Fin n → H_X) (ξ_hat : Fin n → H_Y) :
    ghcmTest α ε_hat ξ_hat = 1 ↔ alg1GhcmPValue ε_hat ξ_hat ≤ α := by
  let ν := hilbertGaussianNormSqLaw (ghcmEmpCov ε_hat ξ_hat).op
  have hF : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf ν) := ProbabilityTheory.isCdf_cdf ν
  have h1α0 : 0 < 1 - α := sub_pos.2 hα1
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
  have hgal : hilbertGaussianNormSqQuantile α (ghcmEmpCov ε_hat ξ_hat).op ≤
      ghcmStat ε_hat ξ_hat ↔ 1 - α ≤ ProbabilityTheory.cdf ν (ghcmStat ε_hat ξ_hat) :=
    hF.genInvCdf_le_iff (x := ghcmStat ε_hat ξ_hat) h1α0 h1α1
  have hcdf_compl : alg1GhcmPValue ε_hat ξ_hat =
      1 - ProbabilityTheory.cdf ν (ghcmStat ε_hat ξ_hat) := by
    rw [alg1GhcmPValue]
    change ν.real (Set.Ioi (ghcmStat ε_hat ξ_hat)) = _
    have hcdf_eq : ProbabilityTheory.cdf ν (ghcmStat ε_hat ξ_hat) =
        ν.real (Set.Iic (ghcmStat ε_hat ξ_hat)) := by
      rw [← ProbabilityTheory.sublevelCdf_id ν (ghcmStat ε_hat ξ_hat),
        ProbabilityTheory.sublevelCdf_apply]
      rfl
    have hcompl : (Set.Iic (ghcmStat ε_hat ξ_hat))ᶜ = Set.Ioi (ghcmStat ε_hat ξ_hat) :=
      Set.compl_Iic
    rw [hcdf_eq, ← hcompl, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [ghcmTest]
  by_cases hle : hilbertGaussianNormSqQuantile α (ghcmEmpCov ε_hat ξ_hat).op ≤
      ghcmStat ε_hat ξ_hat
  · simp only [hle, ↓reduceIte, true_iff]
    rw [hcdf_compl]
    linarith [hgal.1 hle]
  · simp only [hle, ↓reduceIte, zero_ne_one, false_iff, not_le]
    rw [hcdf_compl]
    have hlt : ProbabilityTheory.cdf ν (ghcmStat ε_hat ξ_hat) < 1 - α :=
      not_le.1 (mt hgal.2 hle)
    linarith

end TestAndPValue

end GHCMQuantileAndTest

end Papers.arxiv_2101_07108
