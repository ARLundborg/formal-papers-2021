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

public import Papers.arxiv_2101_07108.GaussianHardnessZBasis
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.StudentT.Quantile
public import TauCeti.Probability.Distributions.Wishart.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.StudentT.ChiSquared
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Finite-Sample OLS Student-$t$ Distribution and Helmert Reduction

Finite-dimensional Ordinary Least Squares (OLS) $t$-test infrastructure supporting **Equation (11)**
(`article.tex:655–660`, derivation in Appendix C.2 `article.tex:2866–2889`) of Lundborg, Shah,
and Peters (2021/2022) (`arXiv:2101.07108v3`).

Given $n$ observations $(X_i, U_i)_{i=1}^n \in \mathbb{R} \times \mathbb{R}^{1+k}$ with an
intercept term:
* `meanCenterVec` and `olsCenteredDesign` centre the response $\tilde{X}^{(n)}$ and covariate rows
  $W_n \in \mathbb{R}^{n \times (1+k)}$ by subtracting sample means;
* `olsGram`, `olsBetaHat`, and `olsResidVec` formalize $W_n^\top W_n$,
  $(W_n^\top W_n)^{-1} W_n^\top \tilde{X}^{(n)}$, and $(I - P_n)\tilde{X}^{(n)}$
  (`olsResidVec_eq_sub_starProjection`);
* `olsFiniteTTest` formalizes the nominal $\alpha$-level two-sided Student-$t$ test
  $\psi_n^{\mathrm{OLS}}$ (`article.tex:2872`) on $\nu = n - (1 + k) - 1$ degrees of freedom
  (matching `article.tex:2872, 2884`; note the minor prose slip $t_{n-p}(\alpha/2)$ at
  `article.tex:2874`);
* `studentTMeasure_real_abs_ge_quantile` and `olsStudentTQuantile_sq_le` establish the exact
  two-sided tail probability $\alpha$ and second-moment quantile bound
  $t_\nu(\alpha/2)^2 \le 6/\alpha$ for $\nu \ge 3$;
* `helmertTransformDesign_map_pi_multivariateGaussian`,
  `helmert_linear_model_betaHat_and_residNorm`, and `olsNoise_joint_law` reduce the $n$-sample
  OLS regression with intercept to $m = n - 1$ mean-zero Gaussian covariates independent of a
  standard Gaussian $Z$-score and an independent $\chi^2_{n-k-2}$ residual sum of squares.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix MatrixOrder ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## Mean-Centred Design, OLS Estimator, and Student-$t$ Test -/

/-- Sample mean-centring of a vector $x \in \mathbb{R}^n$:
$\tilde{x}_i = x_i - \frac{1}{n}\sum_{j=1}^n x_j$ (`article.tex:2869`). -/
noncomputable def meanCenterVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j)

/-- Mean-centred design rows $W_n \in \mathbb{R}^{n \times p}$ with $(W_n)_{i,l} =
U_{i,l} - \frac{1}{n}\sum_{j=1}^n U_{j,l}$ (`article.tex:2869–2870`). -/
noncomputable def olsCenteredDesign {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) : Fin n → EuclideanSpace ℝ (Fin p) :=
  fun i ↦ WithLp.toLp 2 (fun l : Fin p ↦ U i l - (n : ℝ)⁻¹ * ∑ j : Fin n, U j l)

/-- Mean-centred design matrix $W_n \in \mathbb{R}^{n \times p}$ (`article.tex:2870`). -/
noncomputable def olsDesignMat {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun i l ↦ olsCenteredDesign U i l)

/-- Centred Gram matrix $W_n^\top W_n \in \mathbb{R}^{p \times p}$ (`article.tex:2870`). -/
noncomputable def olsGram {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (TauCeti.Probability.wishartGram (olsCenteredDesign U) : Matrix (Fin p) (Fin p) ℝ)

/-- Centred cross-product vector $W_n^\top \tilde{X}^{(n)} \in \mathbb{R}^p$
(`article.tex:2870`). -/
noncomputable def olsCrossVec {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun l : Fin p ↦
    ∑ i : Fin n, olsCenteredDesign U i l * meanCenterVec (WithLp.toLp 2 X) i)

/-- OLS slope estimator $\hat{\beta}_n = (W_n^\top W_n)^{-1} W_n^\top \tilde{X}^{(n)}$
(`article.tex:2870`). -/
noncomputable def olsBetaHat {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ((olsGram U)⁻¹).toEuclideanLin (olsCrossVec U X)

/-- OLS residual vector $\tilde{X}^{(n)} - W_n \hat{\beta}_n \in \mathbb{R}^n$
(`article.tex:2870–2872`). -/
noncomputable def olsResidVec {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    meanCenterVec (WithLp.toLp 2 X) i - ⟪olsCenteredDesign U i, olsBetaHat U X⟫_ℝ)

/-- Upper $\alpha / 2$ critical point $t_\nu(\alpha / 2)$ of Student's $t$ distribution on
$\nu$ degrees of freedom (`article.tex:2872–2874`), defined as the $(1 - \alpha / 2)$-quantile of
`TauCeti.Probability.studentTMeasure ν`. -/
noncomputable def olsStudentTQuantile (ν α : ℝ) : ℝ :=
  (TauCeti.Probability.studentTMeasure ν).quantile (1 - α / 2)

/-- Nominal $\alpha$-level two-sided OLS $t$-test $\psi_n^{\mathrm{OLS}}$ (`article.tex:2872`) for
the first covariate ($Y$, at index `0 : Fin (k + 1)`) in a linear regression of $X$ on an intercept
and $1 + k$ covariates $U = (Y, Z_1, \dots, Z_k)$.

When $k + 2 < n$ (so residual degrees of freedom $\nu = n - (1 + k) - 1 \ge 1$) and
$\det(W_n^\top W_n) > 0$, the test rejects (`1`) iff
$|\hat{\theta}_n| \ge t_\nu(\alpha/2) \hat{\sigma}_{W,n} \|(I - P_n)\tilde{X}^{(n)}\|_2 /
\sqrt{\nu}$, and returns `0` otherwise. -/
@[expose]
noncomputable def olsFiniteTTest {n k : ℕ} (α : ℝ)
    (ω : Fin n → ℝ × EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  let X : Fin n → ℝ := fun i ↦ (ω i).1
  let U : Fin n → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦ (ω i).2
  let ν : ℝ := (n : ℝ) - ((k + 1 : ℕ) : ℝ) - 1
  let θHat : ℝ := olsBetaHat U X 0
  let σWHat : ℝ := Real.sqrt (((olsGram U)⁻¹) 0 0)
  let residNorm : ℝ := ‖olsResidVec U X‖
  by classical exact
    if k + 2 < n ∧ 0 < (olsGram U).det then
      if olsStudentTQuantile ν α * σWHat * residNorm / Real.sqrt ν ≤ |θHat| then 1 else 0
    else 0

/-! ## Euclidean Matrix Helpers, Orthogonal Projection, and Measurability -/

theorem toEuclideanLin_apply_coord {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (r : Fin m) :
    (A.toEuclideanLin x) r = ∑ l : Fin p, A r l * x l := by
  change (A *ᵥ x.ofLp) r = ∑ l : Fin p, A r l * x.ofLp l
  simp [Matrix.mulVec, dotProduct]

private lemma euclidean_finset_sum_apply {ι : Type*} {p : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin p)) (l : Fin p) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma inner_toEuclideanLin_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin p)) :
    ⟪z, A.toEuclideanLin b⟫_ℝ = ⟪Aᵀ.toEuclideanLin z, b⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  conv_lhs => arg 2; ext r; rw [toEuclideanLin_apply_coord]
  conv_rhs => arg 2; ext l; rw [toEuclideanLin_apply_coord]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma matrix_transpose_mul_eq_wishartGram {m p : ℕ}
    (V : Fin m → EuclideanSpace ℝ (Fin p)) :
    (Matrix.of fun r l ↦ V r l)ᵀ * (Matrix.of fun r l ↦ V r l) =
      (TauCeti.Probability.wishartGram V : Matrix (Fin p) (Fin p) ℝ) := by
  ext l₁ l₂
  simp [TauCeti.Probability.coe_wishartGram, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

/-- When $W_n^\top W_n$ is nonsingular, `olsResidVec U X` coincides with the orthogonal-projection
residual $(I - P_n)\tilde{X}^{(n)}$ onto the orthogonal complement of the column space of $W_n$
(`article.tex:2870–2872`). -/
theorem olsResidVec_eq_sub_starProjection {n p : ℕ}
    (U : Fin n → EuclideanSpace ℝ (Fin p)) (X : Fin n → ℝ)
    (hdet : (olsGram U).det ≠ 0) :
    olsResidVec U X =
      meanCenterVec (WithLp.toLp 2 X) -
        (LinearMap.range (olsDesignMat U).toEuclideanLin).starProjection
          (meanCenterVec (WithLp.toLp 2 X)) := by
  let W := olsDesignMat U
  let C : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range W.toEuclideanLin
  let xTilde : EuclideanSpace ℝ (Fin n) := meanCenterVec (WithLp.toLp 2 X)
  let fit : EuclideanSpace ℝ (Fin n) := W.toEuclideanLin (olsBetaHat U X)
  have hfit_mem : fit ∈ C := ⟨olsBetaHat U X, rfl⟩
  have hR_eq : olsResidVec U X = xTilde - fit := by
    ext i
    simp [olsResidVec, xTilde, fit, W, olsDesignMat, toEuclideanLin_apply_coord, PiLp.inner_apply,
      mul_comm]
  have hWTx : Wᵀ.toEuclideanLin xTilde = olsCrossVec U X := by
    ext l
    simp [W, olsDesignMat, olsCrossVec, xTilde, toEuclideanLin_apply_coord]
  have hWTW : Wᵀ * W = olsGram U := matrix_transpose_mul_eq_wishartGram (olsCenteredDesign U)
  have hWT_fit : Wᵀ.toEuclideanLin fit = olsCrossVec U X := by
    apply WithLp.ofLp_injective
    change Wᵀ *ᵥ (W *ᵥ (olsBetaHat U X).ofLp) = (olsCrossVec U X).ofLp
    rw [Matrix.mulVec_mulVec, hWTW]
    change (olsGram U) *ᵥ ((olsGram U)⁻¹ *ᵥ (olsCrossVec U X).ofLp) = (olsCrossVec U X).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
  have hR_orth : xTilde - fit ∈ Cᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨b, rfl⟩
    rw [inner_sub_left, inner_toEuclideanLin_right, inner_toEuclideanLin_right, hWTx, hWT_fit,
      sub_self]
  have hproj : C.starProjection xTilde = fit :=
    Submodule.eq_starProjection_of_mem_orthogonal hfit_mem hR_orth
  rw [hproj, hR_eq]

theorem continuous_wishartGram {m p : ℕ} :
    Continuous (TauCeti.Probability.wishartGram :
      (Fin m → EuclideanSpace ℝ (Fin p)) →
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) := by
  refine Continuous.subtype_mk (continuous_matrix fun l₁ l₂ ↦ ?_) _
  have h_eq : (fun v : Fin m → EuclideanSpace ℝ (Fin p) ↦
      (TauCeti.Probability.wishartGram v : Matrix (Fin p) (Fin p) ℝ) l₁ l₂) =
      fun v ↦ ∑ r : Fin m, v r l₁ * v r l₂ := by
    ext v
    simp [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [h_eq]
  fun_prop

theorem measurable_matrix_inv_real {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) := by
  have hdet : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  have h_eq : (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h_eq]
  exact hdet.inv.smul hadj

theorem measurable_matrix_entry {p : ℕ} (l₁ l₂ : Fin p) :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A l₁ l₂) := by
  fun_prop

/-- `olsFiniteTTest α` is a `[0, 1]`-valued measurable test function for every `n, k : ℕ` and
`α : ℝ`. -/
theorem isTestFunction_olsFiniteTTest {n k : ℕ} (α : ℝ) :
    IsTestFunction (olsFiniteTTest (n := n) (k := k) α) := by
  rw [isTestFunction_iff]
  let Xf : (Fin n → ℝ × EuclideanSpace ℝ (Fin (k + 1))) → Fin n → ℝ := fun ω i ↦ (ω i).1
  let Uf : (Fin n → ℝ × EuclideanSpace ℝ (Fin (k + 1))) →
      Fin n → EuclideanSpace ℝ (Fin (k + 1)) := fun ω i ↦ (ω i).2
  have hXtilde_cont : Continuous (fun ω ↦ meanCenterVec (WithLp.toLp 2 (Xf ω))) := by
    unfold meanCenterVec
    fun_prop
  have hW_cont : Continuous (fun ω ↦ olsCenteredDesign (Uf ω)) := by
    unfold olsCenteredDesign
    fun_prop
  have hG_cont : Continuous (fun ω ↦ olsGram (Uf ω)) :=
    continuous_subtype_val.comp (continuous_wishartGram.comp hW_cont)
  have hCross_cont : Continuous (fun ω ↦ olsCrossVec (Uf ω) (Xf ω)) := by
    unfold olsCrossVec olsCenteredDesign meanCenterVec
    fun_prop
  have hGinv_meas : Measurable (fun ω ↦ (olsGram (Uf ω))⁻¹) :=
    measurable_matrix_inv_real.comp hG_cont.measurable
  have hBeta_meas : Measurable (fun ω ↦ olsBetaHat (Uf ω) (Xf ω)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun l ↦ ?_)
    suffices Measurable (fun ω ↦ (olsBetaHat (Uf ω) (Xf ω)) l) from this
    have h_eq : (fun ω ↦ (olsBetaHat (Uf ω) (Xf ω)) l) =
        fun ω ↦ ∑ l' : Fin (k + 1), ((olsGram (Uf ω))⁻¹) l l' * olsCrossVec (Uf ω) (Xf ω) l' := by
      ext ω
      exact toEuclideanLin_apply_coord _ _ l
    rw [h_eq]
    refine Finset.measurable_sum _ fun l' _ ↦ ?_
    exact ((measurable_matrix_entry l l').comp hGinv_meas).mul
      (((continuous_apply l').comp ((PiLp.continuous_ofLp 2 _).comp hCross_cont)).measurable)
  have hResid_meas : Measurable (fun ω ↦ olsResidVec (Uf ω) (Xf ω)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
    have hm1 : Measurable (fun ω ↦ meanCenterVec (WithLp.toLp 2 (Xf ω)) i) :=
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hXtilde_cont)).measurable
    have hm2 : Measurable (fun ω ↦ ⟪olsCenteredDesign (Uf ω) i, olsBetaHat (Uf ω) (Xf ω)⟫_ℝ) :=
      continuous_inner.measurable.comp
        (((continuous_apply i).comp hW_cont).measurable.prodMk hBeta_meas)
    exact hm1.sub hm2
  refine ⟨?_, fun ω ↦ ?_⟩
  · have hS₁ : MeasurableSet
        {ω : Fin n → ℝ × EuclideanSpace ℝ (Fin (k + 1)) |
          k + 2 < n ∧ 0 < (olsGram (Uf ω)).det} :=
      MeasurableSet.inter (MeasurableSet.const (k + 2 < n))
        (measurableSet_lt measurable_const hG_cont.matrix_det.measurable)
    let ν : ℝ := (n : ℝ) - ((k + 1 : ℕ) : ℝ) - 1
    have h00 : Measurable (fun ω ↦ ((olsGram (Uf ω))⁻¹) 0 0) :=
      (measurable_matrix_entry 0 0).comp hGinv_meas
    have hLHS : Measurable (fun ω ↦
        olsStudentTQuantile ν α * Real.sqrt (((olsGram (Uf ω))⁻¹) 0 0) *
          ‖olsResidVec (Uf ω) (Xf ω)‖ / Real.sqrt ν) :=
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp h00)).mul
        hResid_meas.norm).div_const _
    have hRHS : Measurable (fun ω ↦ |olsBetaHat (Uf ω) (Xf ω) 0|) :=
      continuous_abs.measurable.comp
        (((continuous_apply (0 : Fin (k + 1))).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
          hBeta_meas)
    exact Measurable.ite hS₁
      (Measurable.ite (measurableSet_le hLHS hRHS) measurable_const measurable_const)
      measurable_const
  · dsimp only [olsFiniteTTest]
    split_ifs <;> constructor <;> norm_num

/-! ## Student-$t$ Critical Value Tail Mass and Second-Moment Quantile Bound -/

/-- For $\nu > 0$ and $\alpha \in (0, 1)$, the two-sided tail probability of `studentTMeasure ν`
beyond the $(1 - \alpha / 2)$-quantile `olsStudentTQuantile ν α` equals $\alpha$ exactly. -/
theorem studentTMeasure_real_abs_ge_quantile {ν α : ℝ} (hν : 0 < ν) (hα : α ∈ Set.Ioo 0 1) :
    (TauCeti.Probability.studentTMeasure ν).real {t : ℝ | olsStudentTQuantile ν α ≤ |t|} = α := by
  let μ := TauCeti.Probability.studentTMeasure ν
  let q := olsStudentTQuantile ν α
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  have hcont : Continuous (cdf μ) := TauCeti.Probability.continuous_cdf_studentTMeasure hν
  have : NullSingletonClass μ := (Measure.continuous_cdf_iff (ν := μ)).1 hcont
  have h1m_half : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 :=
    ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
  have h1m : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
  have hq_pos : 0 < q := TauCeti.Probability.quantile_studentTMeasure_pos hν h1m_half
  have hcdf_q : cdf μ q = 1 - α / 2 := by
    dsimp only [q, olsStudentTQuantile, μ]
    exact Measure.cdf_quantile _ hcont h1m.1 h1m.2
  have hset : {t : ℝ | q ≤ |t|} = Set.Iic (-q) ∪ Set.Ici q := by
    ext t
    change q ≤ |t| ↔ t ∈ Set.Iic (-q) ∪ Set.Ici q
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-q)) (Set.Ici q) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at ht1 ht2
      linarith
  have hupper : μ.real (Set.Ici q) = α / 2 := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := q)),
      Measure.measureReal_Ioi_eq_one_sub_cdf μ q, hcdf_q]
    ring
  have hlower : μ.real (Set.Iic (-q)) = α / 2 := by
    have hneg_pre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici q = Set.Iic (-q) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have hsym := TauCeti.Probability.studentTMeasure_map_neg ν
    have hmap_eq : (μ.map fun t : ℝ ↦ -t).real (Set.Ici q) = μ.real (Set.Iic (-q)) := by
      rw [map_measureReal_apply measurable_neg measurableSet_Ici, hneg_pre]
    rw [← hmap_eq, hsym, hupper]
  rw [hset, measureReal_union hdisj measurableSet_Ici, hlower, hupper]
  ring

theorem olsStudentTQuantile_sq_le {ν α : ℝ} (hν : 3 ≤ ν) (hα : α ∈ Set.Ioo 0 1) :
    (olsStudentTQuantile ν α) ^ 2 ≤ 6 / α := by
  let μ := TauCeti.Probability.studentTMeasure ν
  let q := olsStudentTQuantile ν α
  have hν_pos : 0 < ν := by linarith
  have hν2 : 2 < ν := by linarith
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν_pos
  have hcont : Continuous (cdf μ) := TauCeti.Probability.continuous_cdf_studentTMeasure hν_pos
  have : NullSingletonClass μ := (Measure.continuous_cdf_iff (ν := μ)).1 hcont
  have h1m_half : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 :=
    ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
  have h1m : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
  have hq_pos : 0 < q := TauCeti.Probability.quantile_studentTMeasure_pos hν_pos h1m_half
  have hcdf_q : cdf μ q = 1 - α / 2 := by
    dsimp only [q, olsStudentTQuantile, μ]
    exact Measure.cdf_quantile _ hcont h1m.1 h1m.2
  have hupper : μ.real (Set.Ici q) = α / 2 := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := q)),
      Measure.measureReal_Ioi_eq_one_sub_cdf μ q, hcdf_q]
    ring
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (TauCeti.Probability.integrable_sq_studentTMeasure_iff hν_pos).2 hν2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x : ℝ ↦ sq_nonneg x) hint_sq (q ^ 2)
  have hmeas_mono : μ.real (Set.Ici q) ≤ μ.real {x : ℝ | q ^ 2 ≤ x ^ 2} :=
    measureReal_mono fun x hx ↦ pow_le_pow_left₀ hq_pos.le hx 2
  have hbound1 : q ^ 2 * (α / 2) ≤ ν / (ν - 2) := by
    calc q ^ 2 * (α / 2)
        = q ^ 2 * μ.real (Set.Ici q) := by rw [hupper]
      _ ≤ q ^ 2 * μ.real {x : ℝ | q ^ 2 ≤ x ^ 2} :=
          mul_le_mul_of_nonneg_left hmeas_mono (sq_nonneg q)
      _ ≤ ∫ x, x ^ 2 ∂μ := hmarkov
      _ = ν / (ν - 2) := TauCeti.Probability.integral_sq_studentTMeasure hν2
  have hν_le3 : ν / (ν - 2) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbound2 : q ^ 2 * (α / 2) ≤ 3 := hbound1.trans hν_le3
  rw [le_div_iff₀ hα.1]
  linarith

/-! ## Mean-Centring Helmert Isometry and `Measure.pi` Transpose -/

private noncomputable def onesUnitVec (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹)

private lemma norm_onesUnitVec (m : ℕ) : ‖onesUnitVec m‖ = 1 := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [EuclideanSpace.norm_eq]
  simp only [onesUnitVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hm.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hm.ne', Real.sqrt_one]

private noncomputable def meanZeroSubmodule (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  (Submodule.span ℝ {onesUnitVec m})ᗮ

private lemma finrank_meanZeroSubmodule (m : ℕ) :
    Module.finrank ℝ (meanZeroSubmodule m) = m := by
  have h1 : onesUnitVec m ≠ 0 := by
    intro h0
    have := norm_onesUnitVec m
    rw [h0, norm_zero] at this
    norm_num at this
  have hspan : Module.finrank ℝ (Submodule.span ℝ {onesUnitVec m}) = 1 :=
    finrank_span_singleton h1
  have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {onesUnitVec m})
  rw [hspan, finrank_euclideanSpace_fin] at htot
  change Module.finrank ℝ (Submodule.span ℝ {onesUnitVec m})ᗮ = m
  omega

private noncomputable def helmertONB (m : ℕ) :
    OrthonormalBasis (Fin m) ℝ (meanZeroSubmodule m) :=
  (stdOrthonormalBasis ℝ (meanZeroSubmodule m)).reindex (finCongr (finrank_meanZeroSubmodule m))

/-- An $m \times (m + 1)$ Helmert-type row-orthonormal matrix whose rows sum to $0$ and span the
mean-zero hyperplane in $\mathbb{R}^{m+1}$. -/
noncomputable def helmertMat (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of (fun r i ↦ ((helmertONB m r : meanZeroSubmodule m) :
    EuclideanSpace ℝ (Fin (m + 1))) i)

theorem helmertMat_row_sum_zero (m : ℕ) (r : Fin m) :
    ∑ i : Fin (m + 1), helmertMat m r i = 0 := by
  have hmem : ((helmertONB m r : meanZeroSubmodule m) : EuclideanSpace ℝ (Fin (m + 1))) ∈
      (Submodule.span ℝ {onesUnitVec m})ᗮ := (helmertONB m r).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hmem
  have hsum : ⟪onesUnitVec m, ((helmertONB m r : meanZeroSubmodule m) :
      EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ =
      (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (m + 1), helmertMat m r i := by
    simp [onesUnitVec, helmertMat, PiLp.inner_apply, Finset.mul_sum, mul_comm]
  rw [hsum] at hmem
  have hinv_ne : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  exact (mul_eq_zero.mp hmem).resolve_left hinv_ne

theorem helmertMat_mul_transpose (m : ℕ) :
    helmertMat m * (helmertMat m)ᵀ = 1 := by
  ext r s
  have horth := (helmertONB m).orthonormal
  rw [orthonormal_iff_ite] at horth
  have h := horth r s
  rw [Submodule.coe_inner] at h
  simpa only [helmertMat, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, Matrix.one_apply] using h

private lemma starProjection_meanZeroSubmodule (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (meanZeroSubmodule m).starProjection x = meanCenterVec x := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmc_mem : meanCenterVec x ∈ meanZeroSubmodule m := by
    change meanCenterVec x ∈ (Submodule.span ℝ {onesUnitVec m})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    have hsum : ∑ i : Fin (m + 1), meanCenterVec x i = 0 := by
      simp only [meanCenterVec]
      change ∑ i : Fin (m + 1), (x i - (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (m + 1), x j) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, sub_self]
    have hin : ⟪onesUnitVec m, meanCenterVec x⟫_ℝ =
        (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (m + 1), meanCenterVec x i := by
      simp [onesUnitVec, PiLp.inner_apply, Finset.mul_sum, mul_comm]
    rw [hin, hsum, mul_zero]
  let c : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), x j)
  have hdiff_eq : x - meanCenterVec x = c • onesUnitVec m := by
    ext i
    have hsqrt_ne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
    change x i - (x i - (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j) =
      c * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹
    dsimp only [c]
    calc x i - (x i - (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j)
        = (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j := by ring
      _ = (Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹) *
            ((((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j) := by
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = _ := by ring
  have hspan_orth : x - meanCenterVec x ∈ (meanZeroSubmodule m)ᗮ := by
    rw [hdiff_eq]
    exact Submodule.le_orthogonal_orthogonal _
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
  exact Submodule.eq_starProjection_of_mem_orthogonal hmc_mem hspan_orth

private lemma inner_helmertMat_eq_inner_meanCenterVec (m : ℕ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪(helmertMat m).toEuclideanLin x, (helmertMat m).toEuclideanLin y⟫_ℝ =
      ⟪meanCenterVec x, meanCenterVec y⟫_ℝ := by
  have hrepr : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      (helmertMat m).toEuclideanLin z =
        (helmertONB m).repr ((meanZeroSubmodule m).orthogonalProjectionOnto z) := fun z ↦ by
    ext r
    rw [OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, toEuclideanLin_apply_coord]
    simp [helmertMat, PiLp.inner_apply, mul_comm]
  rw [hrepr x, hrepr y, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_meanZeroSubmodule, starProjection_meanZeroSubmodule]

private lemma measure_pi_uncurry {ι κ : Type} {α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ ν).map
        (MeasurableEquiv.curry ι κ α).symm =
      Measure.pi fun _ : ι × κ ↦ ν := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (MeasurableEquiv.curry ι κ α).symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i : ι ↦ Set.pi Set.univ (fun j : κ ↦ s (i, j))) := by
    ext f
    simp [MeasurableEquiv.coe_curry_symm, Function.uncurry, Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p ↦ ν (s p)).symm

private lemma measure_pi_flip {ι κ : Type} {α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ ν).map (fun f j i ↦ f i j) =
      Measure.pi fun _ : κ ↦ Measure.pi fun _ : ι ↦ ν := by
  let e₁ := MeasurableEquiv.curry ι κ α
  let e₂ := MeasurableEquiv.curry κ ι α
  let sw : (ι × κ → α) → (κ × ι → α) := fun g q ↦ g q.swap
  have hfun : (fun (f : ι → κ → α) j i ↦ f i j) = e₂ ∘ sw ∘ e₁.symm := rfl
  have hm_swap : Measurable sw := Measurable.of_eval fun q ↦ measurable_pi_apply q.swap
  rw [hfun, ← Measure.map_map e₂.measurable (hm_swap.comp e₁.symm.measurable),
    ← Measure.map_map hm_swap e₁.symm.measurable, measure_pi_uncurry]
  have hswap : (Measure.pi fun _ : ι × κ ↦ ν).map sw = Measure.pi fun _ : κ × ι ↦ ν :=
    (measurePreserving_piCongrLeft (fun _ : κ × ι ↦ ν) (Equiv.prodComm ι κ)).map_eq
  rw [hswap]
  have h_inv := congrArg (fun μ : Measure (κ × ι → α) ↦ μ.map e₂)
    (measure_pi_uncurry (ι := κ) (κ := ι) ν)
  rw [Measure.map_map e₂.measurable e₂.symm.measurable, e₂.self_comp_symm, Measure.map_id] at h_inv
  exact h_inv.symm

private lemma helmert_map_pi_gaussianReal (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map
        (fun x : Fin (m + 1) → ℝ ↦
          ((helmertMat m).toEuclideanLin (WithLp.toLp 2 x)).ofLp) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have h2 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (m + 1))) Matrix.PosSemidef.one (helmertMat m) 0
  rw [Matrix.mul_one, helmertMat_mul_transpose, map_zero, add_zero] at h2
  have h3 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin m))
  simp only [PiLp.zero_apply] at h1 h3
  have hmap : ((Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
      (fun x ↦ (helmertMat m).toEuclideanLin x + 0) =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [← h1, h2, h3]
  have hpush := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin m)) ↦ μ.map WithLp.ofLp) hmap
  rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (by fun_prop),
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    at hpush
  simpa only [Function.comp_def, add_zero, WithLp.ofLp_toLp, Measure.map_id'] using hpush

/-- Rowwise Helmert reduction of an $(m + 1) \times p$ design into an $m \times p$ design. -/
noncomputable def helmertTransformDesign {m p : ℕ}
    (U : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) : Fin m → EuclideanSpace ℝ (Fin p) :=
  fun r ↦ WithLp.toLp 2 (fun l : Fin p ↦ ∑ i : Fin (m + 1), helmertMat m r i * U i l)

theorem measurable_helmertTransformDesign {m p : ℕ} :
    Measurable (helmertTransformDesign (m := m) (p := p)) := by
  unfold helmertTransformDesign
  fun_prop

theorem helmertTransformDesign_map_pi_multivariateGaussian {m p : ℕ}
    (μ_U : EuclideanSpace ℝ (Fin p)) (S_U : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ multivariateGaussian μ_U S_U).map
        helmertTransformDesign =
      Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U := by
  have hlaw_U := TauCeti.Probability.multivariateGaussian_eq_map_pi μ_U S_U
  have hlaw_0 := TauCeti.Probability.multivariateGaussian_eq_map_pi 0 S_U
  let A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_U)
  let g : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun y ↦ μ_U + A ((EuclideanSpace.equiv (Fin p) ℝ).symm y)
  let g₀ : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun y ↦ 0 + A ((EuclideanSpace.equiv (Fin p) ℝ).symm y)
  have hg_meas : Measurable g := by fun_prop
  have hg₀_meas : Measurable g₀ := by fun_prop
  change multivariateGaussian μ_U S_U =
    (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g at hlaw_U
  change multivariateGaussian 0 S_U =
    (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g₀ at hlaw_0
  have : ∀ _ : Fin (m + 1), SigmaFinite ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g) :=
    fun _ ↦ by rw [← hlaw_U]; infer_instance
  have : ∀ _ : Fin m, SigmaFinite ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map g₀) :=
    fun _ ↦ by rw [← hlaw_0]; infer_instance
  have hpi_U : (Measure.pi fun _ : Fin (m + 1) ↦ multivariateGaussian μ_U S_U) =
      (Measure.pi fun _ : Fin (m + 1) ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map
        (fun Z i ↦ g (Z i)) := by
    simp_rw [hlaw_U]
    exact (Measure.pi_map_pi fun _ ↦ hg_meas.aemeasurable).symm
  have hpi_0 : (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U) =
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map
        (fun W r ↦ g₀ (W r)) := by
    simp_rw [hlaw_0]
    exact (Measure.pi_map_pi fun _ ↦ hg₀_meas.aemeasurable).symm
  let Hcol : (Fin (m + 1) → ℝ) → (Fin m → ℝ) :=
    fun x ↦ ((helmertMat m).toEuclideanLin (WithLp.toLp 2 x)).ofLp
  have hHcol_meas : Measurable Hcol := by
    refine Measurable.of_eval fun r ↦ ?_
    have h_eq : (fun x : Fin (m + 1) → ℝ ↦ Hcol x r) =
        fun x ↦ ∑ i : Fin (m + 1), helmertMat m r i * x i := by
      ext x
      exact toEuclideanLin_apply_coord (helmertMat m) (WithLp.toLp 2 x) r
    rw [h_eq]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hHcol_law : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map Hcol =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := helmert_map_pi_gaussianReal m
  have : ∀ _ : Fin p, SigmaFinite ((Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map Hcol) :=
    fun _ ↦ by rw [hHcol_law]; infer_instance
  have hcol_pi :
      (Measure.pi fun _ : Fin (m + 1) ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map
        (fun (Z : Fin (m + 1) → Fin p → ℝ) (r : Fin m) (l : Fin p) ↦
          ∑ i : Fin (m + 1), helmertMat m r i * Z i l) =
      Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
    let flip₁ : (Fin (m + 1) → Fin p → ℝ) → (Fin p → Fin (m + 1) → ℝ) := fun Z l i ↦ Z i l
    let flip₂ : (Fin p → Fin m → ℝ) → (Fin m → Fin p → ℝ) := fun Y r l ↦ Y l r
    have hflip₁ : Measurable flip₁ :=
      Measurable.of_eval fun l ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply l).comp (measurable_pi_apply i)
    have hflip₂ : Measurable flip₂ :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun l ↦
        (measurable_pi_apply r).comp (measurable_pi_apply l)
    have hcomp : (fun (Z : Fin (m + 1) → Fin p → ℝ) (r : Fin m) (l : Fin p) ↦
        ∑ i : Fin (m + 1), helmertMat m r i * Z i l) =
        flip₂ ∘ (fun Y l ↦ Hcol (Y l)) ∘ flip₁ := by
      ext Z r l
      exact (toEuclideanLin_apply_coord (helmertMat m) (WithLp.toLp 2 fun i ↦ Z i l) r).symm
    have hm_mid : Measurable (fun (Y : Fin p → Fin (m + 1) → ℝ) l ↦ Hcol (Y l)) :=
      Measurable.of_eval fun l ↦ hHcol_meas.comp (measurable_pi_apply l)
    rw [hcomp, ← Measure.map_map hflip₂ (hm_mid.comp hflip₁),
      ← Measure.map_map hm_mid hflip₁, measure_pi_flip,
      Measure.pi_map_pi fun _ ↦ hHcol_meas.aemeasurable]
    simp_rw [hHcol_law]
    exact measure_pi_flip (gaussianReal 0 1)
  have halg : (helmertTransformDesign ∘ fun (Z : Fin (m + 1) → Fin p → ℝ) i ↦ g (Z i)) =
      (fun (W : Fin m → Fin p → ℝ) r ↦ g₀ (W r)) ∘
        fun (Z : Fin (m + 1) → Fin p → ℝ) r l ↦
          ∑ i : Fin (m + 1), helmertMat m r i * Z i l := by
    ext Z r l
    have hsum_vec : ∑ i : Fin (m + 1), helmertMat m r i • g (Z i) =
        g₀ (fun l' ↦ ∑ i : Fin (m + 1), helmertMat m r i * Z i l') := by
      dsimp only [g, g₀]
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, helmertMat_row_sum_zero,
        zero_smul, zero_add, ← map_smul, ← map_sum]
      congr 2
      ext l'
      simp [Finset.sum_apply]
    have hl := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v l) hsum_vec
    rw [euclidean_finset_sum_apply] at hl
    simpa [helmertTransformDesign, PiLp.smul_apply, smul_eq_mul] using hl
  have hm_Z : Measurable (fun (Z : Fin (m + 1) → Fin p → ℝ) i ↦ g (Z i)) :=
    Measurable.of_eval fun i ↦ hg_meas.comp (measurable_pi_apply i)
  have hm_W : Measurable (fun (W : Fin m → Fin p → ℝ) r ↦ g₀ (W r)) :=
    Measurable.of_eval fun r ↦ hg₀_meas.comp (measurable_pi_apply r)
  have hm_H : Measurable (fun (Z : Fin (m + 1) → Fin p → ℝ) (r : Fin m) (l : Fin p) ↦
      ∑ i : Fin (m + 1), helmertMat m r i * Z i l) :=
    Measurable.of_eval fun r ↦ Measurable.of_eval fun l ↦
      Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply i))
  rw [hpi_U, hpi_0, Measure.map_map measurable_helmertTransformDesign hm_Z, halg,
    ← Measure.map_map hm_W hm_H, hcol_pi]

/-! ## Algebraic Invariance of OLS Quantities under Helmert Transformation -/

theorem helmert_wishartGram_eq_olsGram {m p : ℕ}
    (U : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    (TauCeti.Probability.wishartGram (helmertTransformDesign U) : Matrix (Fin p) (Fin p) ℝ) =
      olsGram U := by
  ext l₁ l₂
  let u₁ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ U i l₁)
  let u₂ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ U i l₂)
  have h1 : (TauCeti.Probability.wishartGram (helmertTransformDesign U) :
      Matrix (Fin p) (Fin p) ℝ) l₁ l₂ =
      ⟪(helmertMat m).toEuclideanLin u₁, (helmertMat m).toEuclideanLin u₂⟫_ℝ := by
    simp only [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    simp [helmertTransformDesign, u₁, u₂, mul_comm]
  have h2 : olsGram U l₁ l₂ = ⟪meanCenterVec u₁, meanCenterVec u₂⟫_ℝ := by
    simp [olsGram, TauCeti.Probability.coe_wishartGram, olsCenteredDesign, meanCenterVec,
      Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.inner_apply, u₁, u₂, mul_comm]
  rw [h1, h2, inner_helmertMat_eq_inner_meanCenterVec]

theorem helmert_linear_model_betaHat_and_residNorm {m k : ℕ}
    (U : Fin (m + 1) → EuclideanSpace ℝ (Fin (k + 1)))
    (η : EuclideanSpace ℝ (Fin (m + 1)))
    (μ₀ σ : ℝ) (β : EuclideanSpace ℝ (Fin (k + 1))) :
    let X : Fin (m + 1) → ℝ := fun i ↦ μ₀ + ⟪β, U i⟫_ℝ + σ * η i
    let V : Fin m → EuclideanSpace ℝ (Fin (k + 1)) := helmertTransformDesign U
    let E : EuclideanSpace ℝ (Fin m) := (helmertMat m).toEuclideanLin η
    let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (TauCeti.Probability.wishartGram V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    let M : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of (fun r l ↦ V r l)
    0 < G.det →
      olsBetaHat U X = β + σ • ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin E)) ∧
      ‖olsResidVec U X‖ =
        |σ| * ‖E - M.toEuclideanLin ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin E))‖ := by
  intro X V E G M hG_det
  have hG_eq : G = olsGram U := helmert_wishartGram_eq_olsGram U
  let xVec : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 X
  have hHX : (helmertMat m).toEuclideanLin xVec = M.toEuclideanLin β + σ • E := by
    ext r
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, E]
    rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    have hX_apply : ∀ i, xVec i = μ₀ + (∑ l, U i l * β l) + σ * η i := fun i ↦ by
      simp [xVec, X, PiLp.inner_apply]
    simp_rw [hX_apply]
    calc ∑ i : Fin (m + 1), helmertMat m r i * (μ₀ + (∑ l, U i l * β l) + σ * η i)
        = μ₀ * (∑ i, helmertMat m r i) +
            (∑ i, ∑ l, helmertMat m r i * (U i l * β l)) +
            σ * ∑ i, helmertMat m r i * η i := by
          have h1 : ∀ i, helmertMat m r i * (μ₀ + (∑ l, U i l * β l) + σ * η i) =
              μ₀ * helmertMat m r i + (∑ l, helmertMat m r i * (U i l * β l)) +
                σ * (helmertMat m r i * η i) := fun i ↦ by
            rw [mul_add, mul_add, Finset.mul_sum]
            ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ l, M r l * β l) + σ * ∑ i, helmertMat m r i * η i := by
          rw [helmertMat_row_sum_zero, mul_zero, zero_add, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [M, V, helmertTransformDesign, Matrix.of_apply]
          change ∑ i, helmertMat m r i * (U i l * β l) =
            (∑ i, helmertMat m r i * U i l) * β l
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hCross : olsCrossVec U X = Mᵀ.toEuclideanLin ((helmertMat m).toEuclideanLin xVec) := by
    ext l
    let u_l : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ U i l)
    have hHu : (helmertMat m).toEuclideanLin u_l = WithLp.toLp 2 (fun r ↦ V r l) := by
      ext r
      rw [toEuclideanLin_apply_coord]
      rfl
    have h1 : olsCrossVec U X l = ⟪meanCenterVec u_l, meanCenterVec xVec⟫_ℝ := by
      simp [olsCrossVec, olsCenteredDesign, meanCenterVec, PiLp.inner_apply, u_l, xVec, mul_comm]
    rw [h1, ← inner_helmertMat_eq_inner_meanCenterVec m u_l xVec, hHu,
      toEuclideanLin_apply_coord]
    simp [M, PiLp.inner_apply, mul_comm]
  have hMTM : Mᵀ * M = G := matrix_transpose_mul_eq_wishartGram V
  have hMT_Mβ : Mᵀ.toEuclideanLin (M.toEuclideanLin β) = G.toEuclideanLin β := by
    apply WithLp.ofLp_injective
    change Mᵀ *ᵥ (M *ᵥ β.ofLp) = G *ᵥ β.ofLp
    rw [Matrix.mulVec_mulVec, hMTM]
  have hGinv_G : (G⁻¹).toEuclideanLin (G.toEuclideanLin β) = β := by
    apply WithLp.ofLp_injective
    change G⁻¹ *ᵥ (G *ᵥ β.ofLp) = β.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_det.ne'.isUnit, Matrix.one_mulVec]
  have hBeta : olsBetaHat U X = β + σ • ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin E)) := by
    dsimp only [olsBetaHat]
    rw [← hG_eq, hCross, hHX, map_add, map_smul, hMT_Mβ, map_add, map_smul, hGinv_G]
  refine ⟨hBeta, ?_⟩
  let rawRes : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun i ↦ X i - ⟪U i, olsBetaHat U X⟫_ℝ)
  have hmc_raw : meanCenterVec rawRes = olsResidVec U X := by
    ext i
    change (X i - ⟪U i, olsBetaHat U X⟫_ℝ) -
        (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, (X j - ⟪U j, olsBetaHat U X⟫_ℝ) =
      meanCenterVec (WithLp.toLp 2 X) i - ⟪olsCenteredDesign U i, olsBetaHat U X⟫_ℝ
    simp only [meanCenterVec, olsCenteredDesign, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    change (X i - ∑ l, (olsBetaHat U X) l * U i l) -
        (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, (X j - ∑ l, (olsBetaHat U X) l * U j l) =
      (X i - (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, X j) -
        ∑ l, (olsBetaHat U X) l * (U i l - (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, U j l)
    have hsum_inner : ∑ j : Fin (m + 1), ∑ l : Fin (k + 1), (olsBetaHat U X) l * U j l =
        ∑ l : Fin (k + 1), (olsBetaHat U X) l * ∑ j : Fin (m + 1), U j l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [Finset.sum_sub_distrib, hsum_inner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hcomm : ∑ l : Fin (k + 1), ∑ j : Fin (m + 1),
        (((m + 1 : ℕ) : ℝ))⁻¹ * ((olsBetaHat U X) l * U j l) =
        ∑ l : Fin (k + 1), ∑ j : Fin (m + 1),
          (olsBetaHat U X) l * ((((m + 1 : ℕ) : ℝ))⁻¹ * U j l) :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomm]
    ring
  have hH_raw : (helmertMat m).toEuclideanLin rawRes =
      σ • (E - M.toEuclideanLin ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin E))) := by
    have hraw_eq : rawRes = xVec -
        ∑ l : Fin (k + 1), (olsBetaHat U X l) • WithLp.toLp 2 (fun i ↦ U i l) := by
      ext i
      rw [PiLp.sub_apply, euclidean_finset_sum_apply]
      simp [rawRes, xVec, PiLp.inner_apply, mul_comm]
    have hH_fit : (helmertMat m).toEuclideanLin
        (∑ l : Fin (k + 1), (olsBetaHat U X l) • WithLp.toLp 2 (fun i ↦ U i l)) =
        M.toEuclideanLin (olsBetaHat U X) := by
      rw [map_sum]
      ext r
      rw [euclidean_finset_sum_apply, toEuclideanLin_apply_coord]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, mul_comm]
      rfl
    rw [hraw_eq, map_sub, hH_fit, hHX, hBeta, map_add, map_smul, smul_sub]
    abel
  have hnorm_sq : ‖(helmertMat m).toEuclideanLin rawRes‖ ^ 2 = ‖meanCenterVec rawRes‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_helmertMat_eq_inner_meanCenterVec]
  have hnorm_eq : ‖olsResidVec U X‖ = ‖(helmertMat m).toEuclideanLin rawRes‖ := by
    rw [← hmc_raw]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq.symm
  rw [hnorm_eq, hH_raw, norm_smul, Real.norm_eq_abs]

/-! ## Conditional-to-Unconditional Gaussian--Chi-Squared Extraction -/

/-- Normalized $Z$-score component of the projected noise vector $e \in \mathbb{R}^m$ along the
first regression contrast $(G(v)^{-1} M(v)^\top e)_0 / \sqrt{(G(v)^{-1})_{0,0}}$. -/
@[expose]
noncomputable def olsNoiseZ {m k : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin (k + 1))) (e : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (TauCeti.Probability.wishartGram v : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let M : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of (fun r l ↦ v r l)
  if 0 < G.det then
    (Real.sqrt ((G⁻¹) 0 0))⁻¹ * ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e)) 0
  else if h : 0 < m then e ⟨0, h⟩ else 0

/-- Squared residual norm $\|(I_m - P_{M(v)}) e\|_2^2$ of the noise vector $e \in \mathbb{R}^m$. -/
@[expose]
noncomputable def olsNoiseS {m k : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin (k + 1))) (e : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (TauCeti.Probability.wishartGram v : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let M : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of (fun r l ↦ v r l)
  if 0 < G.det then
    ‖e - M.toEuclideanLin ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e))‖ ^ 2
  else 0

theorem measurable_olsNoiseZS {m k : ℕ} :
    Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × EuclideanSpace ℝ (Fin m) ↦
      (olsNoiseZ p.1 p.2, olsNoiseS p.1 p.2)) := by
  let Gf : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × EuclideanSpace ℝ (Fin m) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun p ↦ (TauCeti.Probability.wishartGram p.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  have hG_cont : Continuous Gf :=
    continuous_subtype_val.comp (continuous_wishartGram.comp continuous_fst)
  have hGinv_meas : Measurable (fun p ↦ (Gf p)⁻¹) :=
    measurable_matrix_inv_real.comp hG_cont.measurable
  have hMTe_cont : Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) ×
      EuclideanSpace ℝ (Fin m) ↦
        (Matrix.of (fun r l ↦ p.1 r l))ᵀ.toEuclideanLin p.2) := by
    have h_eq : (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × EuclideanSpace ℝ (Fin m) ↦
        (Matrix.of (fun r l ↦ p.1 r l))ᵀ.toEuclideanLin p.2) =
        fun p ↦ WithLp.toLp 2 (fun l : Fin (k + 1) ↦ ∑ r : Fin m, p.1 r l * p.2 r) := by
      ext p l
      exact toEuclideanLin_apply_coord _ _ l
    rw [h_eq]
    fun_prop
  have hbetaE_meas : Measurable (fun p ↦
      ((Gf p)⁻¹).toEuclideanLin ((Matrix.of (fun r l ↦ p.1 r l))ᵀ.toEuclideanLin p.2)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun l ↦ ?_)
    suffices Measurable (fun p ↦
      (((Gf p)⁻¹).toEuclideanLin
        ((Matrix.of (fun r l' ↦ p.1 r l'))ᵀ.toEuclideanLin p.2)) l) from this
    have h_eq : (fun p ↦
        (((Gf p)⁻¹).toEuclideanLin
          ((Matrix.of (fun r l' ↦ p.1 r l'))ᵀ.toEuclideanLin p.2)) l) =
        fun p ↦ ∑ l' : Fin (k + 1), ((Gf p)⁻¹) l l' *
          ((Matrix.of (fun r l'' ↦ p.1 r l''))ᵀ.toEuclideanLin p.2) l' := by
      ext p
      exact toEuclideanLin_apply_coord _ _ l
    rw [h_eq]
    refine Finset.measurable_sum _ fun l' _ ↦ ?_
    exact ((measurable_matrix_entry l l').comp hGinv_meas).mul
      (((continuous_apply l').comp ((PiLp.continuous_ofLp 2 _).comp hMTe_cont)).measurable)
  have hfitE_meas : Measurable (fun p ↦
      (Matrix.of (fun r l ↦ p.1 r l)).toEuclideanLin
        (((Gf p)⁻¹).toEuclideanLin ((Matrix.of (fun r l ↦ p.1 r l))ᵀ.toEuclideanLin p.2))) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun r ↦ ?_)
    suffices Measurable (fun p ↦
      ((Matrix.of (fun r' l ↦ p.1 r' l)).toEuclideanLin
        (((Gf p)⁻¹).toEuclideanLin
          ((Matrix.of (fun r' l ↦ p.1 r' l))ᵀ.toEuclideanLin p.2))) r) from this
    have h_eq : (fun p ↦
        ((Matrix.of (fun r' l ↦ p.1 r' l)).toEuclideanLin
          (((Gf p)⁻¹).toEuclideanLin
            ((Matrix.of (fun r' l ↦ p.1 r' l))ᵀ.toEuclideanLin p.2))) r) =
        fun p ↦ ∑ l : Fin (k + 1), p.1 r l *
          (((Gf p)⁻¹).toEuclideanLin
            ((Matrix.of (fun r' l' ↦ p.1 r' l'))ᵀ.toEuclideanLin p.2)) l := by
      ext p
      exact toEuclideanLin_apply_coord _ _ r
    rw [h_eq]
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    exact ((continuous_apply l).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_apply r).comp continuous_fst))).measurable.mul
      (((continuous_apply l).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hbetaE_meas)
  have hS_set : MeasurableSet
      {p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × EuclideanSpace ℝ (Fin m) |
        0 < (Gf p).det} :=
    measurableSet_lt measurable_const hG_cont.matrix_det.measurable
  have h00_meas : Measurable (fun p ↦ ((Gf p)⁻¹) 0 0) :=
    (measurable_matrix_entry 0 0).comp hGinv_meas
  have he0_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) ×
      EuclideanSpace ℝ (Fin m) ↦ if h : 0 < m then p.2 ⟨0, h⟩ else 0) := by
    split_ifs with hm
    · exact ((continuous_apply (⟨0, hm⟩ : Fin m)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).measurable
    · exact measurable_const
  have hZ_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) ×
      EuclideanSpace ℝ (Fin m) ↦ olsNoiseZ p.1 p.2) :=
    Measurable.ite hS_set
      ((Real.continuous_sqrt.measurable.comp h00_meas).inv.mul
        (((continuous_apply (0 : Fin (k + 1))).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
          hbetaE_meas))
      he0_meas
  have hS_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) ×
      EuclideanSpace ℝ (Fin m) ↦ olsNoiseS p.1 p.2) :=
    Measurable.ite hS_set ((continuous_snd.measurable.sub hfitE_meas).norm.pow_const 2)
      measurable_const
  exact hZ_meas.prodMk hS_meas

private lemma olsNoiseZS_fiber_law {m k : ℕ} (hkm : k + 1 < m)
    (v : Fin m → EuclideanSpace ℝ (Fin (k + 1)))
    (hG : (TauCeti.Probability.wishartGram v : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun e ↦ (olsNoiseZ v e, olsNoiseS v e)) =
      (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((m - (k + 1) : ℕ) : ℝ)) := by
  set G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (TauCeti.Probability.wishartGram v : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let M : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of (fun r l ↦ v r l)
  have hG_det : 0 < G.det := hG.det_pos
  have hG_inv : G⁻¹.PosDef := hG.inv
  set s₀ : ℝ := (G⁻¹) 0 0
  have hs0_pos : 0 < s₀ := hG_inv.diag_pos
  have hMTM : Mᵀ * M = G := matrix_transpose_mul_eq_wishartGram v
  let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun l ↦ if l = 0 then (1 : ℝ) else 0)
  let a : EuclideanSpace ℝ (Fin m) := M.toEuclideanLin ((G⁻¹).toEuclideanLin e₀)
  let u : EuclideanSpace ℝ (Fin m) := (Real.sqrt s₀)⁻¹ • a
  have ha_sq : ⟪a, a⟫_ℝ = s₀ := by
    dsimp only [a]
    rw [inner_toEuclideanLin_right]
    have hMT_M : Mᵀ.toEuclideanLin (M.toEuclideanLin ((G⁻¹).toEuclideanLin e₀)) = e₀ := by
      apply WithLp.ofLp_injective
      change Mᵀ *ᵥ (M *ᵥ (G⁻¹ *ᵥ e₀.ofLp)) = e₀.ofLp
      rw [Matrix.mulVec_mulVec (G⁻¹ *ᵥ e₀.ofLp) Mᵀ M, hMTM, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hG_det.ne'.isUnit, Matrix.one_mulVec]
    rw [hMT_M]
    simp [e₀, PiLp.inner_apply, Matrix.mulVec, dotProduct, s₀]
  have hu_norm : ⟪u, u⟫_ℝ = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ha_sq]
    have halg : (Real.sqrt s₀)⁻¹ * ((Real.sqrt s₀)⁻¹ * s₀) = ((Real.sqrt s₀) ^ 2)⁻¹ * s₀ := by
      ring
    rw [halg, Real.sq_sqrt hs0_pos.le, inv_mul_cancel₀ hs0_pos.ne']
  let C : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range M.toEuclideanLin
  have hu_mem : u ∈ C := Submodule.smul_mem C _ ⟨(G⁻¹).toEuclideanLin e₀, rfl⟩
  have hM_inj : Function.Injective M.toEuclideanLin := by
    intro b₁ b₂ hb
    have hinv : ∀ b, (G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin (M.toEuclideanLin b)) = b :=
      fun b ↦ by
        apply WithLp.ofLp_injective
        change G⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ b.ofLp)) = b.ofLp
        rw [Matrix.mulVec_mulVec b.ofLp Mᵀ M, hMTM, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hG_det.ne'.isUnit, Matrix.one_mulVec]
    rw [← hinv b₁, hb, hinv b₂]
  let d : ℕ := m - (k + 1)
  have hfinrank_C : Module.finrank ℝ C = k + 1 := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective M.toEuclideanLin hM_inj),
      finrank_euclideanSpace_fin]
  have hfinrank_perp : Module.finrank ℝ Cᗮ = d := by
    have htot := Submodule.finrank_add_finrank_orthogonal C
    rw [hfinrank_C, finrank_euclideanSpace_fin] at htot
    omega
  let bPerp : OrthonormalBasis (Fin d) ℝ Cᗮ :=
    (stdOrthonormalBasis ℝ Cᗮ).reindex (finCongr hfinrank_perp)
  let L : Matrix (Fin (d + 1)) (Fin m) ℝ :=
    Matrix.of (fun j r ↦ Fin.cases (u r)
      (fun j' : Fin d ↦ ((bPerp j' : Cᗮ) : EuclideanSpace ℝ (Fin m)) r) j)
  have hLLT : L * Lᵀ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, ite_true]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hu_norm
      exact hu_norm
    · have hne : (0 : Fin (d + 1)) ≠ i₂.succ := (Fin.succ_ne_zero i₂).symm
      rw [ite_eq_right hne]
      have h0 : ⟪u, ((bPerp i₂ : Cᗮ) : EuclideanSpace ℝ (Fin m))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hu_mem (bPerp i₂).2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h0
      simp only [L, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ]
      exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans h0
    · rw [ite_eq_right (Fin.succ_ne_zero i₁)]
      have h0 : ⟪((bPerp i₁ : Cᗮ) : EuclideanSpace ℝ (Fin m)), u⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal hu_mem (bPerp i₁).2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h0
      simp only [L, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ]
      exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans h0
    · simp only [L, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_succ, Fin.succ_inj]
      have horth := bPerp.orthonormal
      rw [orthonormal_iff_ite] at horth
      have h := horth i₁ i₂
      rw [Submodule.coe_inner] at h
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
      exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans h
  have hZ_eq : ∀ e : EuclideanSpace ℝ (Fin m), olsNoiseZ v e = (L.toEuclideanLin e) 0 := fun e ↦ by
    dsimp only [olsNoiseZ]
    rw [ite_eq_left hG_det]
    have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := hG_inv.isHermitian
    have h1 : ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e)) 0 = ⟪a, e⟫_ℝ := by
      have he0 : ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e)) 0 =
          ⟪e₀, (G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e)⟫_ℝ := by
        simp [e₀, PiLp.inner_apply]
      rw [he0, inner_toEuclideanLin_right, hGinv_symm, inner_toEuclideanLin_right,
        Matrix.transpose_transpose]
    rw [h1, toEuclideanLin_apply_coord]
    simp only [L, u, s₀, Matrix.of_apply, Fin.cases_zero, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hS_eq : ∀ e : EuclideanSpace ℝ (Fin m),
      olsNoiseS v e = ∑ j : Fin d, ((L.toEuclideanLin e) j.succ) ^ 2 := fun e ↦ by
    dsimp only [olsNoiseS]
    rw [ite_eq_left hG_det]
    let fitE := M.toEuclideanLin ((G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e))
    let resE := e - fitE
    have hfit_mem : fitE ∈ C := ⟨(G⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin e), rfl⟩
    have hMT_fit : Mᵀ.toEuclideanLin fitE = Mᵀ.toEuclideanLin e := by
      apply WithLp.ofLp_injective
      change Mᵀ *ᵥ (M *ᵥ (G⁻¹ *ᵥ (Mᵀ *ᵥ e.ofLp))) = Mᵀ *ᵥ e.ofLp
      rw [Matrix.mulVec_mulVec (G⁻¹ *ᵥ (Mᵀ *ᵥ e.ofLp)) Mᵀ M, hMTM, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hG_det.ne'.isUnit, Matrix.one_mulVec]
    have hres_orth : resE ∈ Cᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨b, rfl⟩
      rw [inner_sub_left, inner_toEuclideanLin_right, inner_toEuclideanLin_right, hMT_fit,
        sub_self]
    have hcoord : ∀ j : Fin d, (L.toEuclideanLin e) j.succ = (bPerp.repr ⟨resE, hres_orth⟩) j :=
      fun j ↦ by
        rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
        have hfit0 : ⟪((bPerp j : Cᗮ) : EuclideanSpace ℝ (Fin m)), fitE⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hfit_mem (bPerp j).2
        have heq_in : ⟪((bPerp j : Cᗮ) : EuclideanSpace ℝ (Fin m)), resE⟫_ℝ =
            ⟪((bPerp j : Cᗮ) : EuclideanSpace ℝ (Fin m)), e⟫_ℝ := by
          dsimp only [resE]
          rw [inner_sub_right, hfit0, sub_zero]
        rw [heq_in, toEuclideanLin_apply_coord]
        simp only [L, Matrix.of_apply, Fin.cases_succ, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    simp_rw [hcoord]
    have hiso : ‖bPerp.repr ⟨resE, hres_orth⟩‖ = ‖resE‖ := (bPerp.repr).norm_map ⟨resE, hres_orth⟩
    rw [← hiso, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hL_law : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
      (1 : Matrix (Fin m) (Fin m) ℝ)).map L.toEuclideanLin =
      (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one L 0
    rw [Matrix.mul_one, hLLT, map_zero, add_zero] at h
    simpa only [add_zero, PiLp.zero_apply] using
      h.trans (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin (d + 1))))
  let projZS : (Fin (d + 1) → ℝ) → ℝ × ℝ := fun c ↦ (c 0, ∑ j : Fin d, (c j.succ) ^ 2)
  have hproj_comp : (fun e : EuclideanSpace ℝ (Fin m) ↦ (olsNoiseZ v e, olsNoiseS v e)) =
      (projZS ∘ WithLp.ofLp) ∘ L.toEuclideanLin := by
    ext e <;> simp [projZS, hZ_eq, hS_eq]
  have hL_meas : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [hproj_comp, ← Measure.map_map (by fun_prop) hL_meas,
    hL_law, Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
  have hsplit := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) 0).map_eq
  have hsum_sq := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) 1
  simp only [NNReal.coe_one, one_mul, Measure.map_id', Fintype.card_fin] at hsum_sq
  have hfactor : ((projZS ∘ WithLp.ofLp) ∘ WithLp.toLp 2) =
      Prod.map id (fun y : Fin d → ℝ ↦ ∑ j : Fin d, y j ^ 2) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0) := by
    ext c <;> simp [projZS, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
  have hsum_meas : Measurable (Prod.map (id : ℝ → ℝ) (fun y : Fin d → ℝ ↦ ∑ j : Fin d, y j ^ 2)) :=
    measurable_id.prodMap (by fun_prop)
  rw [hfactor, ← Measure.map_map hsum_meas
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).measurable,
    hsplit, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hsum_sq]

theorem ae_posDef_wishartGram_pi {m p : ℕ} (hpm : p ≤ m)
    {S_U : Matrix (Fin p) (Fin p) ℝ} (hS : S_U.PosDef) :
    ∀ᵐ v : Fin m → EuclideanSpace ℝ (Fin p)
      ∂(Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U),
      (TauCeti.Probability.wishartGram v : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  let μ_V := Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U
  have hindep : iIndepFun (fun (r : Fin m) (v : Fin m → EuclideanSpace ℝ (Fin p)) ↦ v r) μ_V :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ r : Fin m, HasLaw (fun v : Fin m → EuclideanSpace ℝ (Fin p) ↦ v r)
      (multivariateGaussian 0 S_U) μ_V := fun r ↦
    ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
  have hGram := TauCeti.Probability.hasLaw_wishartGram_gaussian hlaw hindep
  exact ae_of_ae_map hGram.aemeasurable
    (hGram.map_eq.symm ▸ TauCeti.Probability.ae_posDef_wishartGramMeasure hS hpm)

theorem olsNoise_joint_law {m k : ℕ} (hkm : k + 1 < m)
    {S_U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S_U.PosDef) :
    let μ_V : Measure (Fin m → EuclideanSpace ℝ (Fin (k + 1))) :=
      Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S_U
    let μ_E : Measure (EuclideanSpace ℝ (Fin m)) :=
      multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)
    let μ_ZS : Measure (ℝ × ℝ) :=
      (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((m - (k + 1) : ℕ) : ℝ))
    (μ_V.prod μ_E).map (fun p ↦ (p.1, (olsNoiseZ p.1 p.2, olsNoiseS p.1 p.2))) =
      μ_V.prod μ_ZS := by
  intro μ_V μ_E μ_ZS
  have hd_pos : 0 ≤ ((m - (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((m - (k + 1) : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_pos
  have : IsProbabilityMeasure μ_ZS := by dsimp only [μ_ZS]; infer_instance
  let Φ : (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × EuclideanSpace ℝ (Fin m) →
      (Fin m → EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ) :=
    fun p ↦ (p.1, (olsNoiseZ p.1 p.2, olsNoiseS p.1 p.2))
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk measurable_olsNoiseZS
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply hΦ_meas (hA.prod hB), Measure.prod_apply (hΦ_meas (hA.prod hB))]
  have hae_eq : (fun v ↦ μ_E (Prod.mk v ⁻¹' (Φ ⁻¹' (A ×ˢ B)))) =ᵐ[μ_V]
      fun v ↦ Set.indicator A (fun _ ↦ μ_ZS B) v := by
    filter_upwards [ae_posDef_wishartGram_pi hkm.le hS] with v hv
    by_cases hvA : v ∈ A
    · rw [Set.indicator_of_mem hvA]
      let f_v : EuclideanSpace ℝ (Fin m) → ℝ × ℝ := fun e ↦ (olsNoiseZ v e, olsNoiseS v e)
      have hf_v : Measurable f_v :=
        measurable_olsNoiseZS.comp (measurable_const.prodMk measurable_id)
      have hsec : Prod.mk v ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = f_v ⁻¹' B := by
        ext e
        simp [Φ, f_v, hvA]
      rw [hsec, ← Measure.map_apply hf_v hB, olsNoiseZS_fiber_law hkm v hv]
    · rw [Set.indicator_of_notMem hvA]
      have hsec : Prod.mk v ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ := by
        ext e
        simp [Φ, hvA]
      simp [hsec]
  rw [lintegral_congr_ae hae_eq, lintegral_indicator hA, setLIntegral_const, mul_comm]

end Papers.arxiv_2101_07108
