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

public import Papers.arxiv_2101_07108.OLSLinearModelBounds

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Pointwise Asymptotic Size and Power of the Sparse-Basis OLS $t$-Test (Equation 11)

Formalization of **Equation (11)** (`eq:OLStest`, `article.tex:655–660`, derivation in Appendix C.2
`article.tex:2866–2889`) of Lundborg, Shah, and Peters (2021/2022) (`arXiv:2101.07108v3`).

In the known-basis sparse Gaussian setting `sparseBasisGaussianClass e` of **Proposition 1**
(`article.tex:647–652`), where no test can achieve uniform size control together with non-trivial
power, the nominal $\alpha$-level OLS Student-$t$ test `olsTTest e a α n` regressing $X$ on an
intercept, $Y$, and the first $a(n)$ basis projections $Z_1, \dots, Z_{a(n)}$ achieves exact
*pointwise* asymptotic level $\alpha$ and *pointwise* asymptotic power $1$ whenever
$a(n) \to \infty$ and $n - a(n) \to \infty$:
\[
  \sup_{P \in \mathcal{P}_0} \lim_{n \to \infty} \mathbb{P}_P(\psi_n^{\mathrm{OLS}} = 1) = \alpha
  \qquad \text{and} \qquad
  \inf_{Q \in \mathcal{Q}} \lim_{n \to \infty} \mathbb{P}_Q(\psi_n^{\mathrm{OLS}} = 1) = 1.
\]
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix MatrixOrder ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Constant Regression Parameters Above the Sparsity Cutoff -/

private lemma exists_posDef_olsJointProj_law {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {P : Measure (ℝ × ℝ × H_Z)}
    (hP_ns : P ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z) (k : ℕ) :
    ∃ (m_k : EuclideanSpace ℝ (Fin (k + 2))) (S_k : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ),
      S_k.PosDef ∧
      P.map (fun p ↦ olsJointProj e k (packJointHilbert p)) = multivariateGaussian m_k S_k := by
  have : IsGaussian (P.map packJointHilbert) := hP_ns.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP_ns
  let Wk : (ℝ × ℝ × H_Z) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun p ↦ olsJointProj e k (packJointHilbert p)
  have hWk_meas : Measurable Wk :=
    (olsJointProj e k).continuous.measurable.comp measurable_packJointHilbert
  have hGk := isGaussian_and_ker_covOp_comp measurable_packJointHilbert hP_ns.2
    (olsJointProj e k) (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (olsJointProj_comp_adjoint e k))
  have : IsGaussian (P.map Wk) := hGk.1
  have hW_lp : MemLp Wk 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hWk_meas.aemeasurable).1
      IsGaussian.memLp_two_id
  have hker_map : LinearMap.ker (covOp (P.map Wk) id).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      ← covOp_eq_centeredCovarianceOperator hW_lp]
    exact hGk.2
  obtain ⟨S_k, hSk, hEq⟩ := exists_multivariateGaussian_posDef_of_ker_covOp_eq_bot
    (P.map Wk) hker_map
  exact ⟨∫ x, x ∂P.map Wk, S_k, hSk, hEq⟩

private noncomputable def olsRegSlope {p : ℕ}
    (S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : EuclideanSpace ℝ (Fin p) :=
  ((S.submatrix Fin.succ Fin.succ)⁻¹).toEuclideanLin (WithLp.toLp 2 (fun l ↦ S 0 l.succ))

private noncomputable def olsRegResidVar {p : ℕ}
    (S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : ℝ :=
  S 0 0 - ⟪WithLp.toLp 2 (fun l ↦ S 0 l.succ), olsRegSlope S⟫_ℝ

private lemma indepFun_pullback_map {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} {W : Ω → α} (hW : Measurable W) {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g (μ.map W)) :
    IndepFun (f ∘ W) (g ∘ W) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hst := h s t hs ht
  rw [Measure.map_apply hW ((hf hs).inter (hg ht)),
    Measure.map_apply hW (hf hs), Measure.map_apply hW (hg ht)] at hst
  exact hst

private lemma olsSparseCutoff_residuals_and_iff {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {P : Measure (ℝ × ℝ × H_Z)}
    (hP_ns : P ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z)
    (r : ℕ)
    (hCI_r : CondIndepRV P (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪e (r + k), p.2.2⟫_ℝ)
      (fun p (i : Fin r) ↦ ⟪e i, p.2.2⟫_ℝ))
    (m_r : EuclideanSpace ℝ (Fin (r + 2)))
    {S_r : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ} (hSr_pd : S_r.PosDef)
    (hWr_law : P.map (fun p ↦ olsJointProj e r (packJointHilbert p)) =
      multivariateGaussian m_r S_r) :
    ∃ (u_X u_Y : EuclideanSpace ℝ (Fin (r + 2))) (c0_X c0_Y : ℝ),
      u_X 0 = 1 ∧
      (∀ l : Fin (r + 1), u_X l.succ = -(olsRegSlope S_r) l) ∧
      u_Y 0 = 0 ∧
      u_Y (0 : Fin (r + 1)).succ = 1 ∧
      0 < Real.sqrt (olsRegResidVar S_r) ∧
      0 < olsRegResidVar (S_r.submatrix Fin.succ Fin.succ) ∧
      (S_r *ᵥ u_Y.ofLp) (0 : Fin (r + 1)).succ =
        olsRegResidVar (S_r.submatrix Fin.succ Fin.succ) ∧
      IndepFun (fun p ↦ ⟪u_X, olsJointProj e r (packJointHilbert p)⟫_ℝ + c0_X)
        (olsPackCovariates e r) P ∧
      IndepFun (fun p ↦ ⟪u_X, olsJointProj e r (packJointHilbert p)⟫_ℝ + c0_X)
        (fun p (j : Fin r) ↦ ⟪e j, p.2.2⟫_ℝ) P ∧
      (∀ m : ℕ, IndepFun (fun p ↦ ⟪u_X, olsJointProj e r (packJointHilbert p)⟫_ℝ + c0_X)
        (fun p ↦ ⟪e (r + m), p.2.2⟫_ℝ) P) ∧
      IndepFun (fun p ↦ ⟪u_Y, olsJointProj e r (packJointHilbert p)⟫_ℝ + c0_Y)
        (fun p ↦ p.2.2) P ∧
      ((olsRegSlope S_r) 0 = 0 ↔ IsCondIndepLaw P) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP_ns
  let Wr : ℝ × ℝ × H_Z → EuclideanSpace ℝ (Fin (r + 2)) :=
    fun p ↦ olsJointProj e r (packJointHilbert p)
  have hWr_meas : Measurable Wr :=
    (olsJointProj e r).continuous.measurable.comp measurable_packJointHilbert
  let S_Ur : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := S_r.submatrix Fin.succ Fin.succ
  have hSUr_pd : S_Ur.PosDef := posDef_submatrix_succ hSr_pd
  let c_r : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (fun l ↦ S_r 0 l.succ)
  let β_r : EuclideanSpace ℝ (Fin (r + 1)) := olsRegSlope S_r
  have hσ_r_pos : 0 < Real.sqrt (olsRegResidVar S_r) :=
    Real.sqrt_pos.2 (schur_residual_var_pos hSr_pd)
  let S_Zr : Matrix (Fin r) (Fin r) ℝ := S_Ur.submatrix Fin.succ Fin.succ
  have hSZr_pd : S_Zr.PosDef := posDef_submatrix_succ hSUr_pd
  let d_r : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ S_Ur 0 j.succ)
  let γ_r : EuclideanSpace ℝ (Fin r) := olsRegSlope S_Ur
  let τ_sq : ℝ := olsRegResidVar S_Ur
  have hτ_pos : 0 < τ_sq := schur_residual_var_pos hSUr_pd
  let u_X : EuclideanSpace ℝ (Fin (r + 2)) :=
    WithLp.toLp 2 (fun u ↦ Fin.cases 1 (fun l ↦ -β_r l) u)
  let c0_X : ℝ := -m_r 0 + ∑ l : Fin (r + 1), β_r l * m_r l.succ
  let u_Y : EuclideanSpace ℝ (Fin (r + 2)) :=
    WithLp.toLp 2 (fun u ↦ Fin.cases 0 (fun l ↦ Fin.cases 1 (fun j ↦ -γ_r j) l) u)
  let c0_Y : ℝ := -m_r (0 : Fin (r + 1)).succ + ∑ j : Fin r, γ_r j * m_r j.succ.succ
  let R_X : ℝ × ℝ × H_Z → ℝ := fun p ↦ ⟪u_X, Wr p⟫_ℝ + c0_X
  let R_Y : ℝ × ℝ × H_Z → ℝ := fun p ↦ ⟪u_Y, Wr p⟫_ℝ + c0_Y
  have hRX_meas : Measurable R_X :=
    ((continuous_const.inner continuous_id).add continuous_const).measurable.comp hWr_meas
  have hRY_meas : Measurable R_Y :=
    ((continuous_const.inner continuous_id).add continuous_const).measurable.comp hWr_meas
  have hSUr_β : S_Ur *ᵥ β_r.ofLp = c_r.ofLp := by
    change S_Ur *ᵥ (S_Ur⁻¹ *ᵥ c_r.ofLp) = c_r.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSUr_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hSZr_γ : S_Zr *ᵥ γ_r.ofLp = d_r.ofLp := by
    change S_Zr *ᵥ (S_Zr⁻¹ *ᵥ d_r.ofLp) = d_r.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSZr_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hSr_uX : ∀ l : Fin (r + 1), (S_r *ᵥ u_X.ofLp) l.succ = 0 := fun l ↦ by
    have hSr_symm : S_rᵀ = S_r := hSr_pd.isHermitian
    have hsym0 : S_r l.succ 0 = c_r l := by
      have := congrArg (fun A : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ ↦ A l.succ 0) hSr_symm
      simpa [Matrix.transpose_apply, c_r] using this.symm
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [u_X, Fin.cases_zero, Fin.cases_succ, mul_one, mul_neg,
      Finset.sum_neg_distrib, hsym0]
    have h1 : ∑ l' : Fin (r + 1), S_r l.succ l'.succ * β_r l' = (S_Ur *ᵥ β_r.ofLp) l := rfl
    rw [h1, hSUr_β, add_neg_cancel]
  have hSr_uY_succ : ∀ j : Fin r, (S_r *ᵥ u_Y.ofLp) j.succ.succ = 0 := fun j ↦ by
    have hSUr_symm : S_Urᵀ = S_Ur := hSUr_pd.isHermitian
    have hsym0 : S_Ur j.succ 0 = d_r j := by
      have := congrArg (fun A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ↦ A j.succ 0) hSUr_symm
      simpa [Matrix.transpose_apply, d_r] using this.symm
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [u_Y, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
      mul_one, mul_neg, Finset.sum_neg_distrib]
    change S_Ur j.succ 0 + -((S_Zr *ᵥ γ_r.ofLp) j) = 0
    rw [hsym0, hSZr_γ, add_neg_cancel]
  have hSr_uY_one : (S_r *ᵥ u_Y.ofLp) (0 : Fin (r + 1)).succ = τ_sq := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [u_Y, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
      mul_one, mul_neg, Finset.sum_neg_distrib]
    dsimp only [τ_sq, olsRegResidVar]
    rw [sub_eq_add_neg]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, S_Ur,
      Matrix.submatrix_apply, γ_r]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let Z_head_r : ℝ × ℝ × H_Z → Fin r → ℝ := fun p j ↦ ⟪e j, p.2.2⟫_ℝ
  have hZhr_meas : Measurable Z_head_r :=
    Measurable.of_eval fun j ↦
      (continuous_const.inner (continuous_snd.comp continuous_snd)).measurable
  have hWr_coords : ∀ p, Wr p 0 = p.1 ∧ Wr p (0 : Fin (r + 1)).succ = p.2.1 ∧
      ∀ j : Fin r, Wr p j.succ.succ = ⟪e j, p.2.2⟫_ℝ := fun p ↦ by
    have hpk := olsJointProj_packJointHilbert e r p
    refine ⟨congrArg Prod.fst hpk, ?_, fun j ↦ ?_⟩
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ v 0) (congrArg Prod.snd hpk)
      simpa [olsPackCovariates] using h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ v j.succ)
        (congrArg Prod.snd hpk)
      simpa [olsPackCovariates] using h
  have hind_RX_Ur : IndepFun R_X (olsPackCovariates e r) P := by
    let L_Ur : Matrix (Fin (r + 1)) (Fin (r + 2)) ℝ :=
      Matrix.of (fun l u ↦ if u = l.succ then 1 else 0)
    have horth : L_Ur *ᵥ (S_r *ᵥ u_X.ofLp) = 0 := by
      ext l
      change ∑ u, L_Ur l u * (S_r *ᵥ u_X.ofLp) u = 0
      simp [L_Ur, hSr_uX l]
    have hind_mv := indepFun_linear_scalar_vec_multivariateGaussian m_r hSr_pd.posSemidef
      u_X c0_X L_Ur horth
    rw [← hWr_law] at hind_mv
    have hpull := indepFun_pullback_map hWr_meas
      ((continuous_const.inner continuous_id).add continuous_const).measurable
      L_Ur.toEuclideanLin.toContinuousLinearMap.continuous.measurable hind_mv
    have hL_eq : (fun p ↦ L_Ur.toEuclideanLin (Wr p)) = olsPackCovariates e r := by
      ext p l
      rw [toEuclideanLin_apply_coord]
      simp only [L_Ur, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ v l)
        (congrArg Prod.snd (olsJointProj_packJointHilbert e r p)))
    simpa [Function.comp_def, hL_eq] using hpull
  have hind_RY_Zhr : IndepFun R_Y Z_head_r P := by
    let L_Zr : Matrix (Fin r) (Fin (r + 2)) ℝ :=
      Matrix.of (fun j u ↦ if u = j.succ.succ then 1 else 0)
    have horth : L_Zr *ᵥ (S_r *ᵥ u_Y.ofLp) = 0 := by
      ext j
      change ∑ u, L_Zr j u * (S_r *ᵥ u_Y.ofLp) u = 0
      simp [L_Zr, hSr_uY_succ j]
    have hind_mv := indepFun_linear_scalar_vec_multivariateGaussian m_r hSr_pd.posSemidef
      u_Y c0_Y L_Zr horth
    rw [← hWr_law] at hind_mv
    have hpull := indepFun_pullback_map hWr_meas
      ((continuous_const.inner continuous_id).add continuous_const).measurable
      L_Zr.toEuclideanLin.toContinuousLinearMap.continuous.measurable hind_mv
    have hL_eq : (fun p ↦ (L_Zr.toEuclideanLin (Wr p)).ofLp) = Z_head_r := by
      ext p j
      change (L_Zr.toEuclideanLin (Wr p)) j = ⟪e j, p.2.2⟫_ℝ
      rw [toEuclideanLin_apply_coord]
      simp [L_Zr, (hWr_coords p).2.2 j]
    rw [← hL_eq]
    exact hpull.comp measurable_id (PiLp.continuous_ofLp 2 _).measurable
  have hind_RX_Zhr : IndepFun R_X Z_head_r P := by
    have hprojZ : Z_head_r =
        (fun u : EuclideanSpace ℝ (Fin (r + 1)) ↦ fun j : Fin r ↦ u j.succ) ∘
          olsPackCovariates e r := by
      ext p j; simp [Z_head_r, olsPackCovariates]
    rw [hprojZ]
    exact hind_RX_Ur.comp measurable_id
      (Measurable.of_eval fun j ↦
        ((continuous_apply j.succ).comp (PiLp.continuous_ofLp 2 _)).measurable)
  have hRX_formula : ∀ p, R_X p = p.1 - β_r 0 * p.2.1 -
      ∑ j : Fin r, β_r j.succ * Z_head_r p j + c0_X := fun p ↦ by
    dsimp only [R_X]
    rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [u_X, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply,
      conj_trivial, mul_one, mul_neg, Finset.sum_neg_distrib, (hWr_coords p).1,
      (hWr_coords p).2.1]
    have h1 : ∑ j : Fin r, Wr p j.succ.succ * β_r j.succ =
        ∑ j : Fin r, β_r j.succ * Z_head_r p j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hWr_coords p).2.2 j, mul_comm]
    rw [h1]; ring
  have hRY_formula : ∀ p, R_Y p = p.2.1 - ∑ j : Fin r, γ_r j * Z_head_r p j + c0_Y := fun p ↦ by
    dsimp only [R_Y]
    rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [u_Y, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply,
      conj_trivial, mul_zero, zero_add, mul_one, mul_neg, Finset.sum_neg_distrib,
      (hWr_coords p).2.1]
    have h1 : ∑ j : Fin r, Wr p j.succ.succ * γ_r j = ∑ j : Fin r, γ_r j * Z_head_r p j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hWr_coords p).2.2 j, mul_comm]
    rw [h1]; ring
  have htail_all_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ fun m : ℕ ↦ ⟪e (r + m), p.2.2⟫_ℝ) :=
    Measurable.of_eval fun m ↦
      (continuous_const.inner (continuous_snd.comp continuous_snd)).measurable
  have hCI_RX_tail : CondIndepRV P R_X (fun p (m : ℕ) ↦ ⟪e (r + m), p.2.2⟫_ℝ) Z_head_r := by
    have h1 := condIndepRV_prod_self_comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) htail_all_m hZhr_meas hCI_r
      (φX := fun q : (ℝ × ℝ) × (Fin r → ℝ) ↦
        q.1.1 - β_r 0 * q.1.2 - ∑ j : Fin r, β_r j.succ * q.2 j + c0_X)
      (φY := fun q : (ℕ → ℝ) × (Fin r → ℝ) ↦ q.1)
      (by fun_prop) measurable_fst (MeasurableEquiv.refl _)
    convert h1 using 1
    · exact funext hRX_formula
    · rfl
  have hCI_RY_tail : CondIndepRV P R_Y (fun p (m : ℕ) ↦ ⟪e (r + m), p.2.2⟫_ℝ) Z_head_r := by
    have h1 := condIndepRV_prod_self_comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) htail_all_m hZhr_meas hCI_r
      (φX := fun q : (ℝ × ℝ) × (Fin r → ℝ) ↦ q.1.2 - ∑ j : Fin r, γ_r j * q.2 j + c0_Y)
      (φY := fun q : (ℕ → ℝ) × (Fin r → ℝ) ↦ q.1)
      (by fun_prop) measurable_fst (MeasurableEquiv.refl _)
    convert h1 using 1
    · exact funext hRY_formula
    · rfl
  have hind_RX_tail : ∀ m : ℕ, IndepFun R_X (fun p ↦ ⟪e (r + m), p.2.2⟫_ℝ) P := fun m ↦ by
    have htail_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ ⟪e (r + m), p.2.2⟫_ℝ) :=
      (continuous_const.inner (continuous_snd.comp continuous_snd)).measurable
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun
      htail_m hZhr_meas hRX_meas ((hCI_RX_tail.comp_right (measurable_pi_apply m)).symm)
      hind_RX_Zhr
    rw [indepFun_iff_map_prod_eq_prod_map_map hRX_meas.aemeasurable htail_m.aemeasurable]
    have h1 := congrArg (fun μ ↦ μ.map ((Prod.map id Prod.fst) ∘ Prod.swap)) hprod
    rw [Measure.map_map ((measurable_id.prodMap measurable_fst).comp measurable_swap)
      ((htail_m.prodMk hZhr_meas).prodMk hRX_meas),
      ← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_swap,
      Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_id, Measure.map_map measurable_fst (htail_m.prodMk hZhr_meas)] at h1
    simpa [Function.comp_def] using h1
  let reconZ : (ℕ → ℝ) × (Fin r → ℝ) → H_Z :=
    fun q ↦ basisHeadIncl e r (WithLp.toLp 2 q.2) + basisTailShiftIncl e r (seqToHilbert e q.1)
  have hreconZ_m : Measurable reconZ :=
    ((basisHeadIncl e r).continuous.measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd)).add
      ((basisTailShiftIncl e r).continuous.measurable.comp
        ((measurable_seqToHilbert e).comp measurable_fst))
  have hreconZ_eq : ∀ p : ℝ × ℝ × H_Z,
      reconZ (fun m ↦ ⟪e (r + m), p.2.2⟫_ℝ, Z_head_r p) = p.2.2 := fun p ↦ by
    dsimp only [reconZ]
    have hcomm : (fun m : ℕ ↦ ⟪e (r + m), p.2.2⟫_ℝ) = fun m ↦ ⟪p.2.2, e (r + m)⟫_ℝ := by
      ext m; exact real_inner_comm _ _
    have hhead : WithLp.toLp 2 (Z_head_r p) = basisHeadProj e r p.2.2 := by
      ext j
      change ⟪e j, p.2.2⟫_ℝ = (basisHeadProj e r p.2.2).ofLp j
      rw [basisHeadProj_apply_ofLp, real_inner_comm]
    rw [hcomm, seqToHilbert_inner_tail e r p.2.2, hhead]
    exact basisHeadIncl_add_basisTailShiftIncl_eq e r p.2.2
  have hind_RY_Z : IndepFun R_Y (fun p ↦ p.2.2) P := by
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun
      htail_all_m hZhr_meas hRY_meas hCI_RY_tail.symm hind_RY_Zhr
    rw [indepFun_iff_map_prod_eq_prod_map_map hRY_meas.aemeasurable measurable_proj3.aemeasurable]
    have h1 := congrArg (fun μ ↦ μ.map (Prod.map id reconZ ∘ Prod.swap)) hprod
    rw [Measure.map_map ((measurable_id.prodMap hreconZ_m).comp measurable_swap)
      ((htail_all_m.prodMk hZhr_meas).prodMk hRY_meas),
      ← Measure.map_map (measurable_id.prodMap hreconZ_m) measurable_swap,
      Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id hreconZ_m,
      Measure.map_id, Measure.map_map hreconZ_m (htail_all_m.prodMk hZhr_meas)] at h1
    have hfn1 : ((Prod.map id reconZ ∘ Prod.swap) ∘ fun p : ℝ × ℝ × H_Z ↦
        (((fun m ↦ ⟪e (r + m), p.2.2⟫_ℝ), Z_head_r p), R_Y p)) =
        fun p ↦ (R_Y p, p.2.2) :=
      funext fun p ↦ Prod.ext rfl (hreconZ_eq p)
    have hfn2 : (reconZ ∘ fun p : ℝ × ℝ × H_Z ↦ ((fun m ↦ ⟪e (r + m), p.2.2⟫_ℝ), Z_head_r p)) =
        fun p ↦ p.2.2 := funext hreconZ_eq
    rwa [hfn1, hfn2] at h1
  refine ⟨u_X, u_Y, c0_X, c0_Y, rfl, fun _ ↦ rfl, rfl, rfl,
    hσ_r_pos, hτ_pos, hSr_uY_one, hind_RX_Ur, hind_RX_Zhr, hind_RX_tail, hind_RY_Z, ?_⟩
  constructor
  · intro hβ0
    have hRX_Z : ∀ p, R_X p = p.1 - ∑ j : Fin r, β_r j.succ * ⟪e j, p.2.2⟫_ℝ + c0_X :=
      fun p ↦ by rw [hRX_formula p, hβ0, zero_mul, sub_zero]
    have hswap_xy : CondIndepRV P (fun p (m : ℕ) ↦ ⟪e (r + m), p.2.2⟫_ℝ)
        (fun p ↦ (p.2.1, p.1)) Z_head_r :=
      (hCI_r.comp_left (φ := Prod.swap) measurable_swap).symm
    have hwu := (hswap_xy.weak_union htail_all_m
      (measurable_fst.comp measurable_snd) measurable_fst hZhr_meas).symm
    have hCI_RX_ZY : CondIndepRV P R_X (fun p (m : ℕ) ↦ ⟪e (r + m), p.2.2⟫_ℝ)
        (fun p ↦ (Z_head_r p, p.2.1)) := by
      have h1 := condIndepRV_prod_self_comp measurable_fst htail_all_m
        (hZhr_meas.prodMk (measurable_fst.comp measurable_snd)) hwu
        (φX := fun q : ℝ × ((Fin r → ℝ) × ℝ) ↦
          q.1 - ∑ j : Fin r, β_r j.succ * q.2.1 j + c0_X)
        (φY := fun q : (ℕ → ℝ) × ((Fin r → ℝ) × ℝ) ↦ q.1)
        (by fun_prop) measurable_fst (MeasurableEquiv.refl _)
      convert h1 using 1
      · exact funext hRX_Z
      · rfl
    have hind_RX_ZYh : IndepFun R_X (fun p ↦ (Z_head_r p, p.2.1)) P := by
      have hfn : (fun p ↦ (Z_head_r p, p.2.1)) =
          (fun u : EuclideanSpace ℝ (Fin (r + 1)) ↦ (fun j : Fin r ↦ u j.succ, u 0)) ∘
            olsPackCovariates e r := by
        ext p : 1
        refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp [Z_head_r, olsPackCovariates]
      rw [hfn]
      exact hind_RX_Ur.comp measurable_id
        ((Measurable.of_eval fun j ↦
          ((continuous_apply j.succ).comp (PiLp.continuous_ofLp 2 _)).measurable).prodMk
          (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable))
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun htail_all_m
      (hZhr_meas.prodMk (measurable_fst.comp measurable_snd)) hRX_meas hCI_RX_ZY.symm hind_RX_ZYh
    let reconYZ : (ℕ → ℝ) × ((Fin r → ℝ) × ℝ) → ℝ × H_Z :=
      fun q ↦ (q.2.2, reconZ (q.1, q.2.1))
    have hreconYZ_m : Measurable reconYZ :=
      (measurable_snd.comp measurable_snd).prodMk
        (hreconZ_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hreconYZ_eq : ∀ p : ℝ × ℝ × H_Z,
        reconYZ (fun m ↦ ⟪e (r + m), p.2.2⟫_ℝ, (Z_head_r p, p.2.1)) = (p.2.1, p.2.2) :=
      fun p ↦ Prod.ext rfl (hreconZ_eq p)
    have hYZ_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ (p.2.1, p.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_proj3
    have hprod_YZ : P.map (fun p ↦ ((p.2.1, p.2.2), R_X p)) =
        (P.map fun p ↦ (p.2.1, p.2.2)).prod (P.map R_X) := by
      have h1 := congrArg (fun μ ↦ μ.map (Prod.map reconYZ id)) hprod
      rw [Measure.map_map (hreconYZ_m.prodMap measurable_id)
        ((htail_all_m.prodMk (hZhr_meas.prodMk (measurable_fst.comp measurable_snd))).prodMk
          hRX_meas),
        ← Measure.map_prod_map _ _ hreconYZ_m measurable_id, Measure.map_id,
        Measure.map_map hreconYZ_m
          (htail_all_m.prodMk (hZhr_meas.prodMk (measurable_fst.comp measurable_snd)))] at h1
      have hfn1 : (Prod.map reconYZ id ∘ fun a : ℝ × ℝ × H_Z ↦
          (((fun m ↦ ⟪e (r + m), a.2.2⟫_ℝ), (Z_head_r a, (Prod.fst ∘ Prod.snd) a)), R_X a)) =
          fun p ↦ ((p.2.1, p.2.2), R_X p) :=
        funext fun p ↦ Prod.ext (hreconYZ_eq p) rfl
      have hfn2 : (reconYZ ∘ fun a : ℝ × ℝ × H_Z ↦
          ((fun m ↦ ⟪e (r + m), a.2.2⟫_ℝ), (Z_head_r a, (Prod.fst ∘ Prod.snd) a))) =
          fun p ↦ (p.2.1, p.2.2) := funext hreconYZ_eq
      rwa [hfn1, hfn2] at h1
    have : IsProbabilityMeasure (P.map fun p ↦ (p.2.1, p.2.2)) :=
      (Measure.isProbabilityMeasure_map_iff hYZ_m.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (P.map R_X) :=
      (Measure.isProbabilityMeasure_map_iff hRX_meas.aemeasurable).2 inferInstance
    have hci_prod := (condIndepRV_fst_snd_given_fst
      (P.map fun p ↦ (p.2.1, p.2.2)) (P.map R_X) measurable_fst measurable_snd).symm
    let addBack : ((ℝ × H_Z) × ℝ) → ℝ × ℝ × H_Z :=
      fun q ↦ (q.2 + ∑ j : Fin r, β_r j.succ * ⟪e j, q.1.2⟫_ℝ - c0_X, q.1.1, q.1.2)
    have hadd_x_m : Measurable (fun q : (ℝ × H_Z) × ℝ ↦
        q.2 + ∑ j : Fin r, β_r j.succ * ⟪e j, q.1.2⟫_ℝ - c0_X) :=
      (measurable_snd.add (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((continuous_const.inner
          (continuous_snd.comp continuous_fst)).measurable))).sub measurable_const
    have hadd_m : Measurable addBack :=
      hadd_x_m.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))
    have hci_add := condIndepRV_prod_self_comp measurable_snd
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) hci_prod
      (φX := fun q : ℝ × H_Z ↦ q.1 + ∑ j : Fin r, β_r j.succ * ⟪e j, q.2⟫_ℝ - c0_X)
      (φY := fun q : ℝ × H_Z ↦ q.1)
      ((measurable_fst.add (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (continuous_const.inner continuous_snd).measurable)).sub
        measurable_const)
      measurable_fst (MeasurableEquiv.refl H_Z)
    have hci_law := (isCondIndepLaw_map_iff hadd_x_m
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).2 hci_add
    have hrec_P : ((P.map fun p ↦ (p.2.1, p.2.2)).prod (P.map R_X)).map addBack = P := by
      rw [← hprod_YZ, Measure.map_map hadd_m (hYZ_m.prodMk hRX_meas)]
      have hid : (addBack ∘ fun p : ℝ × ℝ × H_Z ↦ ((p.2.1, p.2.2), R_X p)) = id := by
        ext ⟨x, y, z⟩ : 1
        refine Prod.ext ?_ rfl
        dsimp only [addBack, Function.comp_apply, id_eq]
        rw [hRX_Z (x, y, z)]; ring
      rw [hid, Measure.map_id]
    rwa [← hrec_P]
  · intro hCI_P
    have hci_rv : CondIndepRV P (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) :=
      (isCondIndepLaw_iff P).1 hCI_P
    have hCI_X_RY : CondIndepRV P (fun p ↦ p.1) R_Y (fun p ↦ p.2.2) := by
      have h1 := condIndepRV_prod_self_comp measurable_fst
        (measurable_fst.comp measurable_snd) measurable_proj3 hci_rv
        (φX := fun q : ℝ × H_Z ↦ q.1)
        (φY := fun q : ℝ × H_Z ↦ q.1 - ∑ j : Fin r, γ_r j * ⟪e j, q.2⟫_ℝ + c0_Y)
        measurable_fst
        ((measurable_fst.sub (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (continuous_const.inner continuous_snd).measurable)).add
          measurable_const)
        (MeasurableEquiv.refl H_Z)
      convert h1 using 1
      · exact funext hRY_formula
      · rfl
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun
      measurable_fst measurable_proj3 hRY_meas hCI_X_RY hind_RY_Z
    have hind_X_RY : IndepFun (fun p : ℝ × ℝ × H_Z ↦ p.1) R_Y P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hRY_meas.aemeasurable]
      have h1 := congrArg (fun μ ↦ μ.map (Prod.map Prod.fst id)) hprod
      rw [Measure.map_map (measurable_fst.prodMap measurable_id)
        ((measurable_fst.prodMk measurable_proj3).prodMk hRY_meas),
        ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.map_map measurable_fst (measurable_fst.prodMk measurable_proj3)] at h1
      exact h1
    have hW_lp : MemLp Wr 2 P :=
      (memLp_map_measure_iff aestronglyMeasurable_id hWr_meas.aemeasurable).1
        (by rw [hWr_law]; exact IsGaussian.memLp_two_id)
    have hX_lp : MemLp (fun p : ℝ × ℝ × H_Z ↦ p.1) 2 P := by
      have hfn : (fun p : ℝ × ℝ × H_Z ↦ p.1) = fun p ↦ (EuclideanSpace.proj 0) (Wr p) :=
        funext fun p ↦ (hWr_coords p).1.symm
      rw [hfn]
      exact (EuclideanSpace.proj (0 : Fin (r + 2)) : _ →L[ℝ] ℝ).comp_memLp' hW_lp
    have hRY_lp : MemLp R_Y 2 P := ((innerSL ℝ u_Y).comp_memLp' hW_lp).add (memLp_const c0_Y)
    have hcov0 : cov[fun p : ℝ × ℝ × H_Z ↦ p.1, R_Y; P] = 0 :=
      hind_X_RY.covariance_eq_zero hX_lp hRY_lp
    let e0_r : EuclideanSpace ℝ (Fin (r + 2)) :=
      WithLp.toLp 2 (fun u ↦ if u = 0 then (1 : ℝ) else 0)
    have hX_eq_lin : (fun p : ℝ × ℝ × H_Z ↦ p.1) = fun p ↦ ⟪e0_r, Wr p⟫_ℝ + 0 := by
      ext p; simp [e0_r, PiLp.inner_apply, (hWr_coords p).1]
    rw [hX_eq_lin] at hcov0
    have hcov_val := cov_linear_forms_multivariateGaussian hWr_meas hSr_pd.posSemidef
      hWr_law e0_r u_Y 0 c0_Y
    dsimp only [R_Y] at hcov0
    rw [hcov_val] at hcov0
    have hval : e0_r.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp) = β_r 0 * τ_sq := by
      have h0 : e0_r.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp) = (S_r *ᵥ u_Y.ofLp) 0 := by
        simp [e0_r, dotProduct]
      rw [h0]
      have huX_uY : u_X.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp) = 0 := by
        have hSr_symm : S_rᵀ = S_r := hSr_pd.isHermitian
        have hsym : u_X.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp) = u_Y.ofLp ⬝ᵥ (S_r *ᵥ u_X.ofLp) := by
          calc u_X.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp)
              = (S_rᵀ *ᵥ u_X.ofLp) ⬝ᵥ u_Y.ofLp := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
                    Finset.sum_mul]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            _ = u_Y.ofLp ⬝ᵥ (S_r *ᵥ u_X.ofLp) := by rw [hSr_symm, dotProduct_comm]
        rw [hsym, dotProduct, Fin.sum_univ_succ]
        have huY0 : u_Y.ofLp 0 = 0 := rfl
        rw [huY0, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hSr_uX l, mul_zero]
      have hexp : u_X.ofLp ⬝ᵥ (S_r *ᵥ u_Y.ofLp) = (S_r *ᵥ u_Y.ofLp) 0 - β_r 0 * τ_sq := by
        rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have huX0 : u_X.ofLp 0 = 1 := rfl
        have huX1 : u_X.ofLp (0 : Fin (r + 1)).succ = -β_r 0 := rfl
        have huX2 : ∀ j : Fin r, u_X.ofLp j.succ.succ = -β_r j.succ := fun _ ↦ rfl
        rw [huX0, one_mul, huX1, hSr_uY_one]
        have hsum0 : ∑ j : Fin r, u_X.ofLp j.succ.succ * (S_r *ᵥ u_Y.ofLp) j.succ.succ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hSr_uY_succ j, mul_zero]
        rw [hsum0, add_zero]
        ring
      linarith
    rw [hval] at hcov0
    exact (mul_eq_zero.mp hcov0).resolve_right hτ_pos.ne'

private lemma sum_castLE_zero_pad {n m : ℕ} (hnm : n ≤ m)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ∑ v : Fin m, (if hv : (v : ℕ) < n then a ⟨v, hv⟩ else 0) * b v =
      ∑ u : Fin n, a u * b (Fin.castLE hnm u) := by
  symm
  refine Finset.sum_bij_ne_zero (fun (u : Fin n) _ _ ↦ Fin.castLE hnm u)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ _ u₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun v _ hv ↦ ?_)
    (fun u _ _ ↦ ?_)
  · by_cases hlt : (v : ℕ) < n
    · refine ⟨⟨v, hlt⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
      simpa [hlt] using hv
    · simp [hlt] at hv
  · have hlt : ((Fin.castLE hnm u : Fin m) : ℕ) < n := u.isLt
    simp only [hlt, ↓reduceDIte]
    have heq_u : (⟨(Fin.castLE hnm u : ℕ), hlt⟩ : Fin n) = u := Fin.ext rfl
    rw [heq_u]

private lemma exists_olsLinearModel_of_mem_sparseBasisGaussianClass {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {P : Measure (ℝ × ℝ × H_Z)}
    (hP : P ∈ sparseBasisGaussianClass e) :
    ∃ (r : ℕ) (θ σ invTauSq : ℝ),
      0 < σ ∧ 0 < invTauSq ∧
      (θ = 0 ↔ IsCondIndepLaw P) ∧
      ∀ k : ℕ, r ≤ k →
        ∃ (μ_U : EuclideanSpace ℝ (Fin (k + 1)))
          (S_U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
          (μ₀ : ℝ) (β : EuclideanSpace ℝ (Fin (k + 1))),
          S_U.PosDef ∧
          β 0 = θ ∧
          ((S_U⁻¹) 0 0) = invTauSq ∧
          P.map (fun p ↦ (p.1, olsPackCovariates e k p)) =
            olsLinearModelObsLaw μ_U S_U μ₀ β σ := by
  rcases (mem_sparseBasisGaussianClass e).1 hP with ⟨hP_ns, r, hCI_r⟩
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP_ns
  let W : ∀ k : ℕ, (ℝ × ℝ × H_Z) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun k p ↦ olsJointProj e k (packJointHilbert p)
  have hW_meas : ∀ k, Measurable (W k) := fun k ↦
    (olsJointProj e k).continuous.measurable.comp measurable_packJointHilbert
  choose m_seq S_seq hS_pd hW_law using exists_posDef_olsJointProj_law e hP_ns
  obtain ⟨u_X, u_Y, c0_X, c0_Y, huX0, huX_succ, huY0, huY1, hσ_r_pos, hτ_pos, hSr_uY_one,
    hind_RX_Ur, hind_RX_Zhr, hind_RX_tail, hind_RY_Z, hθ_iff⟩ :=
    olsSparseCutoff_residuals_and_iff e hP_ns r hCI_r (m_seq r) (hS_pd r) (hW_law r)
  let β_r : EuclideanSpace ℝ (Fin (r + 1)) := olsRegSlope (S_seq r)
  let σ_r : ℝ := Real.sqrt (olsRegResidVar (S_seq r))
  let τ_sq : ℝ := olsRegResidVar ((S_seq r).submatrix Fin.succ Fin.succ)
  let R_X : ℝ × ℝ × H_Z → ℝ := fun p ↦ ⟪u_X, W r p⟫_ℝ + c0_X
  let R_Y : ℝ × ℝ × H_Z → ℝ := fun p ↦ ⟪u_Y, W r p⟫_ℝ + c0_Y
  refine ⟨r, β_r 0, σ_r, τ_sq⁻¹, hσ_r_pos, inv_pos.2 hτ_pos, hθ_iff, fun k hrk ↦ ?_⟩
  have hSk_pd : (S_seq k).PosDef := hS_pd k
  let μ_Uk : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun l ↦ (m_seq k) l.succ)
  let S_Uk : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (S_seq k).submatrix Fin.succ Fin.succ
  have hSUk_pd : S_Uk.PosDef := posDef_submatrix_succ hSk_pd
  let c_k : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun l ↦ (S_seq k) 0 l.succ)
  let β_k : EuclideanSpace ℝ (Fin (k + 1)) := ((S_Uk)⁻¹).toEuclideanLin c_k
  let σ_k : ℝ := Real.sqrt ((S_seq k) 0 0 - ⟪c_k, β_k⟫_ℝ)
  let μ0_k : ℝ := (m_seq k) 0 - ⟪β_k, μ_Uk⟫_ℝ
  have hrk2 : r + 2 ≤ k + 2 := by omega
  have hrk1 : r + 1 ≤ k + 1 := by omega
  let emb : Fin (r + 2) → Fin (k + 2) := Fin.castLE hrk2
  have hWr_eq_Wk : ∀ p (u : Fin (r + 2)), W r p u = W k p (emb u) := fun p u ↦ by
    dsimp only [W]
    rw [olsJointProj_apply, olsJointProj_apply]
    congr 1
    refine Fin.cases rfl (fun l ↦ Fin.cases rfl (fun _ ↦ rfl) l) u
  have hWk_lp : MemLp (W k) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hW_meas k).aemeasurable).1
      (by rw [hW_law k]; exact IsGaussian.memLp_two_id)
  have hSr_eq_Sk : ∀ u₁ u₂ : Fin (r + 2),
      (S_seq r) u₁ u₂ = (S_seq k) (emb u₁) (emb u₂) := fun u₁ u₂ ↦ by
    have h1 : (S_seq r) u₁ u₂ = cov[fun p ↦ W r p u₁, fun p ↦ W r p u₂; P] := by
      rw [← covariance_eval_multivariateGaussian (μ := m_seq r) (hS_pd r).posSemidef u₁ u₂,
        ← hW_law r, covariance_map (by fun_prop) (by fun_prop) (hW_meas r).aemeasurable]
      rfl
    have h2 : (S_seq k) (emb u₁) (emb u₂) =
        cov[fun p ↦ W k p (emb u₁), fun p ↦ W k p (emb u₂); P] := by
      rw [← covariance_eval_multivariateGaussian (μ := m_seq k) hSk_pd.posSemidef (emb u₁) (emb u₂),
        ← hW_law k, covariance_map (by fun_prop) (by fun_prop) (hW_meas k).aemeasurable]
      rfl
    rw [h1, h2]
    congr 1 <;> ext p <;> exact hWr_eq_Wk p _
  let u_Xk : EuclideanSpace ℝ (Fin (k + 2)) :=
    WithLp.toLp 2 (fun v ↦ if hv : (v : ℕ) < r + 2 then u_X ⟨v, hv⟩ else 0)
  let u_Yk : EuclideanSpace ℝ (Fin (k + 2)) :=
    WithLp.toLp 2 (fun v ↦ if hv : (v : ℕ) < r + 2 then u_Y ⟨v, hv⟩ else 0)
  have hRX_eq_k : R_X = fun p ↦ ⟪u_Xk, W k p⟫_ℝ + c0_X := by
    ext p; dsimp only [R_X]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u_Xk]
    have h1 : ∑ v : Fin (k + 2),
        W k p v * (if hv : (v : ℕ) < r + 2 then u_X ⟨v, hv⟩ else 0) =
        ∑ v : Fin (k + 2),
          (if hv : (v : ℕ) < r + 2 then u_X ⟨v, hv⟩ else 0) * W k p v :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, sum_castLE_zero_pad hrk2 u_X.ofLp (W k p).ofLp]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hWr_eq_Wk p u, mul_comm]
  have hRY_eq_k : R_Y = fun p ↦ ⟪u_Yk, W k p⟫_ℝ + c0_Y := by
    ext p; dsimp only [R_Y]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u_Yk]
    have h1 : ∑ v : Fin (k + 2),
        W k p v * (if hv : (v : ℕ) < r + 2 then u_Y ⟨v, hv⟩ else 0) =
        ∑ v : Fin (k + 2),
          (if hv : (v : ℕ) < r + 2 then u_Y ⟨v, hv⟩ else 0) * W k p v :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, sum_castLE_zero_pad hrk2 u_Y.ofLp (W k p).ofLp]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hWr_eq_Wk p u, mul_comm]
  have hSk_uXk : ∀ l : Fin (k + 1), ((S_seq k) *ᵥ u_Xk.ofLp) l.succ = 0 := fun l ↦ by
    let e_l : EuclideanSpace ℝ (Fin (k + 2)) :=
      WithLp.toLp 2 (fun v ↦ if v = l.succ then (1 : ℝ) else 0)
    have hval : u_Xk.ofLp ⬝ᵥ ((S_seq k) *ᵥ e_l.ofLp) = ((S_seq k) *ᵥ u_Xk.ofLp) l.succ := by
      have hSk_symm : (S_seq k)ᵀ = S_seq k := hSk_pd.isHermitian
      calc u_Xk.ofLp ⬝ᵥ ((S_seq k) *ᵥ e_l.ofLp)
          = e_l.ofLp ⬝ᵥ ((S_seq k)ᵀ *ᵥ u_Xk.ofLp) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((S_seq k) *ᵥ u_Xk.ofLp) l.succ := by rw [hSk_symm]; simp [e_l, dotProduct]
    rw [← hval, ← cov_linear_forms_multivariateGaussian (hW_meas k) hSk_pd.posSemidef (hW_law k)
      u_Xk e_l c0_X 0, ← hRX_eq_k]
    have hel_eq : (fun p ↦ ⟪e_l, W k p⟫_ℝ + 0) = fun p ↦ W k p l.succ := by
      ext p; simp [e_l, PiLp.inner_apply]
    rw [hel_eq]
    have hRX_lp : MemLp R_X 2 P := by
      rw [hRX_eq_k]
      exact ((innerSL ℝ u_Xk).comp_memLp' hWk_lp).add (memLp_const c0_X)
    have hWk_l_lp : MemLp (fun p ↦ W k p l.succ) 2 P :=
      (EuclideanSpace.proj l.succ : _ →L[ℝ] ℝ).comp_memLp' hWk_lp
    refine IndepFun.covariance_eq_zero ?_ hRX_lp hWk_l_lp
    have hpk := fun p (l' : Fin (k + 1)) ↦ congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v l')
      (congrArg Prod.snd (olsJointProj_packJointHilbert e k p))
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · have hY_eq : (fun p ↦ W k p (0 : Fin (k + 1)).succ) =
          (fun u : EuclideanSpace ℝ (Fin (r + 1)) ↦ u 0) ∘ olsPackCovariates e r := by
        ext p
        have h := hpk p 0
        simpa [W, olsPackCovariates] using h
      rw [hY_eq]
      exact hind_RX_Ur.comp measurable_id
        (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
    · have hZj_eq : (fun p ↦ W k p j.succ.succ) = fun p ↦ ⟪e j, p.2.2⟫_ℝ := by
        ext p
        have h := hpk p j.succ
        simpa [W, olsPackCovariates] using h
      rw [hZj_eq]
      by_cases hjr : (j : ℕ) < r
      · have hhead_j : (fun p : ℝ × ℝ × H_Z ↦ ⟪e j, p.2.2⟫_ℝ) =
            (fun z : Fin r → ℝ ↦ z ⟨(j : ℕ), hjr⟩) ∘ (fun p (i : Fin r) ↦ ⟪e i, p.2.2⟫_ℝ) := rfl
        rw [hhead_j]
        exact hind_RX_Zhr.comp measurable_id (measurable_pi_apply (⟨(j : ℕ), hjr⟩ : Fin r))
      · have hidx : (j : ℕ) = r + ((j : ℕ) - r) := by omega
        rw [hidx]
        exact hind_RX_tail ((j : ℕ) - r)
  let β_pad : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (fun l ↦ if hl : (l : ℕ) < r + 1 then β_r ⟨l, hl⟩ else 0)
  have hSUk_βpad : S_Uk *ᵥ β_pad.ofLp = c_k.ofLp := by
    have hSk_symm : (S_seq k)ᵀ = S_seq k := hSk_pd.isHermitian
    ext l
    have h0 := hSk_uXk l
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0
    have hu0 : u_Xk 0 = 1 := by
      have hlt : (0 : ℕ) < r + 2 := by omega
      change (if hv : (0 : ℕ) < r + 2 then u_X ⟨0, hv⟩ else 0) = 1
      simp only [hlt, ↓reduceDIte]
      exact huX0
    have husucc : ∀ l' : Fin (k + 1), u_Xk l'.succ = -β_pad l' := fun l' ↦ by
      by_cases hlt : (l' : ℕ) < r + 1
      · have hlt2 : (l'.succ : ℕ) < r + 2 := by change (l' : ℕ) + 1 < r + 2; omega
        change (if hv : (l'.succ : ℕ) < r + 2 then u_X ⟨l'.succ, hv⟩ else 0) =
          -(if hl : (l' : ℕ) < r + 1 then β_r ⟨l', hl⟩ else 0)
        simp only [hlt2, hlt, ↓reduceDIte]
        exact huX_succ ⟨l', hlt⟩
      · have hlt2 : ¬ ((l'.succ : ℕ) < r + 2) := by change ¬ ((l' : ℕ) + 1 < r + 2); omega
        change (if hv : (l'.succ : ℕ) < r + 2 then u_X ⟨l'.succ, hv⟩ else 0) =
          -(if hl : (l' : ℕ) < r + 1 then β_r ⟨l', hl⟩ else 0)
        simp only [hlt2, hlt, ↓reduceDIte, neg_zero]
    have h1 : (S_seq k) l.succ 0 * u_Xk 0 +
        ∑ l' : Fin (k + 1), (S_seq k) l.succ l'.succ * u_Xk l'.succ = 0 := h0
    simp_rw [hu0, mul_one, husucc, mul_neg, Finset.sum_neg_distrib] at h1
    have hsym0 : (S_seq k) l.succ 0 = c_k l := by
      have := congrArg (fun A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦ A l.succ 0) hSk_symm
      simpa [Matrix.transpose_apply, c_k] using this.symm
    rw [hsym0] at h1
    change c_k l + -((S_Uk *ᵥ β_pad.ofLp) l) = 0 at h1
    linarith
  have hβk_eq : β_k = β_pad := by
    apply WithLp.ofLp_injective
    change S_Uk⁻¹ *ᵥ c_k.ofLp = β_pad.ofLp
    rw [← hSUk_βpad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSUk_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hβk_0 : β_k 0 = β_r 0 := by
    rw [hβk_eq]
    have hlt : (0 : ℕ) < r + 1 := by omega
    simp [β_pad, hlt]
  have hσk_eq : σ_k = σ_r := by
    dsimp only [σ_k, σ_r, olsRegResidVar]
    congr 1
    have h00 : (S_seq k) 0 0 = (S_seq r) 0 0 := (hSr_eq_Sk 0 0).symm
    rw [h00, hβk_eq]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, β_pad]
    rw [sum_castLE_zero_pad hrk1 β_r.ofLp c_k.ofLp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hck : c_k (Fin.castLE hrk1 l) = (S_seq r) 0 l.succ := (hSr_eq_Sk 0 l.succ).symm
    rw [hck]
  have hSk_uYk_Z : ∀ j : Fin k, ((S_seq k) *ᵥ u_Yk.ofLp) j.succ.succ = 0 := fun j ↦ by
    let e_j : EuclideanSpace ℝ (Fin (k + 2)) :=
      WithLp.toLp 2 (fun v ↦ if v = j.succ.succ then (1 : ℝ) else 0)
    have hval : u_Yk.ofLp ⬝ᵥ ((S_seq k) *ᵥ e_j.ofLp) = ((S_seq k) *ᵥ u_Yk.ofLp) j.succ.succ := by
      have hSk_symm : (S_seq k)ᵀ = S_seq k := hSk_pd.isHermitian
      calc u_Yk.ofLp ⬝ᵥ ((S_seq k) *ᵥ e_j.ofLp)
          = e_j.ofLp ⬝ᵥ ((S_seq k)ᵀ *ᵥ u_Yk.ofLp) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ((S_seq k) *ᵥ u_Yk.ofLp) j.succ.succ := by rw [hSk_symm]; simp [e_j, dotProduct]
    rw [← hval, ← cov_linear_forms_multivariateGaussian (hW_meas k) hSk_pd.posSemidef (hW_law k)
      u_Yk e_j c0_Y 0, ← hRY_eq_k]
    have hej_eq : (fun p ↦ ⟪e_j, W k p⟫_ℝ + 0) = fun p ↦ ⟪e j, p.2.2⟫_ℝ := by
      ext p
      have hpk := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v j.succ)
        (congrArg Prod.snd (olsJointProj_packJointHilbert e k p))
      simp only [e_j, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero]
      simpa [W, olsPackCovariates] using hpk
    rw [hej_eq]
    have hRY_lp : MemLp R_Y 2 P := by
      rw [hRY_eq_k]
      exact ((innerSL ℝ u_Yk).comp_memLp' hWk_lp).add (memLp_const c0_Y)
    have hZj_lp : MemLp (fun p : ℝ × ℝ × H_Z ↦ ⟪e j, p.2.2⟫_ℝ) 2 P := by
      rw [← hej_eq]
      exact ((innerSL ℝ e_j).comp_memLp' hWk_lp).add (memLp_const 0)
    have hind_RY_Zj : IndepFun R_Y (fun p : ℝ × ℝ × H_Z ↦ ⟪e j, p.2.2⟫_ℝ) P :=
      hind_RY_Z.comp measurable_id (continuous_const.inner continuous_id).measurable
    exact hind_RY_Zj.covariance_eq_zero hRY_lp hZj_lp
  have hSk_uYk_Y : ((S_seq k) *ᵥ u_Yk.ofLp) (0 : Fin (k + 1)).succ = τ_sq := by
    dsimp only [τ_sq]
    rw [← hSr_uY_one]
    simp only [Matrix.mulVec, dotProduct, u_Yk]
    have h1 : ∑ v : Fin (k + 2),
        (S_seq k) (0 : Fin (k + 1)).succ v *
          (if hv : (v : ℕ) < r + 2 then u_Y ⟨v, hv⟩ else 0) =
        ∑ v : Fin (k + 2),
          (if hv : (v : ℕ) < r + 2 then u_Y ⟨v, hv⟩ else 0) *
            (S_seq k) (0 : Fin (k + 1)).succ v :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, sum_castLE_zero_pad hrk2 u_Y.ofLp (fun v ↦ (S_seq k) (0 : Fin (k + 1)).succ v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hS_eq := hSr_eq_Sk (0 : Fin (r + 1)).succ u
    have hemb1 : emb (0 : Fin (r + 1)).succ = (0 : Fin (k + 1)).succ := Fin.ext rfl
    rw [hemb1] at hS_eq
    rw [← hS_eq, mul_comm]
  let v_pad : Fin (k + 1) → ℝ := fun l ↦ u_Yk l.succ
  have hSUk_vpad : S_Uk *ᵥ v_pad = fun l ↦ if l = 0 then τ_sq else 0 := by
    ext l
    have h0 : u_Yk 0 = 0 := by
      have hlt : (0 : ℕ) < r + 2 := by omega
      change (if hv : (0 : ℕ) < r + 2 then u_Y ⟨0, hv⟩ else 0) = 0
      simp only [hlt, ↓reduceDIte]
      exact huY0
    have hrow : (S_Uk *ᵥ v_pad) l = ((S_seq k) *ᵥ u_Yk.ofLp) l.succ := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      symm
      rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]
      rfl
    rw [hrow]
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · simpa using hSk_uYk_Y
    · rw [ite_eq_right (Fin.succ_ne_zero j)]
      exact hSk_uYk_Z j
  have hSUk_inv_00 : ((S_Uk)⁻¹) 0 0 = τ_sq⁻¹ := by
    let e0_k : Fin (k + 1) → ℝ := fun l ↦ if l = 0 then 1 else 0
    have hscale : S_Uk *ᵥ (τ_sq⁻¹ • v_pad) = e0_k := by
      rw [Matrix.mulVec_smul, hSUk_vpad]
      ext l
      by_cases hl : l = 0
      · subst hl
        simp only [e0_k, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hτ_pos.ne'
      · simp [e0_k, hl]
    have hinv_e0 : S_Uk⁻¹ *ᵥ e0_k = τ_sq⁻¹ • v_pad := by
      rw [← hscale, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSUk_pd.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    have h0 := congrFun hinv_e0 0
    have he0_val : (S_Uk⁻¹ *ᵥ e0_k) 0 = (S_Uk⁻¹) 0 0 := by
      simp [e0_k, Matrix.mulVec, dotProduct]
    have hv0_val : v_pad 0 = 1 := by
      have hlt : (1 : ℕ) < r + 2 := by omega
      change (if hv : (1 : ℕ) < r + 2 then u_Y ⟨1, hv⟩ else 0) = 1
      simp only [hlt, ↓reduceDIte]
      exact huY1
    rw [he0_val, Pi.smul_apply, smul_eq_mul, hv0_val, mul_one] at h0
    exact h0
  refine ⟨μ_Uk, S_Uk, μ0_k, β_k, hSUk_pd, hβk_0, hSUk_inv_00, ?_⟩
  rw [← hσk_eq, ← olsLinearModelObsLaw_eq_map_multivariateGaussian (m_seq k) hSk_pd, ← hW_law k,
    Measure.map_map (by fun_prop) (hW_meas k)]
  congr 1
  ext p : 1
  exact (olsJointProj_packJointHilbert e k p).symm

/-! ## 2. Unconditional Non-Emptiness of Null & Alternative Classes and Equation (11) -/

private lemma ker_covOp_prod_hilbert_eq_bot {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (μ₁ : Measure H₁) [IsGaussian μ₁] (μ₂ : Measure H₂) [IsGaussian μ₂]
    (hk₁ : LinearMap.ker (covOp μ₁ (id : H₁ → H₁)).toLinearMap = ⊥)
    (hk₂ : LinearMap.ker (covOp μ₂ (id : H₂ → H₂)).toLinearMap = ⊥) :
    LinearMap.ker
      (covOp (μ₁.prod μ₂)
        (fun q : H₁ × H₂ ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (H₁ × H₂)))).toLinearMap = ⊥ := by
  have hPG := isGaussian_prod_hilbert μ₁ μ₂
  have h1_lp : MemLp (Prod.fst : H₁ × H₂ → H₁) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
      (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
  have h2_lp : MemLp (Prod.snd : H₁ × H₂ → H₂) 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
  have hk_fst : LinearMap.ker (covOp (μ₁.prod μ₂) Prod.fst).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator h1_lp, Measure.map_fst_prod, measure_univ, one_smul,
      ← Measure.map_id (μ := μ₁),
      ← covOp_eq_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := μ₁))]
    exact hk₁
  have hk_snd : LinearMap.ker (covOp (μ₁.prod μ₂) Prod.snd).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator h2_lp, Measure.map_snd_prod, measure_univ, one_smul,
      ← Measure.map_id (μ := μ₂),
      ← covOp_eq_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := μ₂))]
    exact hk₂
  rw [LinearMap.ker_eq_bot']
  intro w hw
  have hrem := remark1_orthogonal_block_covariance (μ₁.prod μ₂) h1_lp h2_lp
    (covOp (μ₁.prod μ₂) (fun q : H₁ × H₂ ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (H₁ × H₂))))
  have hc12 : crossCovOp (μ₁.prod μ₂) (Prod.fst : H₁ × H₂ → H₁) (Prod.snd : H₁ × H₂ → H₂) = 0 :=
    hPG.2.2.1
  have hb21 : WithLp.sndL 2 ℝ H₁ H₂ ∘L
      covOp (μ₁.prod μ₂) (fun q : H₁ × H₂ ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (H₁ × H₂))) ∘L
      inlL2 = 0 := by
    rw [← ContinuousLinearMap.adjoint_adjoint (_ ∘L _ ∘L _), hrem.2.2.2.2, hc12, map_zero]
  have hCw : covOp (μ₁.prod μ₂)
      (fun q : H₁ × H₂ ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (H₁ × H₂))) w =
      inlL2 (covOp (μ₁.prod μ₂) Prod.fst (WithLp.fstL 2 ℝ H₁ H₂ w)) +
      inrL2 (covOp (μ₁.prod μ₂) Prod.snd (WithLp.sndL 2 ℝ H₁ H₂ w)) := by
    have h := congrArg (fun T ↦ T w) hrem.1
    rw [hrem.2.1, hrem.2.2.1, hrem.2.2.2.1, hb21, hc12] at h
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, add_zero, zero_add] using h
  change covOp (μ₁.prod μ₂)
    (fun q : H₁ × H₂ ↦ (inlL2 q.1 + inrL2 q.2 : WithLp 2 (H₁ × H₂))) w = 0 at hw
  rw [hCw] at hw
  have hfst_w : covOp (μ₁.prod μ₂) Prod.fst (WithLp.fstL 2 ℝ H₁ H₂ w) = 0 := by
    have h1 := congrArg (WithLp.fstL 2 ℝ H₁ H₂) hw
    rw [map_zero, map_add] at h1
    have hl : ∀ u : H₁, WithLp.fstL 2 ℝ H₁ H₂ (inlL2 u : WithLp 2 (H₁ × H₂)) = u := fun u ↦ rfl
    have hr : ∀ v : H₂, WithLp.fstL 2 ℝ H₁ H₂ (inrL2 v : WithLp 2 (H₁ × H₂)) = 0 := fun v ↦ rfl
    rwa [hl, hr, add_zero] at h1
  have hsnd_w : covOp (μ₁.prod μ₂) Prod.snd (WithLp.sndL 2 ℝ H₁ H₂ w) = 0 := by
    have h2 := congrArg (WithLp.sndL 2 ℝ H₁ H₂) hw
    rw [map_zero, map_add] at h2
    have hl : ∀ u : H₁, WithLp.sndL 2 ℝ H₁ H₂ (inlL2 u : WithLp 2 (H₁ × H₂)) = 0 := fun u ↦ rfl
    have hr : ∀ v : H₂, WithLp.sndL 2 ℝ H₁ H₂ (inrL2 v : WithLp 2 (H₁ × H₂)) = v := fun v ↦ rfl
    rwa [hl, hr, zero_add] at h2
  apply WithLp.ofLp_injective
  exact Prod.ext ((LinearMap.ker_eq_bot'.1 hk_fst) _ hfst_w)
    ((LinearMap.ker_eq_bot'.1 hk_snd) _ hsnd_w)

private lemma prod_gaussian_mem_hilbertNonsingularGaussianClass {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) :
    ∃ ν_Z : Measure H_Z,
      IsGaussian ν_Z ∧
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod ν_Z) ∈
        hilbertNonsingularGaussianClass ℝ ℝ H_Z := by
  let c_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hc_pos : ∀ k, 0 < c_seq k := fun _ ↦ by positivity
  have hsum : Summable (fun k ↦ |c_seq k|) := by
    have hs : Summable c_seq :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)
    simpa only [abs_of_pos (hc_pos _)] using hs
  have hbdd : Memℓp c_seq ∞ :=
    memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      dsimp only [c_seq]
      rw [Real.norm_of_nonneg (hc_pos k).le]
      exact pow_le_one₀ (by positivity) (by norm_num)⟩
  let C_Z : H_Z →L[ℝ] H_Z := hilbertBasisDiagCLM e c_seq
  have hCZ_pos : C_Z.IsPositive := isPositive_hilbertBasisDiagCLM e (fun k ↦ (hc_pos k).le)
  have hCZ_tc := hilbertBasisDiagCLM_mem_traceClass e hsum
  have hCZ_ker : LinearMap.ker C_Z.toLinearMap = ⊥ :=
    (ker_hilbertBasisDiagCLM_eq_bot_iff e hbdd).2 fun k ↦ (hc_pos k).ne'
  let ν_Z : Measure H_Z := hilbertGaussian 0 C_Z
  have hG_Z : IsGaussian ν_Z := by dsimp only [ν_Z]; infer_instance
  let P₀ : Measure (ℝ × ℝ × H_Z) := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod ν_Z)
  have hker_g1 : LinearMap.ker (covOp (gaussianReal 0 1) (id : ℝ → ℝ)).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change covOp (gaussianReal 0 1) id u = 0 at hu
    have hq : ⟪covOp (gaussianReal 0 1) id u, u⟫_ℝ = 0 := by rw [hu, inner_zero_left]
    have h1 := inner_crossCovOp (P := gaussianReal 0 1)
      IsGaussian.memLp_two_id IsGaussian.memLp_two_id u u
    change ⟪covOp (gaussianReal 0 1) id u, u⟫_ℝ = _ at h1
    rw [hq] at h1
    have hmean0 : (gaussianReal 0 1)[(id : ℝ → ℝ)] = 0 := by simp
    rw [hmean0] at h1
    simp only [id_eq, sub_zero, RCLike.inner_apply, conj_trivial] at h1
    have hvar : (∫ x : ℝ, (u * x) * (u * x) ∂gaussianReal 0 1) = u ^ 2 := by
      have hfn : (fun x : ℝ ↦ (u * x) * (u * x)) = fun x ↦ u ^ 2 * x ^ 2 := by ext x; ring
      rw [hfn, integral_const_mul]
      have hm2 := TauCeti.Probability.integral_id_chiSquaredMeasure (k := 1) zero_le_one
      change ∫ x : ℝ, id x ∂_ = 1 at hm2
      rw [← TauCeti.Probability.gaussianReal_map_sq,
        integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable
          aestronglyMeasurable_id] at hm2
      dsimp only [id_eq] at hm2
      rw [hm2, mul_one]
    rw [hvar] at h1
    exact sq_eq_zero_iff.1 h1.symm
  have hker_νZ : LinearMap.ker (covOp ν_Z (id : H_Z → H_Z)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      centeredCovarianceOperator_hilbertGaussian 0 hCZ_pos hCZ_tc]
    exact hCZ_ker
  let f_yz : ℝ × H_Z → WithLp 2 (ℝ × H_Z) := fun q ↦ inlL2 q.1 + inrL2 q.2
  have hf_yz : Measurable f_yz :=
    (inlL2.continuous.measurable.comp measurable_fst).add
      (inrL2.continuous.measurable.comp measurable_snd)
  let μ_YZ : Measure (WithLp 2 (ℝ × H_Z)) := ((gaussianReal 0 1).prod ν_Z).map f_yz
  have : IsGaussian μ_YZ := (isGaussian_prod_hilbert (gaussianReal 0 1) ν_Z).1
  have hker_μYZ : LinearMap.ker (covOp μ_YZ id).toLinearMap = ⊥ := by
    have hlp : MemLp f_yz 2 ((gaussianReal 0 1).prod ν_Z) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hf_yz.aemeasurable).1 IsGaussian.memLp_two_id
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      ← covOp_eq_centeredCovarianceOperator hlp]
    exact ker_covOp_prod_hilbert_eq_bot (gaussianReal 0 1) ν_Z hker_g1 hker_νZ
  let f_xyz : ℝ × WithLp 2 (ℝ × H_Z) → WithLp 2 (ℝ × WithLp 2 (ℝ × H_Z)) :=
    fun q ↦ inlL2 q.1 + inrL2 q.2
  have hf_xyz : Measurable f_xyz :=
    (inlL2.continuous.measurable.comp measurable_fst).add
      (inrL2.continuous.measurable.comp measurable_snd)
  have hP0_pack : P₀.map packJointHilbert = ((gaussianReal 0 1).prod μ_YZ).map f_xyz := by
    have h1 := Measure.map_prod_map (gaussianReal 0 1) ((gaussianReal 0 1).prod ν_Z)
      (measurable_id : Measurable (id : ℝ → ℝ)) hf_yz
    rw [Measure.map_id] at h1
    dsimp only [P₀, μ_YZ]
    rw [h1, Measure.map_map hf_xyz (measurable_id.prodMap hf_yz)]
    rfl
  have hGP0 : IsGaussian (P₀.map packJointHilbert) := by
    rw [hP0_pack]
    exact (isGaussian_prod_hilbert (gaussianReal 0 1) μ_YZ).1
  have : IsGaussian (P₀.map packJointHilbert) := hGP0
  refine ⟨ν_Z, hG_Z, hGP0, ?_⟩
  have hpack_lp : MemLp packJointHilbert 2 P₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hxyz_lp : MemLp f_xyz 2 ((gaussianReal 0 1).prod μ_YZ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf_xyz.aemeasurable).1
      (by rw [← hP0_pack]; exact IsGaussian.memLp_two_id)
  rw [covOp_eq_centeredCovarianceOperator hpack_lp, hP0_pack,
    ← covOp_eq_centeredCovarianceOperator hxyz_lp]
  exact ker_covOp_prod_hilbert_eq_bot (gaussianReal 0 1) μ_YZ hker_g1 hker_μYZ

private lemma condIndepRV_cutoff_zero_of_prod {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [MeasurableSpace H_Z] [OpensMeasurableSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (μXY : Measure (ℝ × ℝ)) [IsProbabilityMeasure μXY]
    (ν_Z : Measure H_Z) [IsProbabilityMeasure ν_Z] :
    let μ := (μXY.prod ν_Z).map (fun q : (ℝ × ℝ) × H_Z ↦ (q.1.1, q.1.2, q.2))
    CondIndepRV μ (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪e (0 + k), p.2.2⟫_ℝ)
      (fun p (i : Fin 0) ↦ ⟪e i, p.2.2⟫_ℝ) := by
  let assoc : (ℝ × ℝ) × H_Z → ℝ × ℝ × H_Z := fun q ↦ (q.1.1, q.1.2, q.2)
  have hassoc : Measurable assoc := by fun_prop
  intro μ
  have h1 := condIndepRV_fst_snd_given_fst μXY ν_Z measurable_id
    (measurable_const (a := (fun _ : Fin 0 ↦ (0 : ℝ))))
  have h2 := h1.comp_right
    (Measurable.of_eval fun k : ℕ ↦
      ((continuous_const.inner continuous_id :
        Continuous fun x : H_Z ↦ ⟪e (0 + k), x⟫_ℝ)).measurable)
  have he_inv : (fun p : ℝ × ℝ × H_Z ↦ fun i : Fin 0 ↦ ⟪e i, p.2.2⟫_ℝ) =
      fun _ ↦ fun _ ↦ (0 : ℝ) := by
    ext p i
    exact Fin.elim0 i
  rw [he_inv]
  intro f g hf hg hCf hCg
  have hpull := h2 f g hf hg hCf hCg
  have hbot1 : MeasurableSpace.comap (fun _ : (ℝ × ℝ) × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ)))
      inferInstance = ⊥ := by
    refine le_antisymm (fun s hs ↦ ?_) bot_le
    rcases hs with ⟨t, _, rfl⟩
    by_cases h : (fun _ : Fin 0 ↦ (0 : ℝ)) ∈ t
    · have heq : (fun _ : (ℝ × ℝ) × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ))) ⁻¹' t = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ h
      rw [heq]
      exact @MeasurableSet.univ _ ⊥
    · have heq : (fun _ : (ℝ × ℝ) × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ))) ⁻¹' t = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ↦ h
      rw [heq]
      exact @MeasurableSet.empty _ ⊥
  have hbot2 : MeasurableSpace.comap (fun _ : ℝ × ℝ × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ)))
      inferInstance = ⊥ := by
    refine le_antisymm (fun s hs ↦ ?_) bot_le
    rcases hs with ⟨t, _, rfl⟩
    by_cases h : (fun _ : Fin 0 ↦ (0 : ℝ)) ∈ t
    · have heq : (fun _ : ℝ × ℝ × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ))) ⁻¹' t = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ h
      rw [heq]
      exact @MeasurableSet.univ _ ⊥
    · have heq : (fun _ : ℝ × ℝ × H_Z ↦ (fun _ : Fin 0 ↦ (0 : ℝ))) ⁻¹' t = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ↦ h
      rw [heq]
      exact @MeasurableSet.empty _ ⊥
  rw [hbot1] at hpull
  rw [hbot2]
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hassoc.aemeasurable).2 inferInstance
  simp only [condExp_bot] at hpull ⊢
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  rcases hpull.eventually.exists with ⟨_, h0_eq⟩
  rcases hCf with ⟨Cf, hCf'⟩
  rcases hCg with ⟨Cg, hCg'⟩
  have htail_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ fun k : ℕ ↦ ⟪e (0 + k), p.2.2⟫_ℝ) :=
    Measurable.of_eval fun k ↦
      (continuous_const.inner continuous_id).measurable.comp measurable_proj3
  have hxy_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hi1 : ∫ p, f (p.1, p.2.1) * g (fun k ↦ ⟪e (0 + k), p.2.2⟫_ℝ) ∂μ =
      ∫ q, f q.1 * g (fun k ↦ ⟪e (0 + k), q.2⟫_ℝ) ∂(μXY.prod ν_Z) := by
    have hint : Integrable (fun p : ℝ × ℝ × H_Z ↦
        f (p.1, p.2.1) * g (fun k ↦ ⟪e (0 + k), p.2.2⟫_ℝ)) μ :=
      Integrable.of_bound ((hf.comp hxy_m).mul (hg.comp htail_m)).aestronglyMeasurable
        (max Cf 0 * max Cg 0)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hCf' _).trans (le_max_left _ _))
            ((hCg' _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    rw [integral_map hassoc.aemeasurable hint.aestronglyMeasurable]
  have hi2 : ∫ p, f (p.1, p.2.1) ∂μ = ∫ q, f q.1 ∂(μXY.prod ν_Z) := by
    have hint : Integrable (fun p : ℝ × ℝ × H_Z ↦ f (p.1, p.2.1)) μ :=
      Integrable.of_bound (hf.comp hxy_m).aestronglyMeasurable (max Cf 0)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact (hCf' _).trans (le_max_left _ _))
    rw [integral_map hassoc.aemeasurable hint.aestronglyMeasurable]
  have hi3 : ∫ p, g (fun k ↦ ⟪e (0 + k), p.2.2⟫_ℝ) ∂μ =
      ∫ q, g (fun k ↦ ⟪e (0 + k), q.2⟫_ℝ) ∂(μXY.prod ν_Z) := by
    have hint : Integrable (fun p : ℝ × ℝ × H_Z ↦ g (fun k ↦ ⟪e (0 + k), p.2.2⟫_ℝ)) μ :=
      Integrable.of_bound (hg.comp htail_m).aestronglyMeasurable (max Cg 0)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact (hCg' _).trans (le_max_left _ _))
    rw [integral_map hassoc.aemeasurable hint.aestronglyMeasurable]
  rw [hi1, hi2, hi3]
  exact h0_eq

/-- For every separable Hilbert space $H_Z$ equipped with a `ℕ`-indexed orthonormal basis
`e : HilbertBasis ℕ ℝ H_Z`, both `nullClass (sparseBasisGaussianClass e)` and
`altClass (sparseBasisGaussianClass e)` are unconditionally non-empty. -/
theorem sparseBasisGaussianClass_null_alt_nonempty {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) :
    (nullClass (sparseBasisGaussianClass e)).Nonempty ∧
    (altClass (sparseBasisGaussianClass e)).Nonempty := by
  obtain ⟨ν_Z, hG_Z, hP0_ns⟩ := prod_gaussian_mem_hilbertNonsingularGaussianClass e
  have : IsGaussian ν_Z := hG_Z
  let P₀ : Measure (ℝ × ℝ × H_Z) := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod ν_Z)
  let assoc : (ℝ × ℝ) × H_Z → ℝ × ℝ × H_Z := fun q ↦ (q.1.1, q.1.2, q.2)
  have hassoc : Measurable assoc := by fun_prop
  have hP0_eq_assoc : P₀ = (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod ν_Z).map assoc :=
    (MeasureTheory.measurePreserving_prodAssoc
      (gaussianReal 0 1) (gaussianReal 0 1) ν_Z).map_eq.symm
  have hP0_sp : P₀ ∈ sparseBasisGaussianClass e := by
    refine ⟨hP0_ns, 0, ?_⟩
    rw [hP0_eq_assoc]
    exact condIndepRV_cutoff_zero_of_prod e ((gaussianReal 0 1).prod (gaussianReal 0 1)) ν_Z
  have hP0_null : P₀ ∈ nullClass (sparseBasisGaussianClass e) :=
    mem_nullClass.2 ⟨hP0_sp, isCondIndepLaw_of_indep_prod (gaussianReal 0 1) (gaussianReal 0 1) ν_Z⟩
  let shearCLE : (ℝ × ℝ × H_Z) ≃L[ℝ] (ℝ × ℝ × H_Z) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × H_Z) +
          (ContinuousLinearMap.fst ℝ ℝ H_Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × H_Z)))
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × H_Z)))
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × H_Z) -
          (ContinuousLinearMap.fst ℝ ℝ H_Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × H_Z)))
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × H_Z)))
      (fun ⟨x, y, z⟩ ↦ by simp)
      (fun ⟨x, y, z⟩ ↦ by simp)
  let Q₀ : Measure (ℝ × ℝ × H_Z) := P₀.map shearCLE
  have hQ0_ns : Q₀ ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z := by
    simpa only [add_zero] using map_affine_mem_hilbertNonsingularGaussianClass hP0_ns shearCLE 0
  let shear2 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + q.2, q.2)
  have hshear2 : Measurable shear2 := by fun_prop
  let μXY_Q : Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map shear2
  have : IsProbabilityMeasure μXY_Q :=
    (Measure.isProbabilityMeasure_map_iff hshear2.aemeasurable).2 inferInstance
  have hQ0_eq_assoc : Q₀ = (μXY_Q.prod ν_Z).map assoc := by
    have hprod_sh : μXY_Q.prod ν_Z =
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod ν_Z).map (Prod.map shear2 id) := by
      dsimp only [μXY_Q]
      have h1 := Measure.map_prod_map ((gaussianReal 0 1).prod (gaussianReal 0 1)) ν_Z
        hshear2 (measurable_id : Measurable (id : H_Z → H_Z))
      rwa [Measure.map_id] at h1
    dsimp only [Q₀]
    rw [hP0_eq_assoc, hprod_sh, Measure.map_map shearCLE.continuous.measurable hassoc,
      Measure.map_map hassoc (hshear2.prodMap measurable_id)]
    rfl
  have hQ0_sp : Q₀ ∈ sparseBasisGaussianClass e := by
    refine ⟨hQ0_ns, 0, ?_⟩
    rw [hQ0_eq_assoc]
    exact condIndepRV_cutoff_zero_of_prod e μXY_Q ν_Z
  have hQ0_not_ci : ¬ IsCondIndepLaw Q₀ := by
    intro hci
    have : IsProbabilityMeasure Q₀ :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ0_ns
    have hci_rv : CondIndepRV Q₀ (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) :=
      (isCondIndepLaw_iff Q₀).1 hci
    have hm_y : Measurable (fun p : ℝ × ℝ × H_Z ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hm_z : Measurable (fun p : ℝ × ℝ × H_Z ↦ p.2.2) := measurable_proj3
    have hind_YZ : IndepFun (fun p : ℝ × ℝ × H_Z ↦ p.2.1) (fun p ↦ p.2.2) Q₀ := by
      have hQ_snd : Q₀.map Prod.snd = (gaussianReal 0 1).prod ν_Z := by
        dsimp only [Q₀, P₀]
        rw [Measure.map_map measurable_snd shearCLE.continuous.measurable]
        have hfn : (Prod.snd ∘ (shearCLE : ℝ × ℝ × H_Z → _)) = Prod.snd := rfl
        rw [hfn, Measure.map_snd_prod, measure_univ, one_smul]
      rw [indepFun_iff_map_prod_eq_prod_map_map hm_y.aemeasurable hm_z.aemeasurable]
      have h1 : Q₀.map (fun p ↦ (p.2.1, p.2.2)) = Q₀.map Prod.snd := rfl
      have h2 : Q₀.map (fun p ↦ p.2.1) = (Q₀.map Prod.snd).map Prod.fst :=
        (Measure.map_map measurable_fst measurable_snd).symm
      have h3 : Q₀.map (fun p ↦ p.2.2) = (Q₀.map Prod.snd).map Prod.snd :=
        (Measure.map_map measurable_snd measurable_snd).symm
      rw [h1, h2, h3, hQ_snd, Measure.map_fst_prod, measure_univ, one_smul,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hprod := map_prod_eq_prod_of_condIndepRV_of_indepFun
      measurable_fst hm_z hm_y hci_rv hind_YZ
    have hind_XY : IndepFun (fun p : ℝ × ℝ × H_Z ↦ p.1) (fun p ↦ p.2.1) Q₀ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hm_y.aemeasurable]
      have h1 := congrArg (fun μ ↦ μ.map (Prod.map Prod.fst id)) hprod
      rw [Measure.map_map (measurable_fst.prodMap measurable_id)
        ((measurable_fst.prodMk hm_z).prodMk hm_y),
        ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.map_map measurable_fst (measurable_fst.prodMk hm_z)] at h1
      exact h1
    have hxy_proj_m : Measurable (fun p : ℝ × ℝ × H_Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk hm_y
    have hQ_XY : Q₀.map (fun p ↦ (p.1, p.2.1)) = μXY_Q := by
      rw [hQ0_eq_assoc, Measure.map_map hxy_proj_m hassoc]
      have hfn : ((fun p : ℝ × ℝ × H_Z ↦ (p.1, p.2.1)) ∘ assoc) = Prod.fst := rfl
      rw [hfn, Measure.map_fst_prod, measure_univ, one_smul]
    have hJ : MemLp (packJointHilbert : ℝ × ℝ × H_Z → _) 2 Q₀ :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
        (by have := hQ0_ns.1; exact IsGaussian.memLp_two_id)
    have hX_lp : MemLp (fun p : ℝ × ℝ × H_Z ↦ p.1) 2 Q₀ := by
      have h1 := (WithLp.fstL 2 ℝ ℝ (WithLp 2 (ℝ × H_Z))).comp_memLp' hJ
      have hfn : ((WithLp.fstL 2 ℝ ℝ (WithLp 2 (ℝ × H_Z)) : _ → ℝ) ∘ packJointHilbert) =
          fun p : ℝ × ℝ × H_Z ↦ p.1 := by
        ext p; simp [packJointHilbert, inlL2, inrL2]
      rwa [hfn] at h1
    have hY_lp : MemLp (fun p : ℝ × ℝ × H_Z ↦ p.2.1) 2 Q₀ := by
      have h1 := (WithLp.fstL 2 ℝ ℝ H_Z ∘L WithLp.sndL 2 ℝ ℝ (WithLp 2 (ℝ × H_Z))).comp_memLp' hJ
      have hfn : (((WithLp.fstL 2 ℝ ℝ H_Z ∘L WithLp.sndL 2 ℝ ℝ (WithLp 2 (ℝ × H_Z))) : _ → ℝ) ∘
          packJointHilbert) = fun p : ℝ × ℝ × H_Z ↦ p.2.1 := by
        ext p; simp [packJointHilbert, inlL2, inrL2]
      rwa [hfn] at h1
    have hcov0 : cov[fun p : ℝ × ℝ × H_Z ↦ p.1, fun p ↦ p.2.1; Q₀] = 0 :=
      hind_XY.covariance_eq_zero hX_lp hY_lp
    have hcov_XY : cov[Prod.fst, Prod.snd; μXY_Q] = 0 := by
      rw [← hQ_XY, covariance_map measurable_fst.aestronglyMeasurable
        measurable_snd.aestronglyMeasurable hxy_proj_m.aemeasurable]
      exact hcov0
    dsimp only [μXY_Q] at hcov_XY
    rw [covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      hshear2.aemeasurable] at hcov_XY
    change cov[fun q : ℝ × ℝ ↦ q.1 + q.2, fun q : ℝ × ℝ ↦ q.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 at hcov_XY
    have hg_lp1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
        (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
    have hg_lp2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
        (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact IsGaussian.memLp_two_id)
    rw [show (fun q : ℝ × ℝ ↦ q.1 + q.2) = Prod.fst + Prod.snd from rfl,
      covariance_add_left hg_lp1 hg_lp2 hg_lp2] at hcov_XY
    have hind12 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    rw [hind12.covariance_eq_zero hg_lp1 hg_lp2, zero_add,
      covariance_self hg_lp2.aemeasurable] at hcov_XY
    change Var[id ∘ Prod.snd; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 at hcov_XY
    rw [← variance_map aemeasurable_id measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul, variance_id_gaussianReal] at hcov_XY
    norm_num at hcov_XY
  exact ⟨⟨P₀, hP0_null⟩, ⟨Q₀, mem_altClass.2 ⟨hQ0_sp, hQ0_not_ci⟩⟩⟩

private lemma rejectionProb_olsTTest_eq_finite {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (a : ℕ → ℕ) (α : ℝ) (n : ℕ)
    {P : Measure (ℝ × ℝ × H_Z)} [IsProbabilityMeasure P]
    {μ_U : EuclideanSpace ℝ (Fin (a n + 1))}
    {S_U : Matrix (Fin (a n + 1)) (Fin (a n + 1)) ℝ}
    {μ₀ : ℝ} {β : EuclideanSpace ℝ (Fin (a n + 1))} {σ : ℝ}
    (hlaw : P.map (fun p ↦ (p.1, olsPackCovariates e (a n) p)) =
      olsLinearModelObsLaw μ_U S_U μ₀ β σ) :
    rejectionProb (iidSampleLaw n P) (olsTTest e a α n) =
      ∫ ω, olsFiniteTTest α ω
        ∂(Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) := by
  let φ : ℝ × ℝ × H_Z → ℝ × EuclideanSpace ℝ (Fin (a n + 1)) :=
    fun p ↦ (p.1, olsPackCovariates e (a n) p)
  have hφ : Measurable φ :=
    measurable_fst.prodMk (continuous_olsPackCovariates e (a n)).measurable
  have : ∀ _ : Fin n, SigmaFinite (P.map φ) := fun _ ↦ by rw [hlaw]; infer_instance
  let Φ : (Fin n → ℝ × ℝ × H_Z) → (Fin n → ℝ × EuclideanSpace ℝ (Fin (a n + 1))) :=
    fun ω i ↦ φ (ω i)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ hφ.comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Fin n ↦ olsLinearModelObsLaw μ_U S_U μ₀ β σ) =
      (iidSampleLaw n P).map Φ := by
    rw [iidSampleLaw_eq_pi]
    simp_rw [← hlaw]
    exact (Measure.pi_map_pi fun _ ↦ hφ.aemeasurable).symm
  have htest := ((isTestFunction_iff _).1
    (isTestFunction_olsFiniteTTest (n := n) (k := a n) α)).1
  rw [rejectionProb_eq_integral, hpi, integral_map hΦ.aemeasurable htest.aestronglyMeasurable]
  rfl

/-- Pointwise asymptotic size of `olsTTest` on `nullClass (sparseBasisGaussianClass e)`: for every
$P \in \mathcal{P}_0$, $\lim_{n \to \infty} \mathbb{E}_{P^{\otimes n}}[\psi_n^{\mathrm{OLS}}] =
\alpha$ (in fact, $\mathbb{E}_{P^{\otimes n}}[\psi_n^{\mathrm{OLS}}] = \alpha$ for all sufficiently
large $n$, `article.tex:655–660, 2872`). -/
theorem olsTTest_tendsto_null {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {a : ℕ → ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (ha_top : Tendsto a atTop atTop)
    (hna_top : Tendsto (fun n : ℕ ↦ (n : ℤ) - (a n : ℤ)) atTop atTop)
    {P : Measure (ℝ × ℝ × H_Z)} (hP : P ∈ nullClass (sparseBasisGaussianClass e)) :
    Tendsto (fun n : ℕ ↦ rejectionProb (iidSampleLaw n P) (olsTTest e a α n)) atTop (𝓝 α) := by
  rcases mem_nullClass.1 hP with ⟨hP_sp, hP_ci⟩
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
      ((mem_sparseBasisGaussianClass e).1 hP_sp).1
  obtain ⟨r, θ, σ, _, hσ, _, hθ_iff, hmod⟩ :=
    exists_olsLinearModel_of_mem_sparseBasisGaussianClass e hP_sp
  have hθ0 : θ = 0 := hθ_iff.2 hP_ci
  have hev_a : ∀ᶠ (n : ℕ) in atTop, r ≤ a n := ha_top.eventually_ge_atTop r
  have hev_na : ∀ᶠ (n : ℕ) in atTop, (3 : ℤ) ≤ (n : ℤ) - (a n : ℤ) :=
    hna_top.eventually_ge_atTop 3
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_a, hev_na] with n hra hna
  obtain ⟨μ_U, S_U, μ₀, β, hSU, hβ0, _, hlaw⟩ := hmod (a n) hra
  rw [rejectionProb_olsTTest_eq_finite e a α n hlaw]
  exact (olsFiniteTTest_null_exact (by omega) hα μ_U hSU μ₀ (hβ0.trans hθ0) hσ).symm

/-- Pointwise asymptotic power of `olsTTest` on `altClass (sparseBasisGaussianClass e)`: for every
$Q \in \mathcal{Q}$, $\lim_{n \to \infty} \mathbb{E}_{Q^{\otimes n}}[\psi_n^{\mathrm{OLS}}] = 1$
(`article.tex:655–660, 2875–2888`). -/
theorem olsTTest_tendsto_alt {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {a : ℕ → ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (ha_top : Tendsto a atTop atTop)
    (hna_top : Tendsto (fun n : ℕ ↦ (n : ℤ) - (a n : ℤ)) atTop atTop)
    {Q : Measure (ℝ × ℝ × H_Z)} (hQ : Q ∈ altClass (sparseBasisGaussianClass e)) :
    Tendsto (fun n : ℕ ↦ rejectionProb (iidSampleLaw n Q) (olsTTest e a α n)) atTop (𝓝 1) := by
  rcases mem_altClass.1 hQ with ⟨hQ_sp, hQ_not_ci⟩
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
      ((mem_sparseBasisGaussianClass e).1 hQ_sp).1
  obtain ⟨r, θ, σ, invTauSq, hσ, _, hθ_iff, hmod⟩ :=
    exists_olsLinearModel_of_mem_sparseBasisGaussianClass e hQ_sp
  have hθ_ne : θ ≠ 0 := fun h0 ↦ hQ_not_ci (hθ_iff.1 h0)
  let C : ℝ := 2 * σ ^ 2 * (1 + 6 / α) * invTauSq / θ ^ 2
  have hdenom_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) - ((a n + 1 : ℕ) : ℝ) - 1) - 1) atTop atTop := by
    have hcast : Tendsto (fun n : ℕ ↦ (((n : ℤ) - (a n : ℤ) : ℤ) : ℝ) - 3) atTop atTop :=
      (tendsto_intCast_atTop_atTop.comp hna_top).atTop_add tendsto_const_nhds
    refine hcast.congr fun n ↦ ?_
    push_cast
    ring
  have herr_zero : Tendsto
      (fun n : ℕ ↦ C / (((n : ℝ) - ((a n + 1 : ℕ) : ℝ) - 1) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hdenom_top)
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ 1 - rejectionProb (iidSampleLaw n Q) (olsTTest e a α n)) atTop (𝓝 0) := by
    have hev_a : ∀ᶠ (n : ℕ) in atTop, r ≤ a n := ha_top.eventually_ge_atTop r
    have hev_na : ∀ᶠ (n : ℕ) in atTop, (5 : ℤ) ≤ (n : ℤ) - (a n : ℤ) :=
      hna_top.eventually_ge_atTop 5
    refine squeeze_zero' ?_ ?_ herr_zero
    · filter_upwards [hev_a, hev_na] with n hra hna
      obtain ⟨μ_U, S_U, μ₀, β, hSU, hβ0, _, hlaw⟩ := hmod (a n) hra
      rw [rejectionProb_olsTTest_eq_finite e a α n hlaw]
      exact (olsFiniteTTest_alt_error_le (n := n) (k := a n) (by omega) hα μ_U hSU μ₀
        (by rw [hβ0]; exact hθ_ne) hσ).1
    · filter_upwards [hev_a, hev_na] with n hra hna
      obtain ⟨μ_U, S_U, μ₀, β, hSU, hβ0, hS00, hlaw⟩ := hmod (a n) hra
      rw [rejectionProb_olsTTest_eq_finite e a α n hlaw]
      have hb := (olsFiniteTTest_alt_error_le (n := n) (k := a n) (by omega) hα μ_U hSU μ₀
        (by rw [hβ0]; exact hθ_ne) hσ).2
      dsimp only at hb
      rw [hβ0, hS00] at hb
      refine hb.trans_eq ?_
      dsimp only [C]
      field_simp [(sq_pos_of_ne_zero hθ_ne).ne']
  have h1 : Tendsto
      (fun n : ℕ ↦ 1 - (1 - rejectionProb (iidSampleLaw n Q) (olsTTest e a α n)))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiff_zero
  simpa only [sub_sub_cancel, sub_zero] using h1

/-- **Equation (11) (`eq:OLStest`, `article.tex:655–660`, Appendix C.2 `article.tex:2866–2889`)**:
for any nominal level $\alpha \in (0, 1)$ and any basis-cutoff schedule $a : \mathbb{N} \to
\mathbb{N}$ satisfying $a(n) \to \infty$ and $n - a(n) \to \infty$, the OLS Student-$t$ test
`olsTTest e a α n` converges pointwise to $\alpha$ on every null $P \in \mathcal{P}_0$ and pointwise
to $1$ on every alternative $Q \in \mathcal{Q}$ in `sparseBasisGaussianClass e`, and satisfies
\[
  \sup_{P \in \mathcal{P}_0} \lim_{n \to \infty} \mathbb{E}_{P^{\otimes n}}[\psi_n^{\mathrm{OLS}}]
    = \alpha
  \qquad \text{and} \qquad
  \inf_{Q \in \mathcal{Q}} \lim_{n \to \infty} \mathbb{E}_{Q^{\otimes n}}[\psi_n^{\mathrm{OLS}}]
    = 1.
\] -/
theorem eq11_ols_pointwise_level_and_power {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {a : ℕ → ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (ha_top : Tendsto a atTop atTop)
    (hna_top : Tendsto (fun n : ℕ ↦ (n : ℤ) - (a n : ℤ)) atTop atTop) :
    (∀ P ∈ nullClass (sparseBasisGaussianClass e),
      Tendsto (fun n ↦ rejectionProb (iidSampleLaw n P) (olsTTest e a α n)) atTop (𝓝 α)) ∧
    (∀ Q ∈ altClass (sparseBasisGaussianClass e),
      Tendsto (fun n ↦ rejectionProb (iidSampleLaw n Q) (olsTTest e a α n)) atTop (𝓝 1)) ∧
    (⨆ P : nullClass (sparseBasisGaussianClass e),
      limUnder atTop (fun n ↦ rejectionProb (iidSampleLaw n P.1) (olsTTest e a α n))) = α ∧
    (⨅ Q : altClass (sparseBasisGaussianClass e),
      limUnder atTop (fun n ↦ rejectionProb (iidSampleLaw n Q.1) (olsTTest e a α n))) = 1 := by
  obtain ⟨⟨P_wit, hP_wit⟩, ⟨Q_wit, hQ_wit⟩⟩ := sparseBasisGaussianClass_null_alt_nonempty e
  have : Nonempty (nullClass (sparseBasisGaussianClass e)) := ⟨⟨P_wit, hP_wit⟩⟩
  have : Nonempty (altClass (sparseBasisGaussianClass e)) := ⟨⟨Q_wit, hQ_wit⟩⟩
  have hnull : ∀ P ∈ nullClass (sparseBasisGaussianClass e),
      Tendsto (fun n ↦ rejectionProb (iidSampleLaw n P) (olsTTest e a α n)) atTop (𝓝 α) :=
    fun P hP ↦ olsTTest_tendsto_null e hα ha_top hna_top hP
  have halt : ∀ Q ∈ altClass (sparseBasisGaussianClass e),
      Tendsto (fun n ↦ rejectionProb (iidSampleLaw n Q) (olsTTest e a α n)) atTop (𝓝 1) :=
    fun Q hQ ↦ olsTTest_tendsto_alt e hα ha_top hna_top hQ
  refine ⟨hnull, halt, ?_, ?_⟩
  · have hlim : ∀ P : nullClass (sparseBasisGaussianClass e),
        limUnder atTop (fun n ↦ rejectionProb (iidSampleLaw n P.1) (olsTTest e a α n)) = α :=
      fun P ↦ (hnull P.1 P.2).limUnder_eq
    simp_rw [hlim, ciSup_const]
  · have hlim : ∀ Q : altClass (sparseBasisGaussianClass e),
        limUnder atTop (fun n ↦ rejectionProb (iidSampleLaw n Q.1) (olsTTest e a α n)) = 1 :=
      fun Q ↦ (halt Q.1 Q.2).limUnder_eq
    simp_rw [hlim, ciInf_const]

/-- Binary rejection-probability form of **Equation (11)** (`article.tex:658`), written directly in
terms of $\mathbb{P}_P(\psi_n^{\mathrm{OLS}} = 1)$:
\[
  \sup_{P \in \mathcal{P}_0} \lim_{n \to \infty}
    \mathbb{P}_{P^{\otimes n}}(\psi_n^{\mathrm{OLS}} = 1) = \alpha
  \qquad \text{and} \qquad
  \inf_{Q \in \mathcal{Q}} \lim_{n \to \infty}
    \mathbb{P}_{Q^{\otimes n}}(\psi_n^{\mathrm{OLS}} = 1) = 1.
\] -/
theorem eq11_ols_pointwise_level_and_power_prob {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {a : ℕ → ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (ha_top : Tendsto a atTop atTop)
    (hna_top : Tendsto (fun n : ℕ ↦ (n : ℤ) - (a n : ℤ)) atTop atTop) :
    (⨆ P : nullClass (sparseBasisGaussianClass e),
      limUnder atTop
        (fun n ↦ (iidSampleLaw n P.1).real {ω | olsTTest e a α n ω = 1})) = α ∧
    (⨅ Q : altClass (sparseBasisGaussianClass e),
      limUnder atTop
        (fun n ↦ (iidSampleLaw n Q.1).real {ω | olsTTest e a α n ω = 1})) = 1 := by
  have h01 : ∀ (n : ℕ) (ω : Fin n → ℝ × ℝ × H_Z),
      olsTTest e a α n ω = 0 ∨ olsTTest e a α n ω = 1 := fun n ω ↦ by
    dsimp only [olsTTest, olsFiniteTTest]
    split_ifs <;> simp
  have hprob_eq : ∀ (n : ℕ) (μ : Measure (ℝ × ℝ × H_Z)) [IsProbabilityMeasure μ],
      (iidSampleLaw n μ).real {ω | olsTTest e a α n ω = 1} =
        rejectionProb (iidSampleLaw n μ) (olsTTest e a α n) := fun n μ _ ↦ by
    have htest := ((isTestFunction_iff _).1 (isTestFunction_olsTTest e a α n)).1
    have hR : MeasurableSet {ω | olsTTest e a α n ω = 1} := htest (measurableSet_singleton 1)
    have hind : olsTTest e a α n = ({ω | olsTTest e a α n ω = 1}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rcases h01 n ω with h0 | h1
      · have hnot : ω ∉ {ω' | olsTTest e a α n ω' = 1} := by
          change ¬ (olsTTest e a α n ω = 1)
          linarith
        rw [h0, Set.indicator_of_notMem hnot]
      · have hmem : ω ∈ {ω' | olsTTest e a α n ω' = 1} := h1
        rw [h1, Set.indicator_of_mem hmem]
    rw [← rejectionProb_indicator (iidSampleLaw n μ) hR, ← hind]
  have hmain := eq11_ols_pointwise_level_and_power e hα ha_top hna_top
  refine ⟨?_, ?_⟩
  · have hfn : ∀ P : nullClass (sparseBasisGaussianClass e),
        (fun n ↦ (iidSampleLaw n P.1).real {ω | olsTTest e a α n ω = 1}) =
          fun n ↦ rejectionProb (iidSampleLaw n P.1) (olsTTest e a α n) := fun P ↦ by
      have : IsProbabilityMeasure P.1 :=
        isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
          ((mem_sparseBasisGaussianClass e).1 (mem_nullClass.1 P.2).1).1
      ext n
      exact hprob_eq n P.1
    simp_rw [hfn]
    exact hmain.2.2.1
  · have hfn : ∀ Q : altClass (sparseBasisGaussianClass e),
        (fun n ↦ (iidSampleLaw n Q.1).real {ω | olsTTest e a α n ω = 1}) =
          fun n ↦ rejectionProb (iidSampleLaw n Q.1) (olsTTest e a α n) := fun Q ↦ by
      have : IsProbabilityMeasure Q.1 :=
        isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
          ((mem_sparseBasisGaussianClass e).1 (mem_altClass.1 Q.2).1).1
      ext n
      exact hprob_eq n Q.1
    simp_rw [hfn]
    exact hmain.2.2.2

end Papers.arxiv_2101_07108
