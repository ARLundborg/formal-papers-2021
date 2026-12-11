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

public import Papers.arxiv_2101_07108.GaussianZBasisCutoff

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Shared $Z$-Basis Gaussian Hardness Engine and Proposition 1

Formalization of the shared $Z$-head/tail projection-and-lifting hardness core
(`hardness_of_z_basis_tail_condIndep`) and **Proposition 1**
(`prop1_hardness_sparse_basis_dependence`, `prop1_hardness_sparse_basis_dependence_prob`,
`article.tex:647–652, 2052–2054`) of Lundborg, Shah, and Peters (2021/2022)
(`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

private noncomputable def zStepZCLE {d₀ k : ℕ}
    {B₀ : Matrix (Fin d₀) (Fin d₀) ℝ} {B_W : Matrix (Fin k) (Fin k) ℝ}
    (C_k : EuclideanSpace ℝ (Fin d₀) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hB₀ : IsUnit B₀.det) (hBW_det : IsUnit B_W.det) :
    EuclideanSpace ℝ (Fin (d₀ + k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d₀ + k)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((splitFinCLE d₀ k).symm.toContinuousLinearMap ∘L
      (inlL2 ∘L B₀.toEuclideanLin.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ _ _ +
        inrL2 ∘L (C_k ∘L B₀.toEuclideanLin.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ _ _ +
          B_W.toEuclideanLin.toContinuousLinearMap ∘L WithLp.sndL 2 ℝ _ _)) ∘L
      (splitFinCLE d₀ k).toContinuousLinearMap)
    ((splitFinCLE d₀ k).symm.toContinuousLinearMap ∘L
      (inlL2 ∘L (B₀⁻¹).toEuclideanLin.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ _ _ +
        inrL2 ∘L (B_W⁻¹).toEuclideanLin.toContinuousLinearMap ∘L
          (WithLp.sndL 2 ℝ _ _ - C_k ∘L WithLp.fstL 2 ℝ _ _)) ∘L
      (splitFinCLE d₀ k).toContinuousLinearMap)
    (fun z ↦ by
      have hB0_inv : ∀ u, (B₀⁻¹).toEuclideanLin (B₀.toEuclideanLin u) = u := fun u ↦ by
        apply WithLp.ofLp_injective
        change B₀⁻¹ *ᵥ (B₀ *ᵥ u.ofLp) = u.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB₀, Matrix.one_mulVec]
      have hBW_inv : ∀ w, (B_W⁻¹).toEuclideanLin (B_W.toEuclideanLin w) = w := fun w ↦ by
        apply WithLp.ofLp_injective
        change B_W⁻¹ *ᵥ (B_W *ᵥ w.ofLp) = w.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBW_det, Matrix.one_mulVec]
      let u := WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k z)
      let w := WithLp.sndL 2 ℝ _ _ (splitFinCLE d₀ k z)
      let v := inlL2 (B₀.toEuclideanLin u) +
        inrL2 (C_k (B₀.toEuclideanLin u) + B_W.toEuclideanLin w)
      have hfst : WithLp.fstL 2 ℝ _ _ v = B₀.toEuclideanLin u := by simp [v, inlL2, inrL2]
      have hsnd : WithLp.sndL 2 ℝ _ _ v = C_k (B₀.toEuclideanLin u) + B_W.toEuclideanLin w := by
        simp [v, inlL2, inrL2]
      change (splitFinCLE d₀ k).symm
        (inlL2 ((B₀⁻¹).toEuclideanLin (WithLp.fstL 2 ℝ _ _
          (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v)))) +
          inrL2 ((B_W⁻¹).toEuclideanLin
            (WithLp.sndL 2 ℝ _ _ (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v)) -
              C_k (WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v)))))) = z
      rw [(splitFinCLE d₀ k).apply_symm_apply, hfst, hsnd, hB0_inv, add_sub_cancel_left, hBW_inv]
      have hpair : inlL2 u + inrL2 w = splitFinCLE d₀ k z := by
        apply (WithLp.equiv 2 _).injective; ext1 <;> simp [u, w, inlL2, inrL2]
      rw [hpair, (splitFinCLE d₀ k).symm_apply_apply])
    (fun z ↦ by
      have hB0_inv : ∀ u, B₀.toEuclideanLin ((B₀⁻¹).toEuclideanLin u) = u := fun u ↦ by
        apply WithLp.ofLp_injective
        change B₀ *ᵥ (B₀⁻¹ *ᵥ u.ofLp) = u.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB₀, Matrix.one_mulVec]
      have hBW_inv : ∀ w, B_W.toEuclideanLin ((B_W⁻¹).toEuclideanLin w) = w := fun w ↦ by
        apply WithLp.ofLp_injective
        change B_W *ᵥ (B_W⁻¹ *ᵥ w.ofLp) = w.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBW_det, Matrix.one_mulVec]
      let u := WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k z)
      let w := WithLp.sndL 2 ℝ _ _ (splitFinCLE d₀ k z)
      let v := inlL2 ((B₀⁻¹).toEuclideanLin u) + inrL2 ((B_W⁻¹).toEuclideanLin (w - C_k u))
      have hfst : WithLp.fstL 2 ℝ _ _ v = (B₀⁻¹).toEuclideanLin u := by simp [v, inlL2, inrL2]
      have hsnd : WithLp.sndL 2 ℝ _ _ v = (B_W⁻¹).toEuclideanLin (w - C_k u) := by
        simp [v, inlL2, inrL2]
      change (splitFinCLE d₀ k).symm
        (inlL2 (B₀.toEuclideanLin (WithLp.fstL 2 ℝ _ _
          (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v)))) +
          inrL2 (C_k (B₀.toEuclideanLin (WithLp.fstL 2 ℝ _ _
            (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v)))) +
            B_W.toEuclideanLin (WithLp.sndL 2 ℝ _ _
              (splitFinCLE d₀ k ((splitFinCLE d₀ k).symm v))))) = z
      rw [(splitFinCLE d₀ k).apply_symm_apply, hfst, hsnd, hB0_inv, hBW_inv, add_sub_cancel]
      have hpair : inlL2 u + inrL2 w = splitFinCLE d₀ k z := by
        apply (WithLp.equiv 2 _).injective; ext1 <;> simp [u, w, inlL2, inrL2]
      rw [hpair, (splitFinCLE d₀ k).symm_apply_apply])

private noncomputable def zStepObsCLE {dX dY d₀ k : ℕ}
    {DX : Matrix (Fin dX) (Fin dX) ℝ} {DY : Matrix (Fin dY) (Fin dY) ℝ}
    (M₀ : Matrix (Fin dX ⊕ Fin dY) (Fin d₀) ℝ)
    (E_Z : EuclideanSpace ℝ (Fin (d₀ + k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d₀ + k)))
    (hDX : IsUnit DX.det) (hDY : IsUnit DY.det) :
    MVObs dX dY (d₀ + k) ≃L[ℝ] MVObs dX dY (d₀ + k) :=
  let MX₀ : Matrix (Fin dX) (Fin d₀) ℝ := M₀.submatrix Sum.inl id
  let MY₀ : Matrix (Fin dY) (Fin d₀) ℝ := M₀.submatrix Sum.inr id
  let π_u' : EuclideanSpace ℝ (Fin (d₀ + k)) →L[ℝ] EuclideanSpace ℝ (Fin d₀) :=
    WithLp.fstL 2 ℝ _ _ ∘L (splitFinCLE d₀ k).toContinuousLinearMap
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.prod
      (DX.toEuclideanLin.toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ _ _ +
        MX₀.toEuclideanLin.toContinuousLinearMap ∘L π_u' ∘L
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
      (ContinuousLinearMap.prod
        (DY.toEuclideanLin.toContinuousLinearMap ∘L
            (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) +
          MY₀.toEuclideanLin.toContinuousLinearMap ∘L π_u' ∘L
            (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
        (E_Z.toContinuousLinearMap ∘L
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))))
    (ContinuousLinearMap.prod
      ((DX⁻¹).toEuclideanLin.toContinuousLinearMap ∘L
        (ContinuousLinearMap.fst ℝ _ _ -
          MX₀.toEuclideanLin.toContinuousLinearMap ∘L π_u' ∘L E_Z.symm.toContinuousLinearMap ∘L
            (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)))
      (ContinuousLinearMap.prod
        ((DY⁻¹).toEuclideanLin.toContinuousLinearMap ∘L
          ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) -
            MY₀.toEuclideanLin.toContinuousLinearMap ∘L π_u' ∘L
              E_Z.symm.toContinuousLinearMap ∘L
                (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)))
        (E_Z.symm.toContinuousLinearMap ∘L
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))))
    (fun ⟨x, y, z⟩ ↦ by
      have hDX_inv : (DX⁻¹).toEuclideanLin (DX.toEuclideanLin x) = x := by
        apply WithLp.ofLp_injective; change DX⁻¹ *ᵥ (DX *ᵥ x.ofLp) = x.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDX, Matrix.one_mulVec]
      have hDY_inv : (DY⁻¹).toEuclideanLin (DY.toEuclideanLin y) = y := by
        apply WithLp.ofLp_injective; change DY⁻¹ *ᵥ (DY *ᵥ y.ofLp) = y.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDY, Matrix.one_mulVec]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          LinearMap.coe_toContinuousLinearMap', E_Z.symm_apply_apply,
          add_sub_cancel_right]
        exact hDX_inv
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          LinearMap.coe_toContinuousLinearMap', E_Z.symm_apply_apply,
          add_sub_cancel_right]
        exact hDY_inv
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
        exact E_Z.symm_apply_apply z)
    (fun ⟨x, y, z⟩ ↦ by
      have hDX_inv : ∀ v, DX.toEuclideanLin ((DX⁻¹).toEuclideanLin v) = v := fun v ↦ by
        apply WithLp.ofLp_injective; change DX *ᵥ (DX⁻¹ *ᵥ v.ofLp) = v.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDX, Matrix.one_mulVec]
      have hDY_inv : ∀ v, DY.toEuclideanLin ((DY⁻¹).toEuclideanLin v) = v := fun v ↦ by
        apply WithLp.ofLp_injective; change DY *ᵥ (DY⁻¹ *ᵥ v.ofLp) = v.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDY, Matrix.one_mulVec]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          LinearMap.coe_toContinuousLinearMap', hDX_inv, sub_add_cancel]
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          LinearMap.coe_toContinuousLinearMap', hDY_inv, sub_add_cancel]
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
        exact E_Z.apply_symm_apply z)

private theorem exists_zBasis_step_residual {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {dX dY d₀ : ℕ} (k : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)}
    (hQ₀_ns : Q₀ ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z)
    (hCI_d₀ : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1))
      (fun p (m : ℕ) ↦ ⟪p.2.2, e (d₀ + m)⟫_ℝ)
      (fun p (i : Fin d₀) ↦ ⟪p.2.2, e i⟫_ℝ)) :
    ∃ (C_k : EuclideanSpace ℝ (Fin d₀) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (c_mid : EuclideanSpace ℝ (Fin k))
      (B_W : Matrix (Fin k) (Fin k) ℝ),
      IsUnit B_W.det ∧
      Q₀.map (fun p ↦ ((p.1, p.2.1, basisHeadProj e d₀ p.2.2),
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))
          (splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2)) -
          C_k (basisHeadProj e d₀ p.2.2) - c_mid)) =
        (Q₀.map (fun p ↦ (p.1, p.2.1, basisHeadProj e d₀ p.2.2))).prod
          ((multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map
            (fun x ↦ B_W.toEuclideanLin x)) := by
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_ns.1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  let projZ_d₀ : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      MVObs dX dY d₀ := fun p ↦ (p.1, p.2.1, basisHeadProj e d₀ p.2.2)
  let Z_0 : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin d₀) := fun p ↦ basisHeadProj e d₀ p.2.2
  let Z_mid : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin k) :=
    fun p ↦ WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))
      (splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2))
  have hZ0_eq : ∀ p,
      WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))
        (splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2)) = Z_0 p :=
    fun p ↦ by
      apply WithLp.ofLp_injective; ext i
      simp [splitFinCLE, Z_0, inlL2, inrL2]
  have hZmid_apply : ∀ p (j : Fin k), (Z_mid p).ofLp j = ⟪p.2.2, e (d₀ + j)⟫_ℝ :=
    fun p j ↦ by simp [Z_mid, splitFinCLE, inlL2, inrL2]
  have hZ0_m : Measurable Z_0 :=
    (basisHeadProj e d₀).continuous.measurable.comp measurable_proj3
  have hZmid_m : Measurable Z_mid :=
    ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))).continuous.comp
      ((splitFinCLE d₀ k).continuous.comp (basisHeadProj e (d₀ + k)).continuous)).measurable.comp
      measurable_proj3
  let π_Z : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
      WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z)) →L[ℝ] H_Z :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dY)) H_Z ∘L
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX))
        (WithLp 2 (EuclideanSpace ℝ (Fin dY) × H_Z))
  have hZ_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) measurable_packJointHilbert hQ₀_ns.2
    π_Z (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      apply ContinuousLinearMap.ext; intro z; dsimp [π_Z]
      rw [ContinuousLinearMap.adjoint_comp, adjoint_sndL2, adjoint_sndL2]
      simp [inrL2]))
  have hZ_fn : (fun p ↦ π_Z (packJointHilbert p)) = fun p : _ × _ × H_Z ↦ p.2.2 := by
    funext p; simp [π_Z, packJointHilbert, inlL2, inrL2]
  rw [hZ_fn] at hZ_G_ker
  have : IsGaussian (Q₀.map fun p ↦ p.2.2) := hZ_G_ker.1
  have hZdk_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀)
    measurable_proj3 hZ_G_ker.2 (basisHeadProj e (d₀ + k))
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_basisHeadProj]; exact basisHeadProj_comp_basisHeadIncl e (d₀ + k)))
  have : IsGaussian (Q₀.map fun p ↦ basisHeadProj e (d₀ + k) p.2.2) := hZdk_G_ker.1
  have hZdk_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
      basisHeadProj e (d₀ + k) p.2.2) :=
    (basisHeadProj e (d₀ + k)).continuous.measurable.comp measurable_proj3
  let swapCLE : WithLp 2 (EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
      ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm)
  have hpair_mid_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀)
    hZdk_m hZdk_G_ker.2 ((splitFinCLE d₀ k).trans swapCLE).toContinuousLinearMap
    (ker_adjoint_cle_eq_bot ((splitFinCLE d₀ k).trans swapCLE))
  have hpair_mid_eq : (fun p ↦ ((splitFinCLE d₀ k).trans swapCLE).toContinuousLinearMap
      (basisHeadProj e (d₀ + k) p.2.2)) =
      fun p ↦ (inlL2 (Z_mid p) + inrL2 (Z_0 p) :
        WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀))) := by
    funext p
    apply (WithLp.equiv 2 _).injective; ext1
    · simp [swapCLE, Z_mid, inlL2, inrL2]
    · simpa [swapCLE, inlL2, inrL2] using hZ0_eq p
  rw [hpair_mid_eq] at hpair_mid_G_ker
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (Z_mid p) + inrL2 (Z_0 p) : _)) := hpair_mid_G_ker.1
  have hpair_mid_m : Measurable (fun p ↦
      (inlL2 (Z_mid p) + inrL2 (Z_0 p) :
        WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)))) :=
    (inlL2.continuous.measurable.comp hZmid_m).add (inrL2.continuous.measurable.comp hZ0_m)
  have hZ0_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀)
    measurable_proj3 hZ_G_ker.2 (basisHeadProj e d₀)
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_basisHeadProj]; exact basisHeadProj_comp_basisHeadIncl e d₀))
  obtain ⟨C_k, hCk, _, _⟩ := prop7_gaussian_condDistrib_finDim_general Q₀ hZmid_m hZ0_m
    hZ0_G_ker.2
  let c_mid : EuclideanSpace ℝ (Fin k) := Q₀[Z_mid] - C_k Q₀[Z_0]
  let W_k : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin k) :=
    fun p ↦ Z_mid p - C_k (Z_0 p) - c_mid
  have hWk_m : Measurable W_k := (hZmid_m.sub (C_k.continuous.measurable.comp hZ0_m)).sub
    measurable_const
  let resCLE : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)) :=
    ContinuousLinearEquiv.equivOfInverse
      (inlL2 ∘L (WithLp.fstL 2 ℝ _ _ - C_k ∘L WithLp.sndL 2 ℝ _ _) +
        inrL2 ∘L WithLp.sndL 2 ℝ _ _)
      (inlL2 ∘L (WithLp.fstL 2 ℝ _ _ + C_k ∘L WithLp.sndL 2 ℝ _ _) +
        inrL2 ∘L WithLp.sndL 2 ℝ _ _)
      (fun v ↦ by apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2])
      (fun v ↦ by apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2])
  have hWZ_G_ker := isGaussian_and_ker_covOp_affine (P := Q₀) hpair_mid_m
    hpair_mid_G_ker.2 resCLE.toContinuousLinearMap (-inlL2 c_mid)
    (ker_adjoint_cle_eq_bot resCLE)
  have hWZ_fn : (fun p ↦ resCLE.toContinuousLinearMap (inlL2 (Z_mid p) + inrL2 (Z_0 p)) +
      (-inlL2 c_mid)) =
      fun p ↦ (inlL2 (W_k p) + inrL2 (Z_0 p) : _) := by
    funext p; apply (WithLp.equiv 2 _).injective; ext1
    · simp [resCLE, W_k, inlL2, inrL2]; abel
    · simp [resCLE, inlL2, inrL2]
  rw [hWZ_fn] at hWZ_G_ker
  have : IsGaussian (Q₀.map fun p ↦ (inlL2 (W_k p) + inrL2 (Z_0 p) : _)) := hWZ_G_ker.1
  have hWZ_m : Measurable (fun p ↦
      (inlL2 (W_k p) + inrL2 (Z_0 p) :
        WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)))) :=
    (inlL2.continuous.measurable.comp hWk_m).add (inrL2.continuous.measurable.comp hZ0_m)
  have hWk_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hWZ_m
    hWZ_G_ker.2 (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)))
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_fstL2]; apply ContinuousLinearMap.ext; intro w; simp [inlL2]))
  have hWk_fn : (fun p ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))
      (inlL2 (W_k p) + inrL2 (Z_0 p))) = W_k := by
    funext p; simp [inlL2, inrL2]
  rw [hWk_fn] at hWk_G_ker
  let ν_W : Measure (EuclideanSpace ℝ (Fin k)) := Q₀.map W_k
  have : IsGaussian ν_W := hWk_G_ker.1
  have hSmz_lp : MemLp (fun p ↦ (inlL2 (Z_mid p) + inrL2 (Z_0 p) :
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)))) 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hpair_mid_m.aemeasurable).1
      IsGaussian.memLp_two_id
  have hWk_mean0 : ∫ w, w ∂ν_W = 0 := by
    change ∫ w, id w ∂(Q₀.map W_k) = 0
    rw [integral_map hWk_m.aemeasurable aestronglyMeasurable_id]
    have hZm_lp : MemLp Z_mid 2 Q₀ := memLp_of_inlL2_add_inrL2_left hSmz_lp
    have hZ0_lp : MemLp Z_0 2 Q₀ := memLp_of_inlL2_add_inrL2_right hSmz_lp
    have h1 : Integrable (fun p ↦ Z_mid p - C_k (Z_0 p)) Q₀ :=
      (hZm_lp.integrable one_le_two).sub (C_k.integrable_comp (hZ0_lp.integrable one_le_two))
    dsimp only [W_k, id_eq]
    rw [integral_sub h1 (integrable_const c_mid),
      integral_sub (hZm_lp.integrable one_le_two)
        (C_k.integrable_comp (hZ0_lp.integrable one_le_two)),
      C_k.integral_comp_comm (hZ0_lp.integrable one_le_two),
      integral_const, probReal_univ, one_smul]
    exact sub_self c_mid
  have hWk_lp0 : MemLp W_k 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hWk_m.aemeasurable).1
      (by change MemLp id 2 ν_W; exact IsGaussian.memLp_two_id)
  have hker_νW :
      LinearMap.ker (covOp ν_W (id : EuclideanSpace ℝ (Fin k) → _)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      ← covOp_eq_centeredCovarianceOperator hWk_lp0]
    exact hWk_G_ker.2
  obtain ⟨S_W, hSW_pd, hνW_eq⟩ := exists_multivariateGaussian_posDef_of_ker_covOp_eq_bot ν_W
    hker_νW
  rw [hWk_mean0] at hνW_eq
  obtain ⟨CW, hCW⟩ := hSW_pd.exists_generalLinearGroup_mul_transpose_eq
  let B_W : Matrix (Fin k) (Fin k) ℝ := CW
  have hBW_det : IsUnit B_W.det := (Matrix.isUnit_iff_isUnit_det B_W).1 CW.isUnit
  have hBW_map : (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map
      (fun x ↦ B_W.toEuclideanLin x) = ν_W := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian 0
      Matrix.PosDef.one.posSemidef B_W 0
    simp only [add_zero, map_zero, Matrix.mul_one] at h
    rw [h, hCW, hνW_eq]
  have hWk_ind : IndepFun W_k Z_0 Q₀ := by
    refine (prop5_gaussian_indep_iff_crossCov_zero Q₀ hWk_m hZ0_m).2 ?_
    let S_mz := fun p ↦ (inlL2 (Z_mid p) + inrL2 (Z_0 p) :
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀)))
    have haff := crossCovOp_affine hSmz_lp hSmz_lp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)) -
        C_k ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)))
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))) (-c_mid) 0
    have h1 : (fun p ↦ (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)) -
        C_k ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))) (S_mz p) +
        (-c_mid)) = W_k := by
      funext p; simp [S_mz, W_k, inlL2, inrL2]; abel
    have h2 : (fun p ↦ WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))
        (S_mz p) + 0) = Z_0 := by
      funext p; simp [S_mz, inlL2, inrL2]
    rw [h1, h2, adjoint_sndL2] at haff
    rw [haff, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
    have hc12 : WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)) ∘L
        crossCovOp Q₀ S_mz S_mz ∘L inrL2 = crossCovOp Q₀ Z_mid Z_0 := by
      have h := crossCovOp_affine hSmz_lp hSmz_lp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)))
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))) 0 0
      have hm1 : (fun p ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))
          (S_mz p) + 0) = Z_mid := by
        funext p; simp [S_mz, inlL2, inrL2]
      rw [hm1, h2, adjoint_sndL2] at h; exact h.symm
    have hc22 : WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)) ∘L
        crossCovOp Q₀ S_mz S_mz ∘L inrL2 = covOp Q₀ Z_0 := by
      have h := crossCovOp_affine hSmz_lp hSmz_lp
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀)))
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d₀))) 0 0
      rw [h2, adjoint_sndL2] at h; exact h.symm
    rw [hc12, hc22, hCk, sub_self]
  have hCI_Wk : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1)) W_k Z_0 := by
    let takeK : (ℕ → ℝ) → EuclideanSpace ℝ (Fin k) :=
      fun s ↦ WithLp.toLp 2 fun j : Fin k ↦ s j
    have htake_m : Measurable takeK :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (j : ℕ))
    have h1 := hCI_d₀.comp_right htake_m
    have hseq : (fun p ↦ takeK (fun m : ℕ ↦ ⟪p.2.2, e (d₀ + m)⟫_ℝ)) = Z_mid := by
      funext p; apply WithLp.ofLp_injective; ext j; exact (hZmid_apply p j).symm
    rw [hseq] at h1
    let eH0 : (Fin d₀ → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d₀) :=
      (EuclideanSpace.equiv (Fin d₀) ℝ).symm.toHomeomorph.toMeasurableEquiv
    have h2 : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1)) Z_mid Z_0 :=
      h1.of_mutual_cond eH0.measurable eH0.symm.measurable
        (fun p ↦ by ext i; exact basisHeadProj_apply_ofLp e d₀ p.2.2 i)
        (fun p ↦ funext fun i ↦ (basisHeadProj_apply_ofLp e d₀ p.2.2 i).symm)
    have hφY_m : Measurable
        (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀) ↦
          q.1 - C_k q.2 - c_mid) := by fun_prop
    exact condIndepRV_prod_self_comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hZmid_m hZ0_m h2
      (φX := fun q ↦ q.1)
      (φY := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d₀) ↦
        q.1 - C_k q.2 - c_mid)
      measurable_fst hφY_m (MeasurableEquiv.refl _)
  refine ⟨C_k, c_mid, B_W, hBW_det, ?_⟩
  rw [hBW_map]
  have h := map_prod_eq_prod_of_condIndepRV_of_indepFun
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hZ0_m hWk_m hCI_Wk hWk_ind
  let assoc : ((EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) ×
      EuclideanSpace ℝ (Fin d₀)) ≃ᵐ MVObs dX dY d₀ :=
    MeasurableEquiv.prodAssoc
  have h1 := congrArg (fun μ ↦ μ.map (Prod.map assoc id)) h
  rw [Measure.map_map (assoc.measurable.prodMap measurable_id)
    (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hZ0_m).prodMk hWk_m),
    ← Measure.map_prod_map _ _ assoc.measurable measurable_id, Measure.map_id,
    Measure.map_map assoc.measurable
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hZ0_m)] at h1
  exact h1

private theorem exists_zBasis_step_triangular_map {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {dX dY d₀ : ℕ} (k : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)}
    (hQ₀_ns : Q₀ ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z)
    (hCI_d₀ : CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1))
      (fun p (m : ℕ) ↦ ⟪p.2.2, e (d₀ + m)⟫_ℝ)
      (fun p (i : Fin d₀) ↦ ⟪p.2.2, e i⟫_ℝ))
    {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    {DX : Matrix (Fin dX) (Fin dX) ℝ} {DY : Matrix (Fin dY) (Fin dY) ℝ}
    {M₀ : Matrix (Fin dX ⊕ Fin dY) (Fin d₀) ℝ}
    {B₀ : Matrix (Fin d₀) (Fin d₀) ℝ}
    {μ₀ : EuclideanSpace ℝ (MVJointIdx dX dY d₀)}
    (hDX : IsUnit DX.det) (hDY : IsUnit DY.det) (hB₀ : IsUnit B₀.det)
    (hmap_Qd₀ : (mvSimpleAltLaw dX dY d₀ ρ).map (mvTriangularAffineMap DX DY M₀ B₀ μ₀) =
      Q₀.map (fun p ↦ (p.1, p.2.1, basisHeadProj e d₀ p.2.2))) :
    ∃ g_k : MVObs dX dY (d₀ + k) → MVObs dX dY (d₀ + k),
      Measurable g_k ∧
      (mvSimpleAltLaw dX dY (d₀ + k) ρ).map g_k =
        Q₀.map (fun p ↦ (p.1, p.2.1, basisHeadProj e (d₀ + k) p.2.2)) ∧
      ∀ P' ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY (d₀ + k))
          (mvSimpleAltLaw dX dY (d₀ + k) ρ),
        P'.map g_k ∈ marginalMatchedNullClass (mvNonsingularGaussianClass dX dY (d₀ + k))
          (Q₀.map (fun p ↦ (p.1, p.2.1, basisHeadProj e (d₀ + k) p.2.2))) := by
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  obtain ⟨C_k, c_mid, B_W, hBW_det, hprod_mid⟩ := exists_zBasis_step_residual e k hQ₀_ns hCI_d₀
  let projZ_d₀ : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      MVObs dX dY d₀ := fun p ↦ (p.1, p.2.1, basisHeadProj e d₀ p.2.2)
  let projZ_dk : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      MVObs dX dY (d₀ + k) := fun p ↦ (p.1, p.2.1, basisHeadProj e (d₀ + k) p.2.2)
  let Z_0 : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin d₀) := fun p ↦ basisHeadProj e d₀ p.2.2
  let Z_mid : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin k) :=
    fun p ↦ WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))
      (splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2))
  let W_k : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
      EuclideanSpace ℝ (Fin k) := fun p ↦ Z_mid p - C_k (Z_0 p) - c_mid
  have hZ0_m : Measurable Z_0 :=
    (basisHeadProj e d₀).continuous.measurable.comp measurable_proj3
  have hZmid_m : Measurable Z_mid :=
    ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))).continuous.comp
      ((splitFinCLE d₀ k).continuous.comp (basisHeadProj e (d₀ + k)).continuous)).measurable.comp
      measurable_proj3
  have hWk_m : Measurable W_k :=
    (hZmid_m.sub (C_k.continuous.measurable.comp hZ0_m)).sub measurable_const
  let MX₀ : Matrix (Fin dX) (Fin d₀) ℝ := M₀.submatrix Sum.inl id
  let MY₀ : Matrix (Fin dY) (Fin d₀) ℝ := M₀.submatrix Sum.inr id
  let μX₀ : EuclideanSpace ℝ (Fin dX) := (equivMVObs dX dY d₀ μ₀).1
  let μY₀ : EuclideanSpace ℝ (Fin dY) := (equivMVObs dX dY d₀ μ₀).2.1
  let μZ₀ : EuclideanSpace ℝ (Fin d₀) := (equivMVObs dX dY d₀ μ₀).2.2
  let E_Z := zStepZCLE C_k hB₀ hBW_det
  let π_u' : EuclideanSpace ℝ (Fin (d₀ + k)) →L[ℝ] EuclideanSpace ℝ (Fin d₀) :=
    WithLp.fstL 2 ℝ _ _ ∘L (splitFinCLE d₀ k).toContinuousLinearMap
  let E_gk := zStepObsCLE M₀ E_Z hDX hDY
  let c_Z : EuclideanSpace ℝ (Fin (d₀ + k)) :=
    (splitFinCLE d₀ k).symm (inlL2 μZ₀ + inrL2 (c_mid + C_k μZ₀))
  let c_gk : MVObs dX dY (d₀ + k) := (μX₀, μY₀, c_Z)
  let g_k : MVObs dX dY (d₀ + k) → MVObs dX dY (d₀ + k) := fun p ↦ E_gk p + c_gk
  have hgk_m : Measurable g_k := E_gk.continuous.measurable.add measurable_const
  let combineMid : MVObs dX dY d₀ × EuclideanSpace ℝ (Fin k) → MVObs dX dY (d₀ + k) :=
    fun qw ↦ (qw.1.1, qw.1.2.1,
      (splitFinCLE d₀ k).symm (inlL2 qw.1.2.2 + inrL2 (c_mid + C_k qw.1.2.2 + qw.2)))
  have hcomb_m : Measurable combineMid :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
        ((splitFinCLE d₀ k).symm.continuous.measurable.comp
          ((inlL2.continuous.measurable.comp
            (measurable_proj3.comp measurable_fst)).add
            (inrL2.continuous.measurable.comp
              ((measurable_const.add
                (C_k.continuous.measurable.comp
                  (measurable_proj3.comp measurable_fst))).add
                measurable_snd)))))
  let splitObs : MVObs dX dY (d₀ + k) → MVObs dX dY d₀ × EuclideanSpace ℝ (Fin k) :=
    fun p ↦ ((p.1, p.2.1, WithLp.toLp 2 fun i : Fin d₀ ↦ p.2.2.ofLp (Fin.castAdd k i)),
      WithLp.toLp 2 fun j : Fin k ↦ p.2.2.ofLp (Fin.natAdd d₀ j))
  have hgk_factor : g_k =
      combineMid ∘
        Prod.map (mvTriangularAffineMap DX DY M₀ B₀ μ₀) (fun w ↦ B_W.toEuclideanLin w) ∘
        splitObs := by
    funext ⟨x', y', z'⟩
    let u' : EuclideanSpace ℝ (Fin d₀) :=
      WithLp.toLp 2 fun i : Fin d₀ ↦ z'.ofLp (Fin.castAdd k i)
    let w' : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun j : Fin k ↦ z'.ofLp (Fin.natAdd d₀ j)
    have hπu : π_u' z' = u' := by
      apply WithLp.ofLp_injective; ext i; simp [π_u', splitFinCLE, u', inlL2, inrL2]
    have hπw : WithLp.sndL 2 ℝ _ _ (splitFinCLE d₀ k z') = w' := by
      apply WithLp.ofLp_injective; ext j; simp [splitFinCLE, w', inlL2, inrL2]
    have hf0_1 : (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).1 =
        DX.toEuclideanLin x' + MX₀.toEuclideanLin u' + μX₀ := by
      apply WithLp.ofLp_injective; ext i
      simp [MX₀, μX₀, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    have hf0_2 : (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).2.1 =
        DY.toEuclideanLin y' + MY₀.toEuclideanLin u' + μY₀ := by
      apply WithLp.ofLp_injective; ext j
      simp [MY₀, μY₀, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    have hf0_3 : (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).2.2 =
        B₀.toEuclideanLin u' + μZ₀ := by
      apply WithLp.ofLp_injective; ext i
      simp [μZ₀, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [g_k, E_gk, zStepObsCLE, c_gk, combineMid, splitObs, Function.comp_apply,
        Prod.map_apply, Prod.fst_add]
      change DX.toEuclideanLin x' + MX₀.toEuclideanLin (π_u' z') + μX₀ =
        (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).1
      rw [hπu, hf0_1]
    · dsimp only [g_k, E_gk, zStepObsCLE, c_gk, combineMid, splitObs, Function.comp_apply,
        Prod.map_apply, Prod.snd_add, Prod.fst_add]
      change DY.toEuclideanLin y' + MY₀.toEuclideanLin (π_u' z') + μY₀ =
        (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).2.1
      rw [hπu, hf0_2]
    · change E_Z z' + c_Z = (splitFinCLE d₀ k).symm
        (inlL2 (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).2.2 +
          inrL2 (c_mid + C_k (mvTriangularAffineMap DX DY M₀ B₀ μ₀ (x', y', u')).2.2 +
            B_W.toEuclideanLin w'))
      rw [hf0_3]
      dsimp only [E_Z, zStepZCLE, c_Z]
      change (splitFinCLE d₀ k).symm
          (inlL2 (B₀.toEuclideanLin (WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k z'))) +
            inrL2 (C_k (B₀.toEuclideanLin (WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k z'))) +
              B_W.toEuclideanLin (WithLp.sndL 2 ℝ _ _ (splitFinCLE d₀ k z')))) +
          (splitFinCLE d₀ k).symm (inlL2 μZ₀ + inrL2 (c_mid + C_k μZ₀)) = _
      have hfst_u : WithLp.fstL 2 ℝ _ _ (splitFinCLE d₀ k z') = u' := hπu
      rw [hfst_u, hπw, ← map_add (splitFinCLE d₀ k).symm]
      congr 1
      apply (WithLp.equiv 2 _).injective; ext1
      · simp [inlL2, inrL2]
      · simp [inlL2, inrL2, map_add]; abel
  have hmap_gk_alt : (mvSimpleAltLaw dX dY (d₀ + k) ρ).map g_k = Q₀.map projZ_dk := by
    have hsplit_m : Measurable splitObs := by
      refine Measurable.prodMk
        (Measurable.prodMk measurable_fst
          (Measurable.prodMk (measurable_fst.comp measurable_snd)
            ((PiLp.continuous_toLp 2 _).measurable.comp
              (measurable_pi_iff.2 fun i ↦
                ((PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ)
                  (Fin.castAdd k i)).measurable.comp measurable_proj3)))))
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.2 fun j ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin (d₀ + k) ↦ ℝ)
              (Fin.natAdd d₀ j)).measurable.comp measurable_proj3)))
    have hBW_m : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ B_W.toEuclideanLin w) :=
      B_W.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hprod_m : Measurable (Prod.map (mvTriangularAffineMap DX DY M₀ B₀ μ₀)
        (fun w ↦ B_W.toEuclideanLin w)) :=
      (measurable_mvTriangularAffineMap DX DY M₀ B₀ μ₀).prodMap hBW_m
    have hp_pair_m : Measurable
        (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z ↦
          ((p.1, p.2.1, basisHeadProj e d₀ p.2.2),
            WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d₀)) (EuclideanSpace ℝ (Fin k))
              (splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2)) -
              C_k (basisHeadProj e d₀ p.2.2) - c_mid)) :=
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hZ0_m)).prodMk hWk_m
    rw [hgk_factor, ← Measure.map_map hcomb_m (hprod_m.comp hsplit_m),
      ← Measure.map_map hprod_m hsplit_m,
      map_split_mvSimpleAltLaw dX dY d₀ k hρ0 hρ1,
      ← Measure.map_prod_map _ _ (measurable_mvTriangularAffineMap DX DY M₀ B₀ μ₀) hBW_m,
      hmap_Qd₀, ← hprod_mid,
      Measure.map_map hcomb_m hp_pair_m]
    congr 1; funext p
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (splitFinCLE d₀ k).symm
        (inlL2 (Z_0 p) + inrL2 (c_mid + C_k (Z_0 p) + (Z_mid p - C_k (Z_0 p) - c_mid))) =
      basisHeadProj e (d₀ + k) p.2.2
    have hsum : c_mid + C_k (Z_0 p) + (Z_mid p - C_k (Z_0 p) - c_mid) = Z_mid p := by abel
    rw [hsum]
    have hpair : inlL2 (Z_0 p) + inrL2 (Z_mid p) =
        splitFinCLE d₀ k (basisHeadProj e (d₀ + k) p.2.2) := by
      apply (WithLp.equiv 2 _).injective; ext1
      · apply WithLp.ofLp_injective; ext i
        simp [splitFinCLE, Z_0, inlL2, inrL2]
      · simp [Z_mid, inlL2, inrL2]
    rw [hpair, (splitFinCLE d₀ k).symm_apply_apply]
  let eZ_aff : EuclideanSpace ℝ (Fin (d₀ + k)) ≃ᵐ EuclideanSpace ℝ (Fin (d₀ + k)) :=
    (E_Z.toHomeomorph.trans (Homeomorph.addRight c_Z)).toMeasurableEquiv
  have hgk_tri : g_k = fun p : MVObs dX dY (d₀ + k) ↦
      (DX.toEuclideanLin p.1 + MX₀.toEuclideanLin (π_u' p.2.2) + μX₀,
        DY.toEuclideanLin p.2.1 + MY₀.toEuclideanLin (π_u' p.2.2) + μY₀,
        eZ_aff p.2.2) := by
    funext ⟨x, y, z⟩
    dsimp only [g_k, E_gk, zStepObsCLE, c_gk, eZ_aff, Prod.fst_add, Prod.snd_add]
    rfl
  refine ⟨g_k, hgk_m, hmap_gk_alt, fun P' hP' ↦ ?_⟩
  rw [mem_marginalMatchedNullClass] at hP' ⊢
  have hP'_hilb : P' ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY))
      (EuclideanSpace ℝ (Fin (d₀ + k))) := by
    rw [hilbertNonsingularGaussianClass_euclidean_eq]
    exact hP'.1.1
  have : IsProbabilityMeasure P' :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP'_hilb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hilbertNonsingularGaussianClass_euclidean_eq]
    exact map_affine_mem_hilbertNonsingularGaussianClass hP'_hilb E_gk c_gk
  · rw [hgk_tri]
    exact isCondIndepLaw_map_triangular hP'.1.2
      (φX := fun q ↦ DX.toEuclideanLin q.1 + MX₀.toEuclideanLin (π_u' q.2) + μX₀)
      (φY := fun q ↦ DY.toEuclideanLin q.1 + MY₀.toEuclideanLin (π_u' q.2) + μY₀)
      (by fun_prop) (by fun_prop) eZ_aff
  · rw [← hmap_gk_alt,
      Measure.map_map measurable_proj3 hgk_m,
      Measure.map_map measurable_proj3 hgk_m]
    have hcomp : ((fun p : MVObs dX dY (d₀ + k) ↦ p.2.2) ∘ g_k) =
        eZ_aff ∘ (fun p : MVObs dX dY (d₀ + k) ↦ p.2.2) := by rw [hgk_tri]; rfl
    rw [hcomp, ← Measure.map_map eZ_aff.measurable measurable_proj3,
      ← Measure.map_map eZ_aff.measurable measurable_proj3, hP'.2]

/-- **Shared $Z$-Basis Gaussian Hardness Engine (`article.tex:1975–1996, 2052–2054`)**:
Suppose $Q_0$ is a non-singular Gaussian alternative on $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y}
\times H_Z$, `e : HilbertBasis ℕ ℝ H_Z`, and $(X, Y) \perp\!\!\!\perp_{Q_0} Z_{\ge d} \mid Z_{< d}$
for all $d \ge r_0$. Then for every target family `P_sub` containing all non-singular Gaussian laws
that admit bounded $Z$-regressions and a finite basis-tail conditional independence cutoff along
`e`, every $n$-sample test $\psi$ of size $\le \alpha$ over $\mathcal{P}_0^{Q_0}(\mathrm{P\_sub})$
has power at most $\alpha$ against $Q_0^{\otimes n}$. -/
theorem hardness_of_z_basis_tail_condIndep {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) {dX dY r₀ : ℕ}
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z)}
    (hQ₀ : Q₀ ∈ altClass
      (hilbertNonsingularGaussianClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z))
    (hCI_tail : ∀ {d : ℕ}, r₀ ≤ d →
      CondIndepRV Q₀ (fun p ↦ (p.1, p.2.1))
        (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
        (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ))
    {P_sub : Set (Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z))}
    (hP_sub : ∀ P ∈ hilbertNonsingularGaussianClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) H_Z,
      (∃ (BX : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dX))
          (BY : H_Z →L[ℝ] EuclideanSpace ℝ (Fin dY)),
        BX ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
        BY ∘L covOp P (fun p ↦ p.2.2) = crossCovOp P (fun p ↦ p.2.1) (fun p ↦ p.2.2)) →
      (∃ d : ℕ, CondIndepRV P (fun p ↦ (p.1, p.2.1))
        (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
        (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ)) →
      P ∈ P_sub)
    (n : ℕ)
    {ψ : (Fin n → EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) → ℝ}
    (hψ : IsTestFunction ψ) {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass P_sub Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n Q₀) ψ ≤ α := by
  let d₀ : ℕ := max r₀ 1
  have hd₀_r : r₀ ≤ d₀ := le_max_left r₀ 1
  obtain ⟨ν₀, lift₀, _, _, hQd₀_alt, _, _⟩ :=
    exists_zBasis_cutoff_lift e dX dY d₀ hQ₀ (hCI_tail hd₀_r)
  obtain ⟨ρ, DX, DY, M₀, B₀, μ₀, hρ0, hρ1, _, ⟨i₀, hi₀⟩, hDX, hDY, hB₀, hmap_Qd₀, _, _⟩ :=
    lemma3_exists_triangular_reduction hQd₀_alt
  have hr_pos : 0 < min dX dY := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  have hQ₀_ns := (mem_altClass.1 hQ₀).1
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_ns.1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  have hbound_k : ∀ k : ℕ, min dX dY ≤ d₀ + k →
      rejectionProb (iidSampleLaw n Q₀) ψ ≤
        α + (1 / 2 : ℝ) * Real.sqrt
          (-1 + ∏ i : Fin (min dX dY),
            simpleGaussianChiSqPlusOne n ((d₀ + k) / min dX dY) (ρ i)) := by
    intro k hrZ_k
    have hdk_r : r₀ ≤ d₀ + k := hd₀_r.trans (Nat.le_add_right d₀ k)
    obtain ⟨ν_k, lift_k, hνk_prob, hlift_k_m, _, hlift_Qdk, hlift_null_k⟩ :=
      exists_zBasis_cutoff_lift e dX dY (d₀ + k) hQ₀ (hCI_tail hdk_r)
    have : IsProbabilityMeasure ν_k := hνk_prob
    obtain ⟨ψ_k, hψ_k, hrej_k⟩ := exists_averaged_test_of_lift n ν_k hlift_k_m hψ
    let projZ_dk : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) × H_Z) →
        MVObs dX dY (d₀ + k) := fun p ↦ (p.1, p.2.1, basisHeadProj e (d₀ + k) p.2.2)
    obtain ⟨g_k, hgk_m, hmap_gk_alt, hgk_null⟩ :=
      exists_zBasis_step_triangular_map e k hQ₀_ns (hCI_tail hd₀_r) hρ0 hρ1 hDX hDY hB₀ hmap_Qd₀
    let Gn : (Fin n → MVObs dX dY (d₀ + k)) → (Fin n → MVObs dX dY (d₀ + k)) :=
      fun w t ↦ g_k (w t)
    have hGn_m : Measurable Gn :=
      measurable_pi_iff.2 fun t ↦ hgk_m.comp (measurable_pi_apply t)
    let ψ_simple : (Fin n → MVObs dX dY (d₀ + k)) → ℝ := ψ_k ∘ Gn
    have hψk_iff := (isTestFunction_iff ψ_k).1 hψ_k
    have hψ_simple : IsTestFunction ψ_simple :=
      (isTestFunction_iff ψ_simple).2 ⟨hψk_iff.1.comp hGn_m, fun w ↦ hψk_iff.2 (Gn w)⟩
    have hrej_gn : ∀ (P' : Measure (MVObs dX dY (d₀ + k))) [IsProbabilityMeasure P'],
        rejectionProb (iidSampleLaw n P') ψ_simple =
          rejectionProb (iidSampleLaw n (P'.map g_k)) ψ_k := by
      intro P' _
      have : IsProbabilityMeasure (P'.map g_k) :=
        (Measure.isProbabilityMeasure_map_iff hgk_m.aemeasurable).2 inferInstance
      have hmap_n : (iidSampleLaw n P').map Gn = iidSampleLaw n (P'.map g_k) := by
        rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
        exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hgk_m, rfl⟩).map_eq
      rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmap_n,
        integral_map hGn_m.aemeasurable hψk_iff.1.aestronglyMeasurable]
      rfl
    have : IsProbabilityMeasure (mvSimpleAltLaw dX dY (d₀ + k) ρ) := by
      rw [mvSimpleAltLaw_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY (d₀ + k)).continuous.measurable.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (Q₀.map projZ_dk) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((basisHeadProj e (d₀ + k)).continuous.measurable.comp
              (measurable_snd.comp measurable_snd)))).aemeasurable).2 inferInstance
    have hpow_eq : rejectionProb (iidSampleLaw n Q₀) ψ =
        rejectionProb (iidSampleLaw n (mvSimpleAltLaw dX dY (d₀ + k) ρ)) ψ_simple := by
      rw [hrej_gn (mvSimpleAltLaw dX dY (d₀ + k) ρ), hmap_gk_alt, hrej_k (Q₀.map projZ_dk),
        hlift_Qdk]
    rw [hpow_eq]
    refine thm7_gaussian_multivariate_power_bound n dX dY (d₀ + k) hr_pos hrZ_k hρ0 hρ1
      hψ_simple fun P' hP' ↦ ?_
    rw [mem_marginalMatchedNullClass] at hP'
    have hP'_hilb : P' ∈ hilbertNonsingularGaussianClass _ _ _ := by
      rw [hilbertNonsingularGaussianClass_euclidean_eq]; exact hP'.1.1
    have : IsProbabilityMeasure P' :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP'_hilb
    have hgk_P' := hgk_null P' (mem_marginalMatchedNullClass.2 hP')
    rw [mem_marginalMatchedNullClass] at hgk_P'
    have hgk_hilb : P'.map g_k ∈ hilbertNonsingularGaussianClass _ _ _ := by
      rw [hilbertNonsingularGaussianClass_euclidean_eq]; exact hgk_P'.1.1
    have : IsProbabilityMeasure (P'.map g_k) :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hgk_hilb
    rw [hrej_gn P', hrej_k (P'.map g_k)]
    obtain ⟨hPl_mm, hPl_reg, hPl_ci⟩ :=
      hlift_null_k (P'.map g_k) (mem_marginalMatchedNullClass.2 hgk_P')
    rw [mem_marginalMatchedNullClass] at hPl_mm
    exact hsize _ (mem_marginalMatchedNullClass.2
      ⟨⟨hP_sub _ hPl_mm.1.1 hPl_reg ⟨d₀ + k, hPl_ci⟩, hPl_mm.1.2⟩, hPl_mm.2⟩)
  have htend_dZ := thm7_power_bound_tendsto_size n dX dY hr_pos hρ0 hρ1 α
  have htend_add : Tendsto (fun k : ℕ ↦ d₀ + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ hk.trans (Nat.le_add_left k d₀)⟩
  have htend_k : Tendsto
      (fun k : ℕ ↦ α + (1 / 2 : ℝ) * Real.sqrt
        (-1 + ∏ i : Fin (min dX dY),
          simpleGaussianChiSqPlusOne n ((d₀ + k) / min dX dY) (ρ i)))
      atTop (𝓝 α) :=
    htend_dZ.comp htend_add
  refine ge_of_tendsto htend_k ?_
  filter_upwards [Filter.eventually_ge_atTop (min dX dY)] with k hk
  exact hbound_k k (hk.trans (Nat.le_add_left k d₀))


/-! ## 2. Proposition 1: Hardness Under Known Basis with Finite-Tail Conditional Independence -/

/-- The model family $\mathcal{P}$ of **Proposition 1** (`article.tex:647–652`): jointly Gaussian
distributions for $(X, Y, Z) \in \mathbb{R} \times \mathbb{R} \times H_Z$ with injective joint
covariance operator and finite-cutoff conditional independence
$(X, Y) \perp\!\!\!\perp (Z_{r + k})_{k \in \mathbb{N}} \mid (Z_0, \dots, Z_{r-1})$ along the fixed
orthonormal basis `e : HilbertBasis ℕ ℝ H_Z`, where $Z_k = \langle e_k, Z \rangle$. -/
@[expose]
def sparseBasisGaussianClass {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [MeasurableSpace H_Z] (e : HilbertBasis ℕ ℝ H_Z) :
    Set (Measure (ℝ × ℝ × H_Z)) :=
  {P ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z |
    ∃ r : ℕ, CondIndepRV P (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪e (r + k), p.2.2⟫_ℝ)
      (fun p (i : Fin r) ↦ ⟪e i, p.2.2⟫_ℝ)}

@[simp]
theorem mem_sparseBasisGaussianClass {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [MeasurableSpace H_Z] (e : HilbertBasis ℕ ℝ H_Z) {P : Measure (ℝ × ℝ × H_Z)} :
    P ∈ sparseBasisGaussianClass e ↔
      P ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z ∧
        ∃ r : ℕ, CondIndepRV P (fun p ↦ (p.1, p.2.1))
          (fun p (k : ℕ) ↦ ⟪e (r + k), p.2.2⟫_ℝ)
          (fun p (i : Fin r) ↦ ⟪e i, p.2.2⟫_ℝ) :=
  Iff.rfl

private noncomputable def realToE1CLE : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 fun _ : Fin 1 ↦ x
  map_add' _ _ := by apply WithLp.ofLp_injective; ext; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext; rfl
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by apply WithLp.ofLp_injective; ext i; fin_cases i; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- **Proposition 1
(`prop:gaussian-conditional-independence-testing-is-hard-when-dependence-is-never-in-tail`,
`article.tex:647–652, 2052–2054`)**: Let $H_Z$ be a separable Hilbert space with orthonormal basis
`e : HilbertBasis ℕ ℝ H_Z`, and let $\mathcal{P} = \mathrm{sparseBasisGaussianClass}\;e$ be the
family of non-singular Gaussian distributions on $\mathbb{R} \times \mathbb{R} \times H_Z$
satisfying $(X, Y) \perp\!\!\!\perp (Z_{r+k})_{k \in \mathbb{N}} \mid (Z_0, \dots, Z_{r-1})$ for
some (unknown) $r \in \mathbb{N}$. For any alternative $Q_0 \in \mathrm{altClass}\;\mathcal{P}$,
any sample size $n \in \mathbb{N}$, and any measurable test $\psi_n : (\mathrm{Fin}\;n \to
\mathbb{R} \times \mathbb{R} \times H_Z) \to \mathbb{R}$ taking values in $[0, 1]$, the power of
$\psi_n$ against $Q_0^{\otimes n}$ is at most its size over $\mathcal{P}_0^{Q_0}$:
\[
  \mathbb{E}_{Q_0^{\otimes n}}[\psi_n] \le
    \sup_{P_0 \in \mathcal{P}_0^{Q_0}} \mathbb{E}_{P_0^{\otimes n}}[\psi_n].
\] -/
theorem prop1_hardness_sparse_basis_dependence {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (n : ℕ)
    {Q₀ : Measure (ℝ × ℝ × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (sparseBasisGaussianClass e))
    {ψ : (Fin n → ℝ × ℝ × H_Z) → ℝ} (hψ : IsTestFunction ψ) :
    rejectionProb (iidSampleLaw n Q₀) ψ ≤
      testSize (iidSampleLaw n '' marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀) ψ := by
  let α : ℝ :=
    testSize (iidSampleLaw n '' marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀) ψ
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  have hbdd : BddAbove (Set.range fun ν :
      ↥(iidSampleLaw n '' marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀) ↦
        rejectionProb ν.1 ψ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨_, P, hP, rfl⟩, rfl⟩
    rw [mem_marginalMatchedNullClass, mem_sparseBasisGaussianClass] at hP
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP.1.1.1
    dsimp only
    rw [rejectionProb_eq_integral]
    calc ∫ x, ψ x ∂iidSampleLaw n P
        ≤ ∫ _, (1 : ℝ) ∂iidSampleLaw n P :=
          integral_mono_of_nonneg (Eventually.of_forall fun s ↦ (hψ_iff.2 s).1)
            (integrable_const 1) (Eventually.of_forall fun s ↦ (hψ_iff.2 s).2)
      _ = 1 := by simp
  have hsize : ∀ P₀ ∈ marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α := fun P₀ hP₀ ↦ by
    dsimp only [α, testSize]
    exact le_ciSup_of_le hbdd ⟨iidSampleLaw n P₀, P₀, hP₀, rfl⟩ le_rfl
  let E_tr : (ℝ × ℝ × H_Z) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z) :=
    realToE1CLE.prodCongr (realToE1CLE.prodCongr (ContinuousLinearEquiv.refl ℝ H_Z))
  rcases mem_altClass.1 hQ₀ with ⟨hQ₀_sp, hQ₀_not_ci⟩
  rcases (mem_sparseBasisGaussianClass e).1 hQ₀_sp with ⟨hQ₀_ns, r₀, hQ₀_ci_r₀⟩
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  let Q₁ := Q₀.map E_tr
  have : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff E_tr.continuous.measurable.aemeasurable).2 inferInstance
  have hQ₁_ns : Q₁ ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) H_Z := by
    simpa only [add_zero] using map_affine_mem_hilbertNonsingularGaussianClass hQ₀_ns E_tr 0
  have hQ₁_back : Q₁.map E_tr.symm = Q₀ := by
    dsimp only [Q₁]
    rw [Measure.map_map E_tr.symm.continuous.measurable E_tr.continuous.measurable]
    have hcomp : (E_tr.symm ∘ E_tr) = id := by funext p; exact E_tr.symm_apply_apply p
    rw [hcomp, Measure.map_id]
  have hQ₁_not_ci : ¬ IsCondIndepLaw Q₁ := by
    intro hci₁
    have hci₀ := isCondIndepLaw_map_triangular hci₁
      (φX := fun q ↦ realToE1CLE.symm q.1)
      (φY := fun q ↦ realToE1CLE.symm q.1)
      (realToE1CLE.symm.continuous.measurable.comp measurable_fst)
      (realToE1CLE.symm.continuous.measurable.comp measurable_fst)
      (MeasurableEquiv.refl H_Z)
    change IsCondIndepLaw (Q₁.map E_tr.symm) at hci₀
    rw [hQ₁_back] at hci₀
    exact hQ₀_not_ci hci₀
  have hQ₁_ci_r₀ : CondIndepRV Q₁ (fun p ↦ (p.1, p.2.1))
      (fun p (k : ℕ) ↦ ⟪p.2.2, e (r₀ + k)⟫_ℝ)
      (fun p (i : Fin r₀) ↦ ⟪p.2.2, e i⟫_ℝ) := by
    have hcomm1 : (fun p : ℝ × ℝ × H_Z ↦ fun k : ℕ ↦ ⟪e (r₀ + k), p.2.2⟫_ℝ) =
        fun p (k : ℕ) ↦ ⟪p.2.2, e (r₀ + k)⟫_ℝ := by
      ext p k; exact real_inner_comm _ _
    have hcomm2 : (fun p : ℝ × ℝ × H_Z ↦ fun i : Fin r₀ ↦ ⟪e i, p.2.2⟫_ℝ) =
        fun p (i : Fin r₀) ↦ ⟪p.2.2, e i⟫_ℝ := by
      ext p i; exact real_inner_comm _ _
    rw [hcomm1, hcomm2] at hQ₀_ci_r₀
    have hcomp := hQ₀_ci_r₀.comp_left
      (realToE1CLE.continuous.measurable.prodMap realToE1CLE.continuous.measurable)
    let m1 : Measurable
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    let m2 : Measurable
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z ↦
          fun k : ℕ ↦ ⟪p.2.2, e (r₀ + k)⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd)
    let m3 : Measurable
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z ↦
          fun i : Fin r₀ ↦ ⟪p.2.2, e i⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd)
    rw [← isCondIndepLaw_map_iff m1 m2 m3]
    dsimp only [Q₁]
    rw [Measure.map_map (m1.prodMk (m2.prodMk m3)) E_tr.continuous.measurable]
    exact (isCondIndepLaw_map_iff
      ((realToE1CLE.continuous.measurable.comp measurable_fst).prodMk
        (realToE1CLE.continuous.measurable.comp (measurable_fst.comp measurable_snd)))
      (Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd))
      (Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd))).2 hcomp
  have hQ₁_tail : ∀ {d : ℕ}, r₀ ≤ d →
      CondIndepRV Q₁ (fun p ↦ (p.1, p.2.1))
        (fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ)
        (fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ) := fun hd ↦
    condIndepRV_basis_ge_of_le_simple
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) e hd hQ₁_ci_r₀
  let P_sub1 : Set (Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z)) :=
    {P₁ | P₁.map E_tr.symm ∈ sparseBasisGaussianClass e}
  let En_inv : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z) →
      (Fin n → ℝ × ℝ × H_Z) := fun w t ↦ E_tr.symm (w t)
  have hEn_inv_m : Measurable En_inv :=
    measurable_pi_iff.2 fun t ↦ E_tr.symm.continuous.measurable.comp (measurable_pi_apply t)
  let ψ₁ : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z) → ℝ :=
    ψ ∘ En_inv
  have hψ₁ : IsTestFunction ψ₁ :=
    (isTestFunction_iff ψ₁).2 ⟨hψ_iff.1.comp hEn_inv_m, fun w ↦ hψ_iff.2 (En_inv w)⟩
  have hrej_tr : ∀ (P₁ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × H_Z))
      [IsProbabilityMeasure P₁],
      rejectionProb (iidSampleLaw n P₁) ψ₁ =
        rejectionProb (iidSampleLaw n (P₁.map E_tr.symm)) ψ := by
    intro P₁ _
    have : IsProbabilityMeasure (P₁.map E_tr.symm) :=
      (Measure.isProbabilityMeasure_map_iff E_tr.symm.continuous.measurable.aemeasurable).2
        inferInstance
    have hmap_n : (iidSampleLaw n P₁).map En_inv = iidSampleLaw n (P₁.map E_tr.symm) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      exact (MeasureTheory.measurePreserving_pi _ _
        fun _ ↦ ⟨E_tr.symm.continuous.measurable, rfl⟩).map_eq
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral, ← hmap_n,
      integral_map hEn_inv_m.aemeasurable hψ_iff.1.aestronglyMeasurable]
    rfl
  have hpow_eq : rejectionProb (iidSampleLaw n Q₀) ψ = rejectionProb (iidSampleLaw n Q₁) ψ₁ := by
    rw [hrej_tr Q₁, hQ₁_back]
  rw [hpow_eq]
  refine hardness_of_z_basis_tail_condIndep e (mem_altClass.2 ⟨hQ₁_ns, hQ₁_not_ci⟩) hQ₁_tail
    (P_sub := P_sub1) ?_ n hψ₁ ?_
  · intro P₁ hP₁_ns _ ⟨d, hP₁_ci⟩
    have : IsProbabilityMeasure P₁ :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP₁_ns
    change P₁.map E_tr.symm ∈ sparseBasisGaussianClass e
    refine ⟨by simpa only [add_zero] using
      map_affine_mem_hilbertNonsingularGaussianClass hP₁_ns E_tr.symm 0, d, ?_⟩
    have hcomm1 : (fun p : ℝ × ℝ × H_Z ↦ fun k : ℕ ↦ ⟪e (d + k), p.2.2⟫_ℝ) =
        fun p (k : ℕ) ↦ ⟪p.2.2, e (d + k)⟫_ℝ := by
      ext p k; exact real_inner_comm _ _
    have hcomm2 : (fun p : ℝ × ℝ × H_Z ↦ fun i : Fin d ↦ ⟪e i, p.2.2⟫_ℝ) =
        fun p (i : Fin d) ↦ ⟪p.2.2, e i⟫_ℝ := by
      ext p i; exact real_inner_comm _ _
    rw [hcomm1, hcomm2]
    have hcomp := hP₁_ci.comp_left
      (realToE1CLE.symm.continuous.measurable.prodMap realToE1CLE.symm.continuous.measurable)
    let m1 : Measurable (fun p : ℝ × ℝ × H_Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    let m2 : Measurable (fun p : ℝ × ℝ × H_Z ↦ fun k : ℕ ↦ ⟪p.2.2, e (d + k)⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd)
    let m3 : Measurable (fun p : ℝ × ℝ × H_Z ↦ fun i : Fin d ↦ ⟪p.2.2, e i⟫_ℝ) :=
      Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd)
    rw [← isCondIndepLaw_map_iff m1 m2 m3,
      Measure.map_map (m1.prodMk (m2.prodMk m3)) E_tr.symm.continuous.measurable]
    exact (isCondIndepLaw_map_iff
      ((realToE1CLE.symm.continuous.measurable.comp measurable_fst).prodMk
        (realToE1CLE.symm.continuous.measurable.comp (measurable_fst.comp measurable_snd)))
      (Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd))
      (Measurable.of_eval fun _ ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp measurable_snd))).2 hcomp
  · intro P₁ hP₁
    rw [mem_marginalMatchedNullClass] at hP₁
    have hP₁_back_sp : P₁.map E_tr.symm ∈ sparseBasisGaussianClass e := hP₁.1.1
    rw [mem_sparseBasisGaussianClass] at hP₁_back_sp
    have hP₁_ns : P₁ ∈ hilbertNonsingularGaussianClass _ _ _ := by
      have h0 : (P₁.map E_tr.symm).map E_tr = P₁ := by
        rw [Measure.map_map E_tr.continuous.measurable E_tr.symm.continuous.measurable]
        have hc : (E_tr ∘ E_tr.symm) = id := by funext p; exact E_tr.apply_symm_apply p
        rw [hc, Measure.map_id]
      rw [← h0]
      simpa only [add_zero] using
        map_affine_mem_hilbertNonsingularGaussianClass hP₁_back_sp.1 E_tr 0
    have : IsProbabilityMeasure P₁ :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP₁_ns
    rw [hrej_tr P₁]
    refine hsize (P₁.map E_tr.symm) (mem_marginalMatchedNullClass.2
      ⟨⟨(mem_sparseBasisGaussianClass e).2 hP₁_back_sp, ?_⟩, ?_⟩)
    · exact isCondIndepLaw_map_triangular hP₁.1.2
        (φX := fun q ↦ realToE1CLE.symm q.1)
        (φY := fun q ↦ realToE1CLE.symm q.1)
        (realToE1CLE.symm.continuous.measurable.comp measurable_fst)
        (realToE1CLE.symm.continuous.measurable.comp measurable_fst)
        (MeasurableEquiv.refl H_Z)
    · rw [Measure.map_map measurable_proj3
        E_tr.symm.continuous.measurable, ← hQ₁_back,
        Measure.map_map measurable_proj3 E_tr.symm.continuous.measurable]
      exact hP₁.2

/-- Binary $\{0, 1\}$-valued corollary of **Proposition 1 (`article.tex:650`)**:
$\mathbb{P}_Q(\psi_n = 1) \le \sup_{P \in \mathcal{P}_0^Q} \mathbb{P}_P(\psi_n = 1)$. -/
theorem prop1_hardness_sparse_basis_dependence_prob {H_Z : Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (e : HilbertBasis ℕ ℝ H_Z) (n : ℕ)
    {Q₀ : Measure (ℝ × ℝ × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (sparseBasisGaussianClass e))
    {ψ : (Fin n → ℝ × ℝ × H_Z) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bin : ∀ s, ψ s = 0 ∨ ψ s = 1) :
    (iidSampleLaw n Q₀).real {s | ψ s = 1} ≤
      ⨆ P₀ : marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀,
        (iidSampleLaw n P₀.1).real {s | ψ s = 1} := by
  have hR : MeasurableSet {s | ψ s = 1} := hψ_meas (measurableSet_singleton 1)
  have hψ_eq : ψ = ({s | ψ s = 1}).indicator fun _ ↦ (1 : ℝ) := by
    ext s
    rcases hψ_bin s with h0 | h1
    · simp [h0]
    · simp [h1]
  have hψ_test : IsTestFunction ψ := by
    rw [isTestFunction_iff]
    refine ⟨hψ_meas, fun s ↦ ?_⟩
    rcases hψ_bin s with h0 | h1
    · simp [h0]
    · simp [h1]
  have hQ₀_ns : Q₀ ∈ hilbertNonsingularGaussianClass ℝ ℝ H_Z :=
    ((mem_sparseBasisGaussianClass e).1 (mem_altClass.1 hQ₀).1).1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  have hmain := prop1_hardness_sparse_basis_dependence e n hQ₀ hψ_test
  have hQ_rej : rejectionProb (iidSampleLaw n Q₀) ψ =
      (iidSampleLaw n Q₀).real {s | ψ s = 1} := by
    conv_lhs => rw [hψ_eq]
    exact rejectionProb_indicator (iidSampleLaw n Q₀) hR
  rw [hQ_rej] at hmain
  refine hmain.trans ?_
  unfold testSize
  have hbdd : BddAbove (Set.range fun P₀ :
      marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀ ↦
        (iidSampleLaw n P₀.1).real {s | ψ s = 1}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    rw [mem_marginalMatchedNullClass, mem_sparseBasisGaussianClass] at hP
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP.1.1.1
    exact measureReal_le_one
  by_cases hne :
      Nonempty ↥(iidSampleLaw n '' marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀)
  · refine ciSup_le fun ⟨_, P, hP, rfl⟩ ↦ ?_
    have hP' := hP
    rw [mem_marginalMatchedNullClass, mem_sparseBasisGaussianClass] at hP'
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP'.1.1.1
    have hP_rej : rejectionProb (iidSampleLaw n P) ψ =
        (iidSampleLaw n P).real {s | ψ s = 1} := by
      conv_lhs => rw [hψ_eq]
      exact rejectionProb_indicator (iidSampleLaw n P) hR
    dsimp only
    rw [hP_rej]
    exact le_ciSup_of_le hbdd ⟨P, hP⟩ le_rfl
  · have : IsEmpty
        ↥(iidSampleLaw n '' marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀) :=
      not_nonempty_iff.1 hne
    rw [Real.iSup_of_isEmpty]
    have : IsEmpty (marginalMatchedNullClass (sparseBasisGaussianClass e) Q₀) :=
      ⟨fun ⟨P, hP⟩ ↦ hne ⟨⟨iidSampleLaw n P, P, hP, rfl⟩⟩⟩
    rw [Real.iSup_of_isEmpty]

end Papers.arxiv_2101_07108
