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

public import Papers.arxiv_2101_07108.GaussianFLMClass

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic

/-!
# Infinite-Dimensional $Y$-Projection Reduction for Theorem 1

Formalization of `thm1_euclideanX_infiniteY_hard`, the Lemma 5 $Y$-head/tail projection and
orthogonalized residual-lifting step reducing infinite-dimensional $H_Y$ to **Theorem 8** in the
proof of **Theorem 1** (`article.tex:2034–2048`) of Lundborg, Shah, and Peters (2021/2022)
(`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

private noncomputable def equivPairFin (dX d1 : ℕ) :
    (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin dX ⊕ Fin d1) where
  toFun p := WithLp.toLp 2 (Sum.elim (WithLp.ofLp p.1) (WithLp.ofLp p.2))
  invFun v := (WithLp.toLp 2 fun i ↦ v (Sum.inl i), WithLp.toLp 2 fun j ↦ v (Sum.inr j))
  map_add' _ _ := by apply WithLp.ofLp_injective; ext (_ | _) <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext (_ | _) <;> rfl
  left_inv p := by
    rcases p with ⟨_, _⟩
    refine Prod.ext ?_ ?_ <;> (apply WithLp.ofLp_injective; rfl)
  right_inv v := by apply WithLp.ofLp_injective; ext (_ | _) <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    rcases s with i | j
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  continuous_invFun :=
    Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ _))

private noncomputable def packXYFlat (dX d1 : ℕ) (H_Z : Type*)
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] :
    (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) :=
  ((ContinuousLinearEquiv.prodAssoc ℝ
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z).symm.trans
    ((equivPairFin dX d1).prodCongr (ContinuousLinearEquiv.refl ℝ H_Z))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin dX ⊕ Fin d1)) H_Z).symm

private noncomputable def yBasisProdCLE {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) :
    ((EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) where
  toFun qr :=
    (qr.1.1,
      (basisHeadIncl eY d1 + basisTailShiftIncl eY d1 ∘L M_Y) qr.1.2.1 +
        (basisTailShiftIncl eY d1 ∘L
          (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) ∘L BY₀) qr.1.2.2 +
        basisTailShiftIncl eY d1 qr.2,
      qr.1.2.2)
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
  invFun p :=
    ((p.1, basisHeadProj eY d1 p.2.1, p.2.2),
      (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) (p.2.1 - BY₀ p.2.2))
  left_inv := fun ⟨⟨x, u, z⟩, r⟩ ↦ by
    have h1 : basisHeadProj eY d1 (basisHeadIncl eY d1 u) = u :=
      DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl eY d1) u
    have h2 : ∀ v, basisHeadProj eY d1 (basisTailShiftIncl eY d1 v) = 0 := fun v ↦
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl eY d1) v
    have h3 : basisTailShiftProj eY d1 (basisHeadIncl eY d1 u) = 0 :=
      DFunLike.congr_fun (basisTailShiftProj_comp_basisHeadIncl eY d1) u
    have h4 : ∀ v, basisTailShiftProj eY d1 (basisTailShiftIncl eY d1 v) = v := fun v ↦
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl eY d1) v
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_
    · dsimp only
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        map_add, h1, h2, add_zero]
    · dsimp only
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.comp_apply, map_add, map_sub, map_zero, h1, h2, h3, h4]
      abel
  right_inv := fun ⟨x, y, z⟩ ↦ by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only [ContinuousLinearMap.comp_apply, add_apply,
      sub_apply]
    have hsum : basisTailShiftIncl eY d1 (M_Y (basisHeadProj eY d1 y)) +
        basisTailShiftIncl eY d1
          (basisTailShiftProj eY d1 (BY₀ z) - M_Y (basisHeadProj eY d1 (BY₀ z))) +
        basisTailShiftIncl eY d1
          (basisTailShiftProj eY d1 (y - BY₀ z) -
            M_Y (basisHeadProj eY d1 (y - BY₀ z))) =
        basisTailShiftIncl eY d1 (basisTailShiftProj eY d1 y) := by
      rw [← map_add, ← map_add]
      congr 1
      simp only [map_sub]
      abel
    calc basisHeadIncl eY d1 (basisHeadProj eY d1 y) +
          basisTailShiftIncl eY d1 (M_Y (basisHeadProj eY d1 y)) +
          basisTailShiftIncl eY d1
            (basisTailShiftProj eY d1 (BY₀ z) - M_Y (basisHeadProj eY d1 (BY₀ z))) +
          basisTailShiftIncl eY d1
            (basisTailShiftProj eY d1 (y - BY₀ z) -
              M_Y (basisHeadProj eY d1 (y - BY₀ z)))
        = basisHeadIncl eY d1 (basisHeadProj eY d1 y) +
            (basisTailShiftIncl eY d1 (M_Y (basisHeadProj eY d1 y)) +
              basisTailShiftIncl eY d1
                (basisTailShiftProj eY d1 (BY₀ z) - M_Y (basisHeadProj eY d1 (BY₀ z))) +
              basisTailShiftIncl eY d1
                (basisTailShiftProj eY d1 (y - BY₀ z) -
                  M_Y (basisHeadProj eY d1 (y - BY₀ z)))) := by abel
      _ = basisHeadIncl eY d1 (basisHeadProj eY d1 y) +
            basisTailShiftIncl eY d1 (basisTailShiftProj eY d1 y) := by rw [hsum]
      _ = y := basisHeadIncl_add_basisTailShiftIncl_eq eY d1 y
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def yBasisCutoffCLE {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) :
    WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ H_Y).trans
    ((packXYFlat dX d1 H_Z).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ H_Y))).trans
    ((yBasisProdCLE eY dX d1 BY₀ M_Y).trans
      (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) H_Y H_Z))

private noncomputable def yBasisLiftMap {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y)
    (qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y) :
    EuclideanSpace ℝ (Fin dX) × H_Y × H_Z :=
  (qr.1.1,
    (basisHeadIncl eY d1 + basisTailShiftIncl eY d1 ∘L M_Y) qr.1.2.1 +
      (basisTailShiftIncl eY d1 ∘L
        (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) ∘L BY₀) qr.1.2.2 +
      basisTailShiftIncl eY d1 qr.2 + c_Y,
    qr.1.2.2)

private theorem measurable_yBasisLiftMap {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [MeasurableSpace H_Z] [BorelSpace H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y) :
    Measurable (yBasisLiftMap eY dX d1 BY₀ M_Y c_Y) := by
  let L_u : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y :=
    basisHeadIncl eY d1 + basisTailShiftIncl eY d1 ∘L M_Y
  let L_z : H_Z →L[ℝ] H_Y :=
    basisTailShiftIncl eY d1 ∘L (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) ∘L BY₀
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk ?_
    ((measurable_snd.comp measurable_snd).comp measurable_fst))
  exact (((L_u.continuous.measurable.comp
      ((measurable_fst.comp measurable_snd).comp measurable_fst)).add
    (L_z.continuous.measurable.comp
      ((measurable_snd.comp measurable_snd).comp measurable_fst))).add
    ((basisTailShiftIncl eY d1).continuous.measurable.comp measurable_snd)).add measurable_const

private theorem isCondIndepLaw_yBasisLiftMap {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y)
    (ν_Y : Measure H_Y) [IsProbabilityMeasure ν_Y]
    (P₁ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z))
    [IsProbabilityMeasure P₁] (hci₁ : IsCondIndepLaw P₁) :
    IsCondIndepLaw ((P₁.prod ν_Y).map (yBasisLiftMap eY dX d1 BY₀ M_Y c_Y)) := by
  let L_u : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y :=
    basisHeadIncl eY d1 + basisTailShiftIncl eY d1 ∘L M_Y
  let L_z : H_Z →L[ℝ] H_Y :=
    basisTailShiftIncl eY d1 ∘L (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) ∘L BY₀
  have hci_pull : CondIndepRV (P₁.prod ν_Y)
      (fun qr ↦ qr.1.1) (fun qr ↦ qr.1.2.1) (fun qr ↦ qr.1.2.2) := by
    intro f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    have hZ₁_m :
        Measurable (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2) :=
      measurable_snd.comp measurable_snd
    have hmZ : (inferInstance : MeasurableSpace H_Z).comap (fun qr : (_ × _ × H_Z) × H_Y ↦
        qr.1.2.2) ≤ Prod.instMeasurableSpace :=
      (hZ₁_m.comp measurable_fst).comap_le
    have hce : ∀ {F : (_ × _ × H_Z) → ℝ} (hF : Integrable F P₁),
        (P₁.prod ν_Y)[(fun qr ↦ F qr.1) |
            (inferInstance : MeasurableSpace H_Z).comap (fun qr ↦ qr.1.2.2)] =ᵐ[P₁.prod ν_Y]
          fun qr ↦
            (P₁[F | (inferInstance : MeasurableSpace H_Z).comap (fun q ↦ q.2.2)]) qr.1 := by
      intro F hF
      have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace H_Z).comap
          (fun qr : (_ × _ × H_Z) × H_Y ↦ qr.1.2.2)]
          (fun qr : (_ × _ × H_Z) × H_Y ↦
            (P₁[F | (inferInstance : MeasurableSpace H_Z).comap (fun q ↦ q.2.2)]) qr.1) := by
        have h1 : StronglyMeasurable[((inferInstance : MeasurableSpace H_Z).comap
            (fun q : _ × _ × H_Z ↦ q.2.2)).comap (Prod.fst : (_ × _ × H_Z) × H_Y → _)]
            (fun qr : (_ × _ × H_Z) × H_Y ↦
              (P₁[F | (inferInstance : MeasurableSpace H_Z).comap (fun q ↦ q.2.2)]) qr.1) :=
          stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
        refine h1.mono ?_
        rw [MeasurableSpace.comap_comp]
        exact le_rfl
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq hmZ (hF.comp_fst ν_Y)
        (fun _ _ _ ↦ (integrable_condExp.comp_fst ν_Y).integrableOn) ?_ hsm.aestronglyMeasurable
      rintro _ ⟨C, hC, rfl⟩ _
      have hpre :
          (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y ↦
            qr.1.2.2) ⁻¹' C =
          ((fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2) ⁻¹' C) ×ˢ
            Set.univ := by ext qr; simp
      have hCM : MeasurableSet[(inferInstance : MeasurableSpace H_Z).comap
          (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2)]
          ((fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2) ⁻¹' C) :=
        ⟨C, hC, rfl⟩
      rw [hpre, ← Measure.prod_restrict]
      have h1 := integral_prod_mul (μ := P₁.restrict ((fun q ↦ q.2.2) ⁻¹' C))
        (ν := ν_Y.restrict Set.univ)
        (fun q ↦ (P₁[F | (inferInstance : MeasurableSpace H_Z).comap (fun q' ↦ q'.2.2)]) q)
        (fun _ : H_Y ↦ (1 : ℝ))
      have h2 := integral_prod_mul (μ := P₁.restrict ((fun q ↦ q.2.2) ⁻¹' C))
        (ν := ν_Y.restrict Set.univ) F (fun _ : H_Y ↦ (1 : ℝ))
      simp only [mul_one] at h1 h2
      rw [h1, h2, setIntegral_condExp hZ₁_m.comap_le hF hCM]
    have hf_i : Integrable (fun q : _ × _ × H_Z ↦ f q.1) P₁ :=
      Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable (max Cf 0)
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; exact (hCf q.1).trans (le_max_left _ _))
    have hg_i : Integrable (fun q : _ × _ × H_Z ↦ g q.2.1) P₁ :=
      Integrable.of_bound (hg.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
        (max Cg 0)
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; exact (hCg q.2.1).trans (le_max_left _ _))
    have hfg_i : Integrable (fun q : _ × _ × H_Z ↦ f q.1 * g q.2.1) P₁ :=
      Integrable.of_bound
        ((hf.comp measurable_fst).mul
          (hg.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
        (max Cf 0 * max Cg 0)
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hCf q.1).trans (le_max_left _ _))
            ((hCg q.2.1).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    have hci_P1 := ((isCondIndepLaw_iff P₁).1 hci₁) f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    have hpull_ae := (Measure.quasiMeasurePreserving_fst (μ := P₁) (ν := ν_Y)).ae_eq_comp hci_P1
    filter_upwards [hce hfg_i, hce hf_i, hce hg_i, hpull_ae] with qr h1 h2 h3 hp
    dsimp only [Function.comp_apply] at hp
    rw [h1, hp, h2, h3]
  have hci_aux := condIndepRV_fst_snd_given_fst P₁ ν_Y
    (U := fun q : _ × _ × H_Z ↦ q.1)
    (V := fun q : _ × _ × H_Z ↦ (q.2.2, q.2.1))
    measurable_fst
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hcontr := CondIndepRV.contraction
    (measurable_fst.comp measurable_fst)
    ((measurable_fst.comp measurable_snd).comp measurable_fst)
    measurable_snd
    ((measurable_snd.comp measurable_snd).comp measurable_fst)
    hci_pull hci_aux
  have hcomp := condIndepRV_prod_self_comp
    (measurable_fst.comp measurable_fst)
    (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    ((measurable_snd.comp measurable_snd).comp measurable_fst)
    hcontr
    (φX := fun a ↦ a.1)
    (φY := fun b : (EuclideanSpace ℝ (Fin d1) × H_Y) × H_Z ↦
      L_u b.1.1 + L_z b.2 + basisTailShiftIncl eY d1 b.1.2 + c_Y)
    measurable_fst
    ((((L_u.continuous.measurable.comp (measurable_fst.comp measurable_fst)).add
      (L_z.continuous.measurable.comp measurable_snd)).add
      ((basisTailShiftIncl eY d1).continuous.measurable.comp
        (measurable_snd.comp measurable_fst))).add measurable_const)
    (MeasurableEquiv.refl H_Z)
  exact (isCondIndepLaw_map_iff
    (measurable_fst.comp measurable_fst)
    ((((L_u.continuous.measurable.comp
        ((measurable_fst.comp measurable_snd).comp measurable_fst)).add
      (L_z.continuous.measurable.comp
        ((measurable_snd.comp measurable_snd).comp measurable_fst))).add
      ((basisTailShiftIncl eY d1).continuous.measurable.comp measurable_snd)).add
      measurable_const)
    ((measurable_snd.comp measurable_snd).comp measurable_fst)).2 hcomp

private theorem yBasisLiftMap_mem_nonsingular {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y)
    (ν_Y : Measure H_Y) [IsGaussian ν_Y]
    (hker_νY : LinearMap.ker (covOp ν_Y (id : H_Y → H_Y)).toLinearMap = ⊥)
    {P₁ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z)}
    (hP₁_ns : P₁ ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z) :
    ((P₁.prod ν_Y).map (yBasisLiftMap eY dX d1 BY₀ M_Y c_Y)) ∈
      hilbertNonsingularGaussianClass (EuclideanSpace ℝ (Fin dX)) H_Y H_Z := by
  have : IsGaussian (P₁.map packJointHilbert) := hP₁_ns.1
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP₁_ns
  let liftY := yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  have hliftY_m := measurable_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  let P_lift := (P₁.prod ν_Y).map liftY
  let T_Y := yBasisCutoffCLE eY dX d1 BY₀ M_Y
  let b_Y : WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z)) :=
    packJointHilbert (0, c_Y, 0)
  let eFlatY : WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) :=
    (packXYFlat dX d1 H_Z).symm.trans
      (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z)
  have hP₁_flat := isGaussian_and_ker_covOp_comp (P := P₁) measurable_packJointHilbert
    hP₁_ns.2 eFlatY.symm.toContinuousLinearMap (ker_adjoint_cle_eq_bot eFlatY.symm)
  have hP₁_flat_eq : (fun q ↦ eFlatY.symm.toContinuousLinearMap (packJointHilbert q)) =
      packXYFlat dX d1 H_Z := by
    ext q; dsimp [eFlatY]; rw [← jointHilbertCLE_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hP₁_flat_eq] at hP₁_flat
  have : IsGaussian (P₁.map (packXYFlat dX d1 H_Z)) := hP₁_flat.1
  have : IsGaussian (ν_Y.map (id : H_Y → H_Y)) := by rw [Measure.map_id]; infer_instance
  have hW_G_ker := isGaussian_and_ker_covOp_prod_inl_add_inr P₁ ν_Y
    (packXYFlat dX d1 H_Z).continuous.measurable measurable_id hP₁_flat.2 hker_νY
  let W_pair : ((EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y) →
      WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y) :=
    fun qr ↦ inlL2 (packXYFlat dX d1 H_Z qr.1) + inrL2 ((id : H_Y → H_Y) qr.2)
  have hWm : Measurable W_pair :=
    (inlL2.continuous.measurable.comp
      ((packXYFlat dX d1 H_Z).continuous.measurable.comp measurable_fst)).add
      (inrL2.continuous.measurable.comp measurable_snd)
  have : IsGaussian ((P₁.prod ν_Y).map W_pair) := hW_G_ker.1
  have haff := isGaussian_and_ker_covOp_affine (P := P₁.prod ν_Y) hWm hW_G_ker.2
    T_Y.toContinuousLinearMap b_Y (ker_adjoint_cle_eq_bot T_Y)
  have hpack_eq : (packJointHilbert ∘ liftY) =
      fun qr ↦ T_Y.toContinuousLinearMap (W_pair qr) + b_Y := by
    ext ⟨⟨x, u, z⟩, r⟩
    change packJointHilbert (liftY ((x, u, z), r)) = _
    have hw_prod : (WithLp.prodContinuousLinearEquiv 2 ℝ _ H_Y) (W_pair ((x, u, z), r)) =
        (packXYFlat dX d1 H_Z (x, u, z), r) := by
      ext1 <;> simp [W_pair, inlL2, inrL2]
    dsimp only [T_Y, yBasisCutoffCLE, b_Y, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply]
    rw [hw_prod]
    dsimp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    rw [(packXYFlat dX d1 H_Z).symm_apply_apply]
    rw [← jointHilbertCLE_apply (0, c_Y, 0), ← map_add, ← jointHilbertCLE_apply]
    congr 1
    refine Prod.ext (by simp [liftY, yBasisLiftMap, yBasisProdCLE])
      (Prod.ext rfl (by simp [liftY, yBasisLiftMap, yBasisProdCLE]))
  have hmap_Pl : P_lift.map packJointHilbert =
      (P₁.prod ν_Y).map (fun qr ↦ T_Y.toContinuousLinearMap (W_pair qr) + b_Y) := by
    dsimp only [P_lift]; rw [Measure.map_map measurable_packJointHilbert hliftY_m, hpack_eq]
  have hGPl : IsGaussian (P_lift.map packJointHilbert) := by rw [hmap_Pl]; exact haff.1
  have : IsGaussian (P_lift.map packJointHilbert) := hGPl
  refine ⟨hGPl, ?_⟩
  have hlp_l : MemLp (packJointHilbert : _ → _) 2 P_lift :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hW_lp : MemLp W_pair 2 (P₁.prod ν_Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hWm.aemeasurable).1 IsGaussian.memLp_two_id
  have hlp_r : MemLp (fun qr ↦ T_Y.toContinuousLinearMap (W_pair qr) + b_Y) 2 (P₁.prod ν_Y) :=
    (T_Y.toContinuousLinearMap.comp_memLp' hW_lp).add (memLp_const b_Y)
  rw [covOp_eq_centeredCovarianceOperator hlp_l, hmap_Pl,
    ← covOp_eq_centeredCovarianceOperator hlp_r]
  exact haff.2

private theorem yBasisLiftMap_mem_flm {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfY : ¬ FiniteDimensional ℝ H_Y)
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y)
    (ν_Y : Measure H_Y) [IsGaussian ν_Y]
    (hker_νY : LinearMap.ker (covOp ν_Y (id : H_Y → H_Y)).toLinearMap = ⊥)
    {P₁ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z)}
    (hP₁_flm : P₁ ∈ hilbertGaussianFLMClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z) :
    ((P₁.prod ν_Y).map (yBasisLiftMap eY dX d1 BY₀ M_Y c_Y)) ∈
      hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) H_Y H_Z := by
  rcases mem_hilbertGaussianFLMClass.1 hP₁_flm with
    ⟨hP₁_ns, ⟨BX₁, BY₁, hBX₁, hBY₁⟩, hAX₁_fn, _⟩
  obtain ⟨AX₁, hAX₁⟩ := hAX₁_fn inferInstance
  have : IsGaussian (P₁.map packJointHilbert) := hP₁_ns.1
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP₁_ns
  let L_u : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y :=
    basisHeadIncl eY d1 + basisTailShiftIncl eY d1 ∘L M_Y
  let L_z : H_Z →L[ℝ] H_Y :=
    basisTailShiftIncl eY d1 ∘L (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) ∘L BY₀
  let liftY := yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  have hliftY_m := measurable_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  let P_lift := (P₁.prod ν_Y).map liftY
  have : IsProbabilityMeasure P_lift :=
    (Measure.isProbabilityMeasure_map_iff hliftY_m.aemeasurable).2 inferInstance
  have hPlift_ns := yBasisLiftMap_mem_nonsingular eY dX d1 BY₀ M_Y c_Y ν_Y hker_νY hP₁_ns
  have : IsGaussian (P_lift.map packJointHilbert) := hPlift_ns.1
  let μ := P₁.prod ν_Y
  have hJ₁ : MemLp (packJointHilbert : _ → _) 2 P₁ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX₁_lp : MemLp (fun q : _ × _ × H_Z ↦ q.1) 2 P₁ := memLp_fst_of_pack hJ₁
  have hUZ₁_lp : MemLp (fun q : _ × _ × H_Z ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) 2 P₁ :=
    memLp_snd_pair_of_pack hJ₁
  have hU₁_lp : MemLp (fun q : _ × _ × H_Z ↦ q.2.1) 2 P₁ := memLp_snd_fst_of_pack hJ₁
  have hZ₁_lp : MemLp (fun q : _ × _ × H_Z ↦ q.2.2) 2 P₁ := memLp_snd_snd_of_pack hJ₁
  have hJ_l : MemLp (packJointHilbert : _ → _) 2 P_lift :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hX_l : MemLp (fun p : _ × H_Y × H_Z ↦ p.1) 2 P_lift := memLp_fst_of_pack hJ_l
  have hYZ_l : MemLp (fun p : _ × H_Y × H_Z ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) 2 P_lift :=
    memLp_snd_pair_of_pack hJ_l
  have hY_l : MemLp (fun p : _ × H_Y × H_Z ↦ p.2.1) 2 P_lift := memLp_snd_fst_of_pack hJ_l
  have hZ_l : MemLp (fun p : _ × H_Y × H_Z ↦ p.2.2) 2 P_lift := memLp_snd_snd_of_pack hJ_l
  have hfst_map : μ.map Prod.fst = P₁ := by
    change (P₁.prod ν_Y).map Prod.fst = P₁
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_map : μ.map Prod.snd = ν_Y := by
    change (P₁.prod ν_Y).map Prod.snd = ν_Y
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hr_lp : MemLp (Prod.snd : (_ × _ × H_Z) × H_Y → H_Y) 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [hsnd_map]; exact IsGaussian.memLp_two_id)
  have : IsGaussian (ν_Y.map (id : H_Y → H_Y)) := by rw [Measure.map_id]; infer_instance
  have : IsGaussian (P₁.map fun q ↦ q.1) := by
    let L1 : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) →L[ℝ] EuclideanSpace ℝ (Fin dX) :=
      WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))
    have heq : (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.1) =
        fun q ↦ L1 (packJointHilbert q) := by
      funext q; simp [L1, packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L1
  have : IsGaussian (P₁.map fun q ↦ q.2.2) := by
    let L3 : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) →L[ℝ] H_Z :=
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z ∘L
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))
    have heq : (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2) =
        fun q ↦ L3 (packJointHilbert q) := by
      funext q; simp [L3, packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L3
  have : IsGaussian (P₁.map fun q ↦
      (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) := by
    let L23 : WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) :=
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))
    have heq : (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
        (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) =
        fun q ↦ L23 (packJointHilbert q) := by
      funext q; simp [L23, packJointHilbert, inlL2, inrL2]
    rw [heq]; exact isGaussian_map_clm_comp measurable_packJointHilbert L23
  have hqU_m : Measurable
      (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hqUZ_m : Measurable
      (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
        (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) :=
    (inlL2.continuous.measurable.comp hqU_m).add
      (inrL2.continuous.measurable.comp measurable_proj3)
  have hpY_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hZμ : MemLp (fun qr : (_ × _ × H_Z) × H_Y ↦ qr.1.2.2) 2 μ :=
    (memLp_map_measure_iff measurable_proj3.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rw [hfst_map]; exact hZ₁_lp)
  have hUμ : MemLp (fun qr : (_ × _ × H_Z) × H_Y ↦ qr.1.2.1) 2 μ :=
    (memLp_map_measure_iff hqU_m.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rw [hfst_map]; exact hU₁_lp)
  have hXμ : MemLp (fun qr : (_ × _ × H_Z) × H_Y ↦ qr.1.1) 2 μ :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rw [hfst_map]; exact hX₁_lp)
  have hUZμ : MemLp (fun qr : (_ × _ × H_Z) × H_Y ↦
      (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) 2 μ :=
    (memLp_map_measure_iff hqUZ_m.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rw [hfst_map]; exact hUZ₁_lp)
  have hZ_fst_cc : crossCovOp μ (fun qr ↦ qr.1.2.2) (fun qr ↦ qr.1.2.2) =
      crossCovOp P₁ (fun q ↦ q.2.2) (fun q ↦ q.2.2) := by
    have h := crossCovOp_map_eq (μ := μ) measurable_fst measurable_proj3 measurable_proj3
      (by rw [hfst_map]; exact hZ₁_lp) (by rw [hfst_map]; exact hZ₁_lp)
    rw [hfst_map] at h; exact h.symm
  have hXZ_fst_cc : crossCovOp μ (fun qr ↦ qr.1.1) (fun qr ↦ qr.1.2.2) =
      crossCovOp P₁ (fun q ↦ q.1) (fun q ↦ q.2.2) := by
    have h := crossCovOp_map_eq (μ := μ) measurable_fst measurable_fst measurable_proj3
      (by rw [hfst_map]; exact hX₁_lp) (by rw [hfst_map]; exact hZ₁_lp)
    rw [hfst_map] at h; exact h.symm
  have hUZ_fst_cc : crossCovOp μ (fun qr ↦ qr.1.2.1) (fun qr ↦ qr.1.2.2) =
      crossCovOp P₁ (fun q ↦ q.2.1) (fun q ↦ q.2.2) := by
    have h := crossCovOp_map_eq (μ := μ) measurable_fst hqU_m
      measurable_proj3 (by rw [hfst_map]; exact hU₁_lp) (by rw [hfst_map]; exact hZ₁_lp)
    rw [hfst_map] at h; exact h.symm
  refine mem_hilbertGaussianFLMClass.2
    ⟨hPlift_ns, ⟨BX₁, L_u ∘L BY₁ + L_z, ?_, ?_⟩, ?_, fun hfin ↦ (hinfY hfin).elim⟩
  · unfold covOp
    rw [crossCovOp_map_eq hliftY_m measurable_proj3 measurable_proj3 hZ_l hZ_l,
      crossCovOp_map_eq hliftY_m measurable_fst measurable_proj3 hX_l hZ_l]
    dsimp only [liftY, yBasisLiftMap]
    rw [hZ_fst_cc, hXZ_fst_cc]
    exact hBX₁
  · unfold covOp
    rw [crossCovOp_map_eq hliftY_m measurable_proj3 measurable_proj3 hZ_l hZ_l,
      crossCovOp_map_eq hliftY_m hpY_m measurable_proj3 hY_l hZ_l]
    change (L_u ∘L BY₁ + L_z) ∘L crossCovOp μ (fun qr ↦ qr.1.2.2) (fun qr ↦ qr.1.2.2) =
      crossCovOp μ
        (fun qr ↦ L_u qr.1.2.1 + L_z qr.1.2.2 + basisTailShiftIncl eY d1 qr.2 + c_Y)
        (fun qr ↦ qr.1.2.2)
    rw [hZ_fst_cc]
    have hY_rew :
        (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y ↦
          L_u qr.1.2.1 + L_z qr.1.2.2 + basisTailShiftIncl eY d1 qr.2 + c_Y) =
        fun qr ↦ (L_u qr.1.2.1 + L_z qr.1.2.2) + (basisTailShiftIncl eY d1 qr.2 + c_Y) := by
      funext qr; abel
    have h12_lp : MemLp (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
        H_Y ↦ L_u qr.1.2.1 + L_z qr.1.2.2) 2 μ :=
      (memLp_comp_clm L_u hUμ).add (memLp_comp_clm L_z hZμ)
    have h34_lp : MemLp (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
        H_Y ↦ basisTailShiftIncl eY d1 qr.2 + c_Y) 2 μ :=
      (memLp_comp_clm (basisTailShiftIncl eY d1) hr_lp).add (memLp_const c_Y)
    rw [hY_rew, crossCovOp_add_left h12_lp h34_lp hZμ,
      crossCovOp_add_left (memLp_comp_clm L_u hUμ) (memLp_comp_clm L_z hZμ) hZμ]
    have hrZ0 : crossCovOp μ (fun qr ↦ basisTailShiftIncl eY d1 qr.2 + c_Y)
        (fun qr ↦ qr.1.2.2) = 0 := by
      have h := crossCovOp_affine hr_lp hZμ (basisTailShiftIncl eY d1)
        (ContinuousLinearMap.id ℝ H_Z) c_Y 0
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at h
      have h21 : crossCovOp μ Prod.snd (fun qr ↦ qr.1.2.2) = 0 := by
        have h0 : crossCovOp μ (fun qr ↦ qr.1.2.2) Prod.snd = 0 :=
          crossCovOp_prod_comp_fst_snd_eq_zero P₁ ν_Y measurable_proj3 measurable_id
        rw [← adjoint_crossCovOp hr_lp hZμ, h0, map_zero]
      rw [h, h21, ContinuousLinearMap.comp_zero]
    have h1 : crossCovOp μ (fun qr ↦ L_u qr.1.2.1) (fun qr ↦ qr.1.2.2) =
        L_u ∘L crossCovOp P₁ (fun q ↦ q.2.1) (fun q ↦ q.2.2) := by
      have h := crossCovOp_affine hUμ hZμ L_u (ContinuousLinearMap.id ℝ H_Z) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at h
      rw [h, hUZ_fst_cc]
    have h2 : crossCovOp μ (fun qr ↦ L_z qr.1.2.2) (fun qr ↦ qr.1.2.2) =
        L_z ∘L crossCovOp P₁ (fun q ↦ q.2.2) (fun q ↦ q.2.2) := by
      have h := crossCovOp_affine hZμ hZμ L_z (ContinuousLinearMap.id ℝ H_Z) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at h
      rw [h, hZ_fst_cc]
    have hBY₁' : BY₁ ∘L crossCovOp P₁ (fun p ↦ p.2.2) (fun p ↦ p.2.2) =
        crossCovOp P₁ (fun p ↦ p.2.1) (fun p ↦ p.2.2) := hBY₁
    rw [hrZ0, add_zero, h1, h2, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc, hBY₁']
  · intro _
    let projYZ : WithLp 2 (H_Y × H_Z) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) :=
      inlL2 ∘L basisHeadProj eY d1 ∘L WithLp.fstL 2 ℝ H_Y H_Z +
        inrL2 ∘L WithLp.sndL 2 ℝ H_Y H_Z
    let G_YZ : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) →L[ℝ] WithLp 2 (H_Y × H_Z) :=
      inlL2 ∘L (L_u ∘L WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z +
          L_z ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z) +
        inrL2 ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z
    let J_r : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z) := inlL2 ∘L basisTailShiftIncl eY d1
    refine ⟨AX₁ ∘L projYZ, ?_⟩
    have hprojYZ_cov : projYZ ∘L covOp P_lift
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) =
        crossCovOp P_lift
          (fun p ↦ projYZ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))
          (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) := by
      have h := crossCovOp_affine hYZ_l hYZ_l projYZ
        (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z))) 0 0
      simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] at h
      exact h.symm
    rw [ContinuousLinearMap.comp_assoc]
    change AX₁ ∘L (projYZ ∘L covOp P_lift
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))) =
      crossCovOp P_lift (fun p ↦ p.1)
        (fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)))
    rw [hprojYZ_cov]
    dsimp only [P_lift]
    have hYZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
      (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    have hprojYZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        projYZ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
      projYZ.continuous.measurable.comp hYZ_m
    rw [crossCovOp_map_eq hliftY_m hprojYZ_m hYZ_m
        (memLp_comp_clm projYZ hYZ_l) hYZ_l,
      crossCovOp_map_eq hliftY_m measurable_fst hYZ_m hX_l hYZ_l]
    have hprojYZ_lift : (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
          H_Y ↦
        projYZ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
        fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
          WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) +
            inlL2 (basisHeadProj eY d1 c_Y) := by
      funext ⟨⟨x, u, z⟩, r⟩
      have h1 : basisHeadProj eY d1 (basisHeadIncl eY d1 u) = u :=
        DFunLike.congr_fun (basisHeadProj_comp_basisHeadIncl eY d1) u
      have h2 : ∀ v, basisHeadProj eY d1 (basisTailShiftIncl eY d1 v) = 0 := fun v ↦
        DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl eY d1) v
      apply (WithLp.equiv 2 _).injective; ext1
      · simp [projYZ, liftY, yBasisLiftMap, inlL2, inrL2, map_add, h1, h2]
      · simp [projYZ, liftY, yBasisLiftMap, inlL2, inrL2]
    have hYZ_lift : (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
          H_Y ↦
        (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
        fun qr ↦ (G_YZ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2) + inlL2 c_Y) + J_r qr.2 := by
      funext ⟨⟨x, u, z⟩, r⟩
      apply (WithLp.equiv 2 _).injective; ext1
      · simp [G_YZ, J_r, liftY, yBasisLiftMap, L_u, L_z, inlL2, inrL2, map_add]; abel
      · simp [G_YZ, J_r, liftY, yBasisLiftMap, inlL2, inrL2]
    have hA1 : MemLp (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
          H_Y ↦
        G_YZ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2) + inlL2 c_Y) 2 μ :=
      (memLp_comp_clm G_YZ hUZμ).add (memLp_const _)
    have hA2 : MemLp (fun qr : (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) ×
          H_Y ↦ J_r qr.2) 2 μ :=
      memLp_comp_clm J_r hr_lp
    have hliftYZ_μ : MemLp (fun qr :
          (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z) × H_Y ↦
        (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) 2 μ := by
      rw [hYZ_lift]; exact hA1.add hA2
    rw [hprojYZ_lift]
    have hdrop_c : crossCovOp μ
        (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
          WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) + inlL2 (basisHeadProj eY d1 c_Y))
        (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
        crossCovOp μ
          (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
            WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)))
          (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) := by
      have h := crossCovOp_affine hUZμ hliftYZ_μ
        (ContinuousLinearMap.id ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)))
        (ContinuousLinearMap.id ℝ (WithLp 2 (H_Y × H_Z)))
        (inlL2 (basisHeadProj eY d1 c_Y)) 0
      simpa only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h
    change AX₁ ∘L crossCovOp μ
        (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
          WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) + inlL2 (basisHeadProj eY d1 c_Y))
        (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
      crossCovOp μ (fun qr ↦ qr.1.1)
        (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z)))
    rw [hdrop_c]
    have hUZ1_m : Measurable (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
        (inlL2 q.2.1 + inrL2 q.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) :=
      (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
        (inrL2.continuous.measurable.comp measurable_proj3)
    have hright_UZ : crossCovOp μ
        (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)))
        (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
        covOp P₁ (fun q ↦ (inlL2 q.2.1 + inrL2 q.2.2 :
          WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) ∘L adjoint G_YZ := by
      rw [hYZ_lift, crossCovOp_add_right hUZμ hA1 hA2]
      have hA2_0 : crossCovOp μ
          (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
            WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) (fun qr ↦ J_r qr.2) = 0 := by
        have h := crossCovOp_affine hUZμ hr_lp
          (ContinuousLinearMap.id ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) J_r 0 0
        simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp] at h
        have h0 : crossCovOp μ
            (fun qr ↦ (inlL2 qr.1.2.1 + inrL2 qr.1.2.2 :
              WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) Prod.snd = 0 :=
          crossCovOp_prod_comp_fst_snd_eq_zero P₁ ν_Y hUZ1_m measurable_id
        rw [h, h0, ContinuousLinearMap.zero_comp]
      rw [hA2_0, add_zero]
      have haff := crossCovOp_affine hUZμ hUZμ
        (ContinuousLinearMap.id ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) G_YZ 0 (inlL2 c_Y)
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at haff
      rw [haff]
      have hp := crossCovOp_map_eq (μ := μ) measurable_fst hUZ1_m hUZ1_m
        (by rw [hfst_map]; exact hUZ₁_lp) (by rw [hfst_map]; exact hUZ₁_lp)
      rw [hfst_map] at hp; rw [← hp]; rfl
    have hright_X : crossCovOp μ (fun qr ↦ qr.1.1)
        (fun qr ↦ (inlL2 (liftY qr).2.1 + inrL2 (liftY qr).2.2 : WithLp 2 (H_Y × H_Z))) =
        crossCovOp P₁ (fun q ↦ q.1)
          (fun q ↦ (inlL2 q.2.1 + inrL2 q.2.2 :
            WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) ∘L adjoint G_YZ := by
      rw [hYZ_lift, crossCovOp_add_right hXμ hA1 hA2]
      have hA2_0 : crossCovOp μ (fun qr ↦ qr.1.1) (fun qr ↦ J_r qr.2) = 0 := by
        have h := crossCovOp_affine hXμ hr_lp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dX))) J_r 0 0
        simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp] at h
        have h0 : crossCovOp μ (fun qr ↦ qr.1.1) Prod.snd = 0 :=
          crossCovOp_prod_comp_fst_snd_eq_zero P₁ ν_Y measurable_fst measurable_id
        rw [h, h0, ContinuousLinearMap.zero_comp]
      rw [hA2_0, add_zero]
      have haff := crossCovOp_affine hXμ hUZμ
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dX))) G_YZ 0 (inlL2 c_Y)
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at haff
      rw [haff]
      have hp := crossCovOp_map_eq (μ := μ) measurable_fst measurable_fst hUZ1_m
        (by rw [hfst_map]; exact hX₁_lp) (by rw [hfst_map]; exact hUZ₁_lp)
      rw [hfst_map] at hp; rw [← hp]
    rw [hright_UZ, ← ContinuousLinearMap.comp_assoc, hAX₁, ← hright_X]

private noncomputable def yBasisResYZCLE {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (BY₀ : H_Z →L[ℝ] H_Y) :
    WithLp 2 (H_Y × H_Z) ≃L[ℝ] WithLp 2 (H_Y × H_Z) :=
  ContinuousLinearEquiv.equivOfInverse
    ((inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) ∘L
        (WithLp.fstL 2 ℝ H_Y H_Z - BY₀ ∘L WithLp.sndL 2 ℝ H_Y H_Z) +
      (inrL2 : H_Z →L[ℝ] WithLp 2 (H_Y × H_Z)) ∘L WithLp.sndL 2 ℝ H_Y H_Z)
    ((inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)) ∘L
        (WithLp.fstL 2 ℝ H_Y H_Z + BY₀ ∘L WithLp.sndL 2 ℝ H_Y H_Z) +
      (inrL2 : H_Z →L[ℝ] WithLp 2 (H_Y × H_Z)) ∘L WithLp.sndL 2 ℝ H_Y H_Z)
    (fun v ↦ by apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2])
    (fun v ↦ by apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2])

private theorem indepFun_yBasisResidual {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (eY : HilbertBasis ℕ ℝ H_Y) (dX d1 : ℕ)
    (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (m_base : H_Y)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z)}
    [IsProbabilityMeasure Q₀]
    (hQ₀_G : IsGaussian (Q₀.map packJointHilbert))
    (hBY₀ : BY₀ ∘L covOp Q₀ (fun p ↦ p.2.2) = crossCovOp Q₀ (fun p ↦ p.2.1) (fun p ↦ p.2.2))
    (hMY : M_Y ∘L covOp Q₀ (fun p ↦ basisHeadProj eY d1 (p.2.1 - m_base - BY₀ p.2.2)) =
      crossCovOp Q₀ (fun p ↦ basisTailShiftProj eY d1 (p.2.1 - m_base - BY₀ p.2.2))
        (fun p ↦ basisHeadProj eY d1 (p.2.1 - m_base - BY₀ p.2.2))) :
    IndepFun
      (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        basisTailShiftProj eY d1 (p.2.1 - m_base - BY₀ p.2.2) -
          M_Y (basisHeadProj eY d1 (p.2.1 - m_base - BY₀ p.2.2)))
      (fun p ↦ (basisHeadProj eY d1 p.2.1, p.2.2)) Q₀ := by
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_G
  let εY : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ p.2.1 - m_base - BY₀ p.2.2
  let εh : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → EuclideanSpace ℝ (Fin d1) :=
    fun p ↦ basisHeadProj eY d1 (εY p)
  let εt : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ basisTailShiftProj eY d1 (εY p)
  let R_Y : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ εt p - M_Y (εh p)
  have hεY_m : Measurable εY :=
    ((measurable_fst.comp measurable_snd).sub measurable_const).sub
      (BY₀.continuous.measurable.comp measurable_proj3)
  have hRY_m : Measurable R_Y :=
    ((basisTailShiftProj eY d1).continuous.measurable.comp hεY_m).sub
      (M_Y.continuous.measurable.comp ((basisHeadProj eY d1).continuous.measurable.comp hεY_m))
  let UZ_vec : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) →
      WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) :=
    fun p ↦ inlL2 (basisHeadProj eY d1 p.2.1) + inrL2 p.2.2
  have hUZ_m : Measurable UZ_vec :=
    (inlL2.continuous.measurable.comp
      ((basisHeadProj eY d1).continuous.measurable.comp (measurable_fst.comp measurable_snd))).add
      (inrL2.continuous.measurable.comp measurable_proj3)
  let L_ry : H_Y →L[ℝ] H_Y := basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1
  let L_yz : WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z)) →L[ℝ]
      WithLp 2 (H_Y × H_Z) :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (H_Y × H_Z))
  let L_ruz0 : WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z)) →L[ℝ]
      WithLp 2 (H_Y × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) :=
    inlL2 ∘L L_ry ∘L (WithLp.fstL 2 ℝ H_Y H_Z - BY₀ ∘L WithLp.sndL 2 ℝ H_Y H_Z) ∘L L_yz +
      inrL2 ∘L (inlL2 ∘L basisHeadProj eY d1 ∘L WithLp.fstL 2 ℝ H_Y H_Z +
        inrL2 ∘L WithLp.sndL 2 ℝ H_Y H_Z) ∘L L_yz
  have hGRUZ : IsGaussian (Q₀.map fun p ↦
      (inlL2 (R_Y p) + inrL2 (UZ_vec p) :
        WithLp 2 (H_Y × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)))) := by
    have h1 := isGaussian_map_clm_comp (P := Q₀) measurable_packJointHilbert L_ruz0
    have h2 : IsGaussian ((Q₀.map fun p ↦ L_ruz0 (packJointHilbert p)).map
        fun w ↦ w + (-inlL2 (L_ry m_base))) := by
      have : IsGaussian (Q₀.map fun p ↦ L_ruz0 (packJointHilbert p)) := h1
      infer_instance
    have hm_add : Measurable (fun w :
        WithLp 2 (H_Y × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) ↦
        w + (-inlL2 (L_ry m_base))) := measurable_id.add measurable_const
    have hm_comp : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        L_ruz0 (packJointHilbert p)) :=
      L_ruz0.continuous.measurable.comp measurable_packJointHilbert
    rw [Measure.map_map hm_add hm_comp] at h2
    have heq : ((fun w ↦ w + (-inlL2 (L_ry m_base))) ∘ fun p ↦ L_ruz0 (packJointHilbert p)) =
        fun p ↦ (inlL2 (R_Y p) + inrL2 (UZ_vec p) :
          WithLp 2 (H_Y × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z))) := by
      funext p
      apply (WithLp.equiv 2 _).injective; ext1
      · simp [L_ruz0, L_ry, L_yz, R_Y, εt, εh, εY, packJointHilbert, inlL2, inrL2, map_sub]
        abel
      · apply (WithLp.equiv 2 _).injective; ext1 <;>
          simp [L_ruz0, L_yz, UZ_vec, packJointHilbert, inlL2, inrL2]
    rwa [heq] at h2
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (R_Y p) + inrL2 (UZ_vec p) :
        WithLp 2 (H_Y × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)))) := hGRUZ
  have hJ_Q₀ : MemLp (packJointHilbert :
      EuclideanSpace ℝ (Fin dX) × H_Y × H_Z →
        WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z))) 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hY0_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.1) 2 Q₀ :=
    memLp_snd_fst_of_pack hJ_Q₀
  have hZ0_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.2) 2 Q₀ :=
    memLp_snd_snd_of_pack hJ_Q₀
  have hεY_lp : MemLp εY 2 Q₀ :=
    (hY0_lp.sub (memLp_const m_base)).sub (memLp_comp_clm BY₀ hZ0_lp)
  have hεt_lp : MemLp εt 2 Q₀ := memLp_comp_clm (basisTailShiftProj eY d1) hεY_lp
  have hεh_lp : MemLp εh 2 Q₀ := memLp_comp_clm (basisHeadProj eY d1) hεY_lp
  have hRY_lp : MemLp R_Y 2 Q₀ := memLp_comp_clm L_ry hεY_lp
  have hεZ0 : crossCovOp Q₀ εY (fun p ↦ p.2.2) = 0 := by
    dsimp only [εY]
    have hYm_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.1 - m_base) 2 Q₀ :=
      hY0_lp.sub (memLp_const m_base)
    rw [crossCovOp_sub_left hYm_lp (memLp_comp_clm BY₀ hZ0_lp) hZ0_lp]
    have h1 : crossCovOp Q₀ (fun p ↦ p.2.1 - m_base) (fun p ↦ p.2.2) =
        crossCovOp Q₀ (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
      have h := crossCovOp_affine hY0_lp hZ0_lp
        (ContinuousLinearMap.id ℝ H_Y) (ContinuousLinearMap.id ℝ H_Z) (-m_base) 0
      simpa only [ContinuousLinearMap.id_apply, add_zero, sub_eq_add_neg,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id] using h
    have h2 : crossCovOp Q₀ (fun p ↦ BY₀ p.2.2) (fun p ↦ p.2.2) =
        BY₀ ∘L covOp Q₀ (fun p ↦ p.2.2) := by
      unfold covOp
      have h := crossCovOp_affine hZ0_lp hZ0_lp BY₀ (ContinuousLinearMap.id ℝ H_Z) 0 0
      simpa only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] using h
    rw [h1, h2, hBY₀, sub_self]
  have hRY_Z0 : crossCovOp Q₀ R_Y (fun p ↦ p.2.2) = 0 := by
    have h := crossCovOp_affine hεY_lp hZ0_lp L_ry (ContinuousLinearMap.id ℝ H_Z) 0 0
    simp only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at h
    have hfn : (fun p ↦ L_ry (εY p)) = R_Y := rfl
    rw [hfn, hεZ0, ContinuousLinearMap.comp_zero] at h
    exact h
  have hRY_εh0 : crossCovOp Q₀ R_Y εh = 0 := by
    dsimp only [R_Y]
    rw [crossCovOp_sub_left hεt_lp (memLp_comp_clm M_Y hεh_lp) hεh_lp]
    have h2 : crossCovOp Q₀ (fun p ↦ M_Y (εh p)) εh = M_Y ∘L covOp Q₀ εh := by
      unfold covOp
      have h := crossCovOp_affine hεh_lp hεh_lp M_Y
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d1))) 0 0
      simpa only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.comp_id] using h
    rw [h2, hMY, sub_self]
  let S_εZ : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) →
      WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) :=
    fun p ↦ inlL2 (εh p) + inrL2 p.2.2
  have hSεZ_lp : MemLp S_εZ 2 Q₀ := memLp_inl_add_inr hεh_lp hZ0_lp
  have hRY_SεZ0 : crossCovOp Q₀ R_Y S_εZ = 0 := by
    let J₁ : EuclideanSpace ℝ (Fin d1) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) := inlL2
    let J₂ : H_Z →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) := inrL2
    dsimp only [S_εZ]
    rw [crossCovOp_add_right hRY_lp (memLp_comp_clm J₁ hεh_lp) (memLp_comp_clm J₂ hZ0_lp)]
    have hc1 : crossCovOp Q₀ R_Y (fun p ↦ J₁ (εh p)) = 0 := by
      have h := crossCovOp_affine hRY_lp hεh_lp (ContinuousLinearMap.id ℝ H_Y) J₁ 0 0
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
      rw [h, hRY_εh0, ContinuousLinearMap.zero_comp]
    have hc2 : crossCovOp Q₀ R_Y (fun p ↦ J₂ p.2.2) = 0 := by
      have h := crossCovOp_affine hRY_lp hZ0_lp (ContinuousLinearMap.id ℝ H_Y) J₂ 0 0
      simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
      rw [h, hRY_Z0, ContinuousLinearMap.zero_comp]
    rw [hc1, hc2, add_zero]
  let L_uz : WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z) :=
    inlL2 ∘L (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z +
        basisHeadProj eY d1 ∘L BY₀ ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z) +
      inrL2 ∘L WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z
  have hUZ_aff : UZ_vec = fun p ↦ L_uz (S_εZ p) + inlL2 (basisHeadProj eY d1 m_base) := by
    funext p; apply (WithLp.equiv 2 _).injective; ext1
    · simp [UZ_vec, L_uz, S_εZ, εh, εY, inlL2, inrL2, map_sub]
    · simp [UZ_vec, L_uz, S_εZ, inlL2, inrL2]
  have hind_vec : IndepFun R_Y UZ_vec Q₀ := by
    refine (prop5_gaussian_indep_iff_crossCov_zero Q₀ hRY_m hUZ_m).2 ?_
    rw [hUZ_aff]
    have h := crossCovOp_affine hRY_lp hSεZ_lp (ContinuousLinearMap.id ℝ H_Y) L_uz 0
      (inlL2 (basisHeadProj eY d1 m_base))
    simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.id_comp] at h
    rw [h, hRY_SεZ0, ContinuousLinearMap.zero_comp]
  have hUZ_eq : (⇑(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z) ∘
      UZ_vec) = fun p ↦ (basisHeadProj eY d1 p.2.1, p.2.2) := by
    funext p; ext1 <;> simp [UZ_vec, inlL2, inrL2]
  simpa only [Function.id_comp, hUZ_eq] using hind_vec.comp measurable_id
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d1)) H_Z).continuous.measurable

private theorem exists_yBasis_cutoff_lift {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfY : ¬ FiniteDimensional ℝ H_Y)
    (dX : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) H_Y H_Z)) :
    let d1 := max dX 1
    ∃ (eY : HilbertBasis ℕ ℝ H_Y)
      (BY₀ : H_Z →L[ℝ] H_Y) (M_Y : EuclideanSpace ℝ (Fin d1) →L[ℝ] H_Y) (c_Y : H_Y)
      (ν_Y : Measure H_Y)
      (Q₁ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z)),
      IsGaussian ν_Y ∧
      LinearMap.ker (covOp ν_Y (id : H_Y → H_Y)).toLinearMap = ⊥ ∧
      Q₁ ∈ altClass (hilbertGaussianFLMClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z) ∧
      (Q₁.prod ν_Y).map (yBasisLiftMap eY dX d1 BY₀ M_Y c_Y) = Q₀ := by
  intro d1
  rcases mem_altClass.1 hQ₀ with ⟨hQ₀_flm, hQ₀_not_ci⟩
  rcases mem_hilbertGaussianFLMClass.1 hQ₀_flm with ⟨hQ₀_ns, ⟨BX₀, BY₀, hBX₀, hBY₀⟩, hAX₀_fn, _⟩
  obtain ⟨AX₀, hAX₀⟩ := hAX₀_fn inferInstance
  have : IsGaussian (Q₀.map packJointHilbert) := hQ₀_ns.1
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hQ₀_ns
  have hYZ_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) measurable_packJointHilbert hQ₀_ns.2
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (H_Y × H_Z)))
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_sndL2]; apply ContinuousLinearMap.ext; intro w; simp [inrL2]))
  have hYZ_fn : (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin dX)) (WithLp 2 (H_Y × H_Z))
        (packJointHilbert p)) =
      fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)) := by
    funext p; simp [packJointHilbert, inlL2, inrL2]
  rw [hYZ_fn] at hYZ_G_ker
  have : IsGaussian (Q₀.map fun p ↦ (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
    hYZ_G_ker.1
  have hpY_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have : IsGaussian (Q₀.map fun ω ↦ inlL2 ω.1 + inrL2 (inlL2 ω.2.1 + inrL2 ω.2.2)) := hQ₀_ns.1
  obtain ⟨eY, heY_tail⟩ := lemma5_gaussian_cond_dependence_basis_variant_ge hinfY Q₀
    measurable_fst hpY_m measurable_proj3
    hYZ_G_ker.2 AX₀ hAX₀
  have hd1_le : dX ≤ d1 := le_max_left dX 1
  have hCI_Y := heY_tail hd1_le
  let projY : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) →
      EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z :=
    fun p ↦ (p.1, basisHeadProj eY d1 p.2.1, p.2.2)
  have hprojY_m : Measurable projY :=
    measurable_fst.prodMk
      (((basisHeadProj eY d1).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)).prodMk measurable_proj3)
  let Q₁ := Q₀.map projY
  have : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff hprojY_m.aemeasurable).2 inferInstance
  let μY₀ : H_Y := Q₀[fun p ↦ p.2.1]
  let μZ₀ : H_Z := Q₀[fun p ↦ p.2.2]
  let m_base : H_Y := μY₀ - BY₀ μZ₀
  let εY : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ p.2.1 - m_base - BY₀ p.2.2
  let εh : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → EuclideanSpace ℝ (Fin d1) :=
    fun p ↦ basisHeadProj eY d1 (εY p)
  let εt : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ basisTailShiftProj eY d1 (εY p)
  have hεY_m : Measurable εY :=
    ((measurable_fst.comp measurable_snd).sub measurable_const).sub
      (BY₀.continuous.measurable.comp measurable_proj3)
  have hεh_m : Measurable εh := (basisHeadProj eY d1).continuous.measurable.comp hεY_m
  have hεt_m : Measurable εt := (basisTailShiftProj eY d1).continuous.measurable.comp hεY_m
  have hYZ_m0 : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
      (inlL2 p.2.1 + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
    (inlL2.continuous.measurable.comp (measurable_fst.comp measurable_snd)).add
      (inrL2.continuous.measurable.comp measurable_proj3)
  have hεYZ_G_ker := isGaussian_and_ker_covOp_affine (P := Q₀) hYZ_m0
    hYZ_G_ker.2 (yBasisResYZCLE BY₀).toContinuousLinearMap (-inlL2 m_base)
    (ker_adjoint_cle_eq_bot (yBasisResYZCLE BY₀))
  have hεYZ_fn : (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
      (yBasisResYZCLE BY₀).toContinuousLinearMap (inlL2 p.2.1 + inrL2 p.2.2) + (-inlL2 m_base)) =
      fun p ↦ (inlL2 (εY p) + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z)) := by
    funext p; apply (WithLp.equiv 2 _).injective; ext1
    · simp [yBasisResYZCLE, εY, inlL2, inrL2]; abel
    · simp [yBasisResYZCLE, inlL2, inrL2]
  rw [hεYZ_fn] at hεYZ_G_ker
  have : IsGaussian (Q₀.map fun p ↦ (inlL2 (εY p) + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
    hεYZ_G_ker.1
  have hεYZ_m : Measurable (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
      (inlL2 (εY p) + inrL2 p.2.2 : WithLp 2 (H_Y × H_Z))) :=
    (inlL2.continuous.measurable.comp hεY_m).add
      (inrL2.continuous.measurable.comp measurable_proj3)
  have hεY_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hεYZ_m
    hεYZ_G_ker.2 (WithLp.fstL 2 ℝ H_Y H_Z)
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_fstL2]; apply ContinuousLinearMap.ext; intro y; simp [inlL2]))
  have hεY_fn1 : (fun p ↦ WithLp.fstL 2 ℝ H_Y H_Z (inlL2 (εY p) + inrL2 p.2.2)) = εY := by
    funext p; simp [inlL2, inrL2]
  rw [hεY_fn1] at hεY_G_ker
  have : IsGaussian (Q₀.map εY) := hεY_G_ker.1
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (εt p) + inrL2 (εh p) : WithLp 2 (H_Y × EuclideanSpace ℝ (Fin d1)))) := by
    let L_th : H_Y →L[ℝ] WithLp 2 (H_Y × EuclideanSpace ℝ (Fin d1)) :=
      inlL2 ∘L basisTailShiftProj eY d1 + inrL2 ∘L basisHeadProj eY d1
    have hth_eq : (fun p ↦
        (inlL2 (εt p) + inrL2 (εh p) : WithLp 2 (H_Y × EuclideanSpace ℝ (Fin d1)))) =
        fun p ↦ L_th (εY p) := by
      funext p; simp [L_th, εt, εh]
    rw [hth_eq]; exact isGaussian_map_clm_comp hεY_m L_th
  have hεh_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hεY_m hεY_G_ker.2
    (basisHeadProj eY d1)
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_basisHeadProj]; exact basisHeadProj_comp_basisHeadIncl eY d1))
  obtain ⟨M_Y, hMY, _, _⟩ := prop7_gaussian_condDistrib_finDim_general Q₀ hεt_m hεh_m hεh_G_ker.2
  let R_Y : (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → H_Y :=
    fun p ↦ εt p - M_Y (εh p)
  have hRY_m : Measurable R_Y := hεt_m.sub (M_Y.continuous.measurable.comp hεh_m)
  let c_Y : H_Y :=
    basisTailShiftIncl eY d1 ((basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1) m_base)
  let T_Y := yBasisCutoffCLE eY dX d1 BY₀ M_Y
  let b_Y : WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (H_Y × H_Z)) :=
    packJointHilbert (0, c_Y, 0)
  have hTY_symm_pack : ∀ p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z,
      T_Y.symm (packJointHilbert p - b_Y) =
        inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p) := fun p ↦ by
    have h2 : ∀ v, basisHeadProj eY d1 (basisTailShiftIncl eY d1 v) = 0 := fun v ↦
      DFunLike.congr_fun (basisHeadProj_comp_basisTailShiftIncl eY d1) v
    have h4 : ∀ v, basisTailShiftProj eY d1 (basisTailShiftIncl eY d1 v) = v := fun v ↦
      DFunLike.congr_fun (basisTailShiftProj_comp_basisTailShiftIncl eY d1) v
    have hsub_pack : packJointHilbert p - b_Y =
        jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) H_Y H_Z (p.1, p.2.1 - c_Y, p.2.2) := by
      dsimp only [b_Y]
      rw [← jointHilbertCLE_apply, ← jointHilbertCLE_apply, ← map_sub]
      rcases p with ⟨_, _, _⟩; congr 1; ext <;> simp
    rw [hsub_pack]
    dsimp only [T_Y, yBasisCutoffCLE, ContinuousLinearEquiv.symm_trans_apply]
    rw [(jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) H_Y H_Z).symm_apply_apply]
    have hprod_inv : (yBasisProdCLE eY dX d1 BY₀ M_Y).symm (p.1, p.2.1 - c_Y, p.2.2) =
        (projY p, R_Y p) := by
      change ((p.1, basisHeadProj eY d1 (p.2.1 - c_Y), p.2.2),
        (basisTailShiftProj eY d1 - M_Y ∘L basisHeadProj eY d1)
          ((p.2.1 - c_Y) - BY₀ p.2.2)) = (projY p, R_Y p)
      dsimp only [projY, R_Y, εt, εh, εY, c_Y]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_
      · rw [map_sub, h2, sub_zero]
      · simp only [sub_apply, ContinuousLinearMap.comp_apply,
          map_sub, h2, h4]
        abel
    rw [hprod_inv]
    apply (WithLp.equiv 2 _).injective; ext1 <;> simp [inlL2, inrL2]
  have hpairY_G_ker := isGaussian_and_ker_covOp_affine (P := Q₀) measurable_packJointHilbert
    hQ₀_ns.2 T_Y.symm.toContinuousLinearMap (-T_Y.symm b_Y) (ker_adjoint_cle_eq_bot T_Y.symm)
  have hpairY_fn : (fun p ↦ T_Y.symm.toContinuousLinearMap (packJointHilbert p) +
      (-T_Y.symm b_Y)) =
      fun p ↦ (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p) :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y)) := by
    funext p; rw [← hTY_symm_pack p, map_sub, sub_eq_add_neg]; rfl
  rw [hpairY_fn] at hpairY_G_ker
  have : IsGaussian (Q₀.map fun p ↦
      (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p) :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y))) :=
    hpairY_G_ker.1
  have hpairY_m : Measurable (fun p ↦
      (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p) :
        WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y))) :=
    (inlL2.continuous.measurable.comp
      ((packXYFlat dX d1 H_Z).continuous.measurable.comp hprojY_m)).add
      (inrL2.continuous.measurable.comp hRY_m)
  let ν_Y : Measure H_Y := Q₀.map R_Y
  have hRY_G_ker := isGaussian_and_ker_covOp_comp (P := Q₀) hpairY_m
    hpairY_G_ker.2
    (WithLp.sndL 2 ℝ (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z)) H_Y)
    (ker_adjoint_eq_bot_of_comp_adjoint_eq_id (by
      rw [adjoint_sndL2]; apply ContinuousLinearMap.ext; intro y; simp [inrL2]))
  have hRY_fn : (fun p ↦
      WithLp.sndL 2 ℝ (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z)) H_Y
        (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p))) = R_Y := by
    funext p; simp [inlL2, inrL2]
  rw [hRY_fn] at hRY_G_ker
  have : IsGaussian ν_Y := hRY_G_ker.1
  let eFlatY : WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX) × WithLp 2 (EuclideanSpace ℝ (Fin d1) × H_Z)) :=
    (packXYFlat dX d1 H_Z).symm.trans
      (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z)
  have hQ₁_ns : Q₁ ∈ hilbertNonsingularGaussianClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z := by
    let pFst : WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) × H_Y) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z) :=
      WithLp.fstL 2 ℝ (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z)) H_Y
    have hker_comp : LinearMap.ker
        (adjoint (eFlatY.toContinuousLinearMap ∘L pFst)).toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      change (adjoint (eFlatY.toContinuousLinearMap ∘L pFst)) w = 0 at hw
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, adjoint_fstL2] at hw
      have hw0 : adjoint eFlatY.toContinuousLinearMap w = 0 := by
        simpa [pFst, inlL2] using congrArg pFst hw
      exact (LinearMap.ker_eq_bot'.1 (ker_adjoint_cle_eq_bot eFlatY)) w hw0
    have h0 := isGaussian_and_ker_covOp_comp (P := Q₀) hpairY_m
      hpairY_G_ker.2 (eFlatY.toContinuousLinearMap ∘L pFst) hker_comp
    have hfn : (fun p ↦ (eFlatY.toContinuousLinearMap ∘L pFst)
        (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p))) =
        fun p ↦ packJointHilbert (projY p) := by
      funext p
      dsimp [eFlatY]
      have hfst : pFst (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p)) =
          packXYFlat dX d1 H_Z (projY p) := by simp [pFst, inlL2, inrL2]
      rw [hfst, (packXYFlat dX d1 H_Z).symm_apply_apply]
    rw [hfn] at h0
    have hmap_Q₁ : Q₁.map packJointHilbert = Q₀.map (fun p ↦ packJointHilbert (projY p)) :=
      Measure.map_map measurable_packJointHilbert hprojY_m
    have hGQ₁ : IsGaussian (Q₁.map packJointHilbert) := by rw [hmap_Q₁]; exact h0.1
    have : IsGaussian (Q₁.map packJointHilbert) := hGQ₁
    refine ⟨hGQ₁, ?_⟩
    have hlp1 : MemLp (packJointHilbert : _ → _) 2 Q₁ :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
        IsGaussian.memLp_two_id
    have hpack_projY_m : Measurable (fun p ↦ packJointHilbert (projY p)) :=
      measurable_packJointHilbert.comp hprojY_m
    have hlp2 : MemLp (fun p ↦ packJointHilbert (projY p)) 2 Q₀ :=
      (memLp_map_measure_iff aestronglyMeasurable_id hpack_projY_m.aemeasurable).1
        (by rw [← hmap_Q₁]; exact IsGaussian.memLp_two_id)
    rw [covOp_eq_centeredCovarianceOperator hlp1, hmap_Q₁,
      ← covOp_eq_centeredCovarianceOperator hlp2]
    exact h0.2
  have hJ_Q₀ : MemLp (packJointHilbert : _ → _) 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hY0_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.1) 2 Q₀ :=
    memLp_snd_fst_of_pack hJ_Q₀
  have hZ0_lp : MemLp (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.2) 2 Q₀ :=
    memLp_snd_snd_of_pack hJ_Q₀
  have hQ₁_flm : Q₁ ∈ hilbertGaussianFLMClass
      (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin d1)) H_Z := by
    refine mem_hilbertGaussianFLMClass_of_finDim_XY hQ₁_ns ⟨BX₀, basisHeadProj eY d1 ∘L BY₀, ?_, ?_⟩
    · have : IsGaussian (Q₁.map packJointHilbert) := hQ₁_ns.1
      have hJ₁ : MemLp (packJointHilbert : _ → _) 2 Q₁ :=
        (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
          IsGaussian.memLp_two_id
      have hX₁ : MemLp (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
          q.1) 2 Q₁ := memLp_fst_of_pack hJ₁
      have hZ₁ : MemLp (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
          q.2.2) 2 Q₁ := memLp_snd_snd_of_pack hJ₁
      have hZ_eq : covOp Q₁ (fun q ↦ q.2.2) = covOp Q₀ (fun p ↦ p.2.2) := by
        unfold covOp; dsimp only [Q₁]
        exact crossCovOp_map_eq hprojY_m measurable_proj3 measurable_proj3 hZ₁ hZ₁
      have hXZ_eq : crossCovOp Q₁ (fun q ↦ q.1) (fun q ↦ q.2.2) =
          crossCovOp Q₀ (fun p ↦ p.1) (fun p ↦ p.2.2) := by
        dsimp only [Q₁]
        exact crossCovOp_map_eq hprojY_m measurable_fst measurable_proj3 hX₁ hZ₁
      rw [hZ_eq, hXZ_eq, hBX₀]
    · have : IsGaussian (Q₁.map packJointHilbert) := hQ₁_ns.1
      have hJ₁ : MemLp (packJointHilbert : _ → _) 2 Q₁ :=
        (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
          IsGaussian.memLp_two_id
      have hU₁ : MemLp (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
          q.2.1) 2 Q₁ := memLp_snd_fst_of_pack hJ₁
      have hZ₁ : MemLp (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦
          q.2.2) 2 Q₁ := memLp_snd_snd_of_pack hJ₁
      have hqU_m : Measurable
          (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.1) :=
        measurable_fst.comp measurable_snd
      have hZ_eq : covOp Q₁ (fun q ↦ q.2.2) = covOp Q₀ (fun p ↦ p.2.2) := by
        unfold covOp; dsimp only [Q₁]
        exact crossCovOp_map_eq hprojY_m measurable_proj3 measurable_proj3 hZ₁ hZ₁
      have hUZ_eq : crossCovOp Q₁ (fun q ↦ q.2.1) (fun q ↦ q.2.2) =
          basisHeadProj eY d1 ∘L crossCovOp Q₀ (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
        have hpull : crossCovOp Q₁ (fun q ↦ q.2.1) (fun q ↦ q.2.2) =
            crossCovOp Q₀ (fun p ↦ basisHeadProj eY d1 p.2.1) (fun p ↦ p.2.2) := by
          dsimp only [Q₁]
          exact crossCovOp_map_eq hprojY_m hqU_m measurable_proj3 hU₁ hZ₁
        rw [hpull]
        have haff := crossCovOp_affine hY0_lp hZ0_lp (basisHeadProj eY d1)
          (ContinuousLinearMap.id ℝ H_Z) 0 0
        simpa only [add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.comp_id] using haff
      rw [ContinuousLinearMap.comp_assoc, hZ_eq, hBY₀, hUZ_eq]
  have hRY_UZ_ind : IndepFun R_Y (fun p ↦ (basisHeadProj eY d1 p.2.1, p.2.2)) Q₀ :=
    indepFun_yBasisResidual eY dX d1 BY₀ M_Y m_base hQ₀_ns.1 hBY₀ hMY
  have hCI_RY : CondIndepRV Q₀ (fun p ↦ p.1) R_Y
      (fun p ↦ (basisHeadProj eY d1 p.2.1, p.2.2)) := by
    have h1 := hCI_Y.comp_right (measurable_seqToHilbert eY)
    have hseq : (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        seqToHilbert eY (fun k : ℕ ↦ ⟪p.2.1, eY (d1 + k)⟫_ℝ)) =
        fun p ↦ basisTailShiftProj eY d1 p.2.1 := by
      funext p; exact seqToHilbert_inner_tail eY d1 p.2.1
    rw [hseq] at h1
    let eH : ((Fin d1 → ℝ) × H_Z) ≃ᵐ (EuclideanSpace ℝ (Fin d1) × H_Z) :=
      ((EuclideanSpace.equiv (Fin d1) ℝ).symm.toHomeomorph.toMeasurableEquiv).prodCongr
        (MeasurableEquiv.refl H_Z)
    have h2 : CondIndepRV Q₀ (fun p ↦ p.1) (fun p ↦ basisTailShiftProj eY d1 p.2.1)
        (fun p ↦ (basisHeadProj eY d1 p.2.1, p.2.2)) :=
      h1.of_mutual_cond eH.measurable eH.symm.measurable
        (fun p ↦ Prod.ext (by ext i; exact basisHeadProj_apply_ofLp eY d1 p.2.1 i) rfl)
        (fun p ↦ Prod.ext (funext fun i ↦ (basisHeadProj_apply_ofLp eY d1 p.2.1 i).symm) rfl)
    have h3 := condIndepRV_prod_self_comp measurable_fst
      ((basisTailShiftProj eY d1).continuous.measurable.comp (measurable_fst.comp measurable_snd))
      (((basisHeadProj eY d1).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)).prodMk measurable_proj3)
      h2
      (φX := fun a ↦ a.1)
      (φY := fun b : H_Y × (EuclideanSpace ℝ (Fin d1) × H_Z) ↦
        (b.1 - basisTailShiftProj eY d1 (m_base + BY₀ b.2.2)) -
          M_Y (b.2.1 - basisHeadProj eY d1 (m_base + BY₀ b.2.2)))
      measurable_fst
      (((measurable_fst.sub
        ((basisTailShiftProj eY d1).continuous.measurable.comp
          (measurable_const.add
            (BY₀.continuous.measurable.comp measurable_proj3)))).sub
        (M_Y.continuous.measurable.comp
          ((measurable_fst.comp measurable_snd).sub
            ((basisHeadProj eY d1).continuous.measurable.comp
              (measurable_const.add
                (BY₀.continuous.measurable.comp measurable_proj3)))))))
      (MeasurableEquiv.refl _)
    have hRY_eq : (fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦
        (basisTailShiftProj eY d1 p.2.1 - basisTailShiftProj eY d1 (m_base + BY₀ p.2.2)) -
          M_Y (basisHeadProj eY d1 p.2.1 - basisHeadProj eY d1 (m_base + BY₀ p.2.2))) = R_Y := by
      funext p; dsimp only [R_Y, εt, εh, εY]; simp only [map_sub, map_add]; abel
    simpa only [Function.comp_apply, MeasurableEquiv.refl_apply, hRY_eq] using h3
  have hprod_Y : Q₀.map (fun p ↦ (projY p, R_Y p)) = Q₁.prod ν_Y :=
    map_prod_eq_prod_of_condIndepRV_of_indepFun measurable_fst
      (((basisHeadProj eY d1).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)).prodMk measurable_proj3)
      hRY_m hCI_RY hRY_UZ_ind
  let liftY := yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  have hliftY_m := measurable_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  have hliftY_Q : (Q₁.prod ν_Y).map liftY = Q₀ := by
    rw [← hprod_Y, Measure.map_map hliftY_m (hprojY_m.prodMk hRY_m)]
    have hcomp : (liftY ∘ fun p ↦ (projY p, R_Y p)) = id := by
      funext p
      have h1 := T_Y.apply_symm_apply (packJointHilbert p - b_Y)
      rw [hTY_symm_pack p] at h1
      have h2 : packJointHilbert (liftY (projY p, R_Y p)) =
          T_Y (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p)) + b_Y := by
        have hw_prod : (WithLp.prodContinuousLinearEquiv 2 ℝ
            (WithLp 2 (EuclideanSpace ℝ (Fin dX ⊕ Fin d1) × H_Z)) H_Y)
            (inlL2 (packXYFlat dX d1 H_Z (projY p)) + inrL2 (R_Y p)) =
            (packXYFlat dX d1 H_Z (projY p), R_Y p) := by
          ext1 <;> simp [inlL2, inrL2]
        dsimp only [T_Y, yBasisCutoffCLE, b_Y, ContinuousLinearEquiv.trans_apply]
        rw [hw_prod]
        dsimp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
        rw [(packXYFlat dX d1 H_Z).symm_apply_apply]
        rw [← jointHilbertCLE_apply (0, c_Y, 0), ← map_add, ← jointHilbertCLE_apply]
        congr 1
        refine Prod.ext (by simp [liftY, yBasisLiftMap, yBasisProdCLE])
          (Prod.ext rfl (by simp [liftY, yBasisLiftMap, yBasisProdCLE]))
      rw [h1, sub_add_cancel] at h2
      exact (jointHilbertCLE (EuclideanSpace ℝ (Fin dX)) H_Y H_Z).injective h2
    rw [hcomp, Measure.map_id]
  have hQ₁_not_ci : ¬ IsCondIndepLaw Q₁ := fun hci ↦
    hQ₀_not_ci (by
      rw [← hliftY_Q]
      exact isCondIndepLaw_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y ν_Y Q₁ hci)
  have hRY_lp0 : MemLp R_Y 2 Q₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hRY_m.aemeasurable).1
      (by change MemLp id 2 ν_Y; exact IsGaussian.memLp_two_id)
  have hker_νY : LinearMap.ker (covOp ν_Y (id : H_Y → H_Y)).toLinearMap = ⊥ := by
    rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      ← covOp_eq_centeredCovarianceOperator hRY_lp0]
    exact hRY_G_ker.2
  exact ⟨eY, BY₀, M_Y, c_Y, ν_Y, Q₁, hRY_G_ker.1, hker_νY,
    mem_altClass.2 ⟨hQ₁_flm, hQ₁_not_ci⟩, hliftY_Q⟩

/-- Core reduction of **Theorem 1 (`article.tex:2034–2048`)** when $H_X = \mathbb{R}^{d_X}$ and
both $H_Y$ and $H_Z$ are infinite-dimensional: apply Lemma 5 to project $Y \mapsto Y_{< d_1}$
($d_1 = \max(d_X, 1)$), lift planted nulls back to $H_Y$ via the $Z$-orthogonalized conditional
residual $R_Y = \varepsilon_{Y, \ge d_1} - M_Y \varepsilon_{Y, < d_1}$, and invoke Theorem 8. -/
theorem thm1_euclideanX_infiniteY_hard {H_Y H_Z : Type*}
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    (hinfY : ¬ FiniteDimensional ℝ H_Y) (hinfZ : ¬ FiniteDimensional ℝ H_Z)
    (n dX : ℕ)
    {Q₀ : Measure (EuclideanSpace ℝ (Fin dX) × H_Y × H_Z)}
    (hQ₀ : Q₀ ∈ altClass (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) H_Y H_Z))
    {ψ : (Fin n → EuclideanSpace ℝ (Fin dX) × H_Y × H_Z) → ℝ}
    (hψ : IsTestFunction ψ) {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass
        (hilbertGaussianFLMClass (EuclideanSpace ℝ (Fin dX)) H_Y H_Z) Q₀,
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n Q₀) ψ ≤ α := by
  let d1 := max dX 1
  obtain ⟨eY, BY₀, M_Y, c_Y, ν_Y, Q₁, hνY_G, hker_νY, hQ₁_alt, hliftY_Q⟩ :=
    exists_yBasis_cutoff_lift hinfY dX hQ₀
  have : IsGaussian ν_Y := hνY_G
  have : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
      (mem_hilbertGaussianFLMClass.1 (mem_altClass.1 hQ₀).1).1
  have : IsProbabilityMeasure Q₁ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass
      (mem_hilbertGaussianFLMClass.1 (mem_altClass.1 hQ₁_alt).1).1
  let liftY := yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  have hliftY_m := measurable_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y
  obtain ⟨ψ₁, hψ₁, hrej₁⟩ := exists_averaged_test_of_lift n ν_Y hliftY_m hψ
  have hpow_eq : rejectionProb (iidSampleLaw n Q₀) ψ = rejectionProb (iidSampleLaw n Q₁) ψ₁ := by
    rw [hrej₁ Q₁, hliftY_Q]
  rw [hpow_eq]
  refine thm8_gaussian_finiteDim_XY_infiniteDim_Z_hard hinfZ n dX d1 hQ₁_alt hψ₁ fun P₁ hP₁ ↦ ?_
  rw [mem_marginalMatchedNullClass] at hP₁
  have hP₁_ns := (mem_hilbertGaussianFLMClass.1 hP₁.1.1).1
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP₁_ns
  rw [hrej₁ P₁]
  let P_lift := (P₁.prod ν_Y).map liftY
  have hPlift_Z : P_lift.map (fun p ↦ p.2.2) = Q₀.map (fun p ↦ p.2.2) := by
    have hZ_l : ∀ (μ : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z))
        [IsProbabilityMeasure μ],
        ((μ.prod ν_Y).map liftY).map (fun p ↦ p.2.2) = μ.map (fun q ↦ q.2.2) := fun μ _ ↦ by
      rw [Measure.map_map measurable_proj3 hliftY_m]
      have hc : ((fun p : EuclideanSpace ℝ (Fin dX) × H_Y × H_Z ↦ p.2.2) ∘ liftY) =
          (fun q : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin d1) × H_Z ↦ q.2.2) ∘
            Prod.fst := rfl
      rw [hc, ← Measure.map_map measurable_proj3 measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
    dsimp only [P_lift]
    rw [hZ_l P₁, hP₁.2, ← hZ_l Q₁, hliftY_Q]
  have hPlift_flm :=
    yBasisLiftMap_mem_flm hinfY eY dX d1 BY₀ M_Y c_Y ν_Y hker_νY hP₁.1.1
  exact hsize P_lift (mem_marginalMatchedNullClass.2
    ⟨⟨hPlift_flm, isCondIndepLaw_yBasisLiftMap eY dX d1 BY₀ M_Y c_Y ν_Y P₁ hP₁.1.2⟩, hPlift_Z⟩)

end Papers.arxiv_2101_07108
