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

public import Papers.arxiv_2101_07108.GaussianBasisCounterexamples
public import Papers.arxiv_2101_07108.GaussianHardnessFiniteDim

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Joint Non-Singular Hilbert Gaussian Carrier and Auxiliary-Noise Lifting

Foundational bridge between finite-dimensional multivariate Gaussian conditional independence
testing (`mvNonsingularGaussianClass`) and infinite-dimensional Hilbertian Gaussian testing
(`hilbertNonsingularGaussianClass`) for Lundborg, Shah, and Peters (2021/2022)
(`arXiv:2101.07108v3`):

* `packJointHilbert`, `jointHilbertCLE`, `hilbertNonsingularGaussianClass`,
  `isGaussian_and_ker_covOp_affine`, `map_affine_mem_hilbertNonsingularGaussianClass`, and
  `hilbertNonsingularGaussianClass_euclidean_eq`;
* `map_prod_eq_prod_of_condIndepRV_of_indepFun`, `condIndepRV_prod_aux_cond`,
  `condIndepRV_fst_snd_given_fst`, `iidSampleLaw_prod_zip`, and `exists_averaged_test_of_lift`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Joint Hilbert Carrier and Equivalence with `mvNonsingularGaussianClass` -/

/-- Orthogonal $L^2$-direct-sum packing $(x, y, z) \mapsto (x, (y, z))$ into
$H_X \oplus_2 (H_Y \oplus_2 H_Z)$. -/
@[expose]
noncomputable def packJointHilbert {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (p : H_X × H_Y × H_Z) :
    WithLp 2 (H_X × WithLp 2 (H_Y × H_Z)) :=
  inlL2 p.1 + inrL2 (inlL2 p.2.1 + inrL2 p.2.2)

/-- Continuous linear equivalence between $H_X \times H_Y \times H_Z$ and
$H_X \oplus_2 (H_Y \oplus_2 H_Z)$ whose underlying map is `packJointHilbert`. -/
@[expose]
noncomputable def jointHilbertCLE (H_X H_Y H_Z : Type*)
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] :
    (H_X × H_Y × H_Z) ≃L[ℝ] WithLp 2 (H_X × WithLp 2 (H_Y × H_Z)) where
  toFun := packJointHilbert
  map_add' p q := by
    apply (WithLp.equiv 2 _).injective; ext1
    · simp [packJointHilbert, inlL2, inrL2]
    · apply (WithLp.equiv 2 _).injective; ext1 <;>
        simp [packJointHilbert, inlL2, inrL2]
  map_smul' c p := by
    apply (WithLp.equiv 2 _).injective; ext1
    · simp [packJointHilbert, inlL2, inrL2]
    · apply (WithLp.equiv 2 _).injective; ext1 <;>
        simp [packJointHilbert, inlL2, inrL2, smul_add]
  invFun w :=
    (WithLp.fstL 2 ℝ H_X (WithLp 2 (H_Y × H_Z)) w,
      WithLp.fstL 2 ℝ H_Y H_Z (WithLp.sndL 2 ℝ H_X (WithLp 2 (H_Y × H_Z)) w),
      WithLp.sndL 2 ℝ H_Y H_Z (WithLp.sndL 2 ℝ H_X (WithLp 2 (H_Y × H_Z)) w))
  left_inv p := by
    rcases p with ⟨x, y, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [packJointHilbert, inlL2, inrL2]
  right_inv w := by
    apply (WithLp.equiv 2 _).injective; ext1
    · simp [packJointHilbert, inlL2, inrL2]
    · apply (WithLp.equiv 2 _).injective; ext1 <;>
        simp [packJointHilbert, inlL2, inrL2]
  continuous_toFun :=
    ((inlL2 : H_X →L[ℝ] WithLp 2 (H_X × WithLp 2 (H_Y × H_Z))).continuous.comp continuous_fst).add
      ((inrL2 : WithLp 2 (H_Y × H_Z) →L[ℝ]
        WithLp 2 (H_X × WithLp 2 (H_Y × H_Z))).continuous.comp
        (((inlL2 : H_Y →L[ℝ] WithLp 2 (H_Y × H_Z)).continuous.comp
          (continuous_fst.comp continuous_snd)).add
          ((inrL2 : H_Z →L[ℝ] WithLp 2 (H_Y × H_Z)).continuous.comp
            (continuous_snd.comp continuous_snd))))
  continuous_invFun := by fun_prop

@[simp]
theorem jointHilbertCLE_apply {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    (p : H_X × H_Y × H_Z) :
    jointHilbertCLE H_X H_Y H_Z p = packJointHilbert p := rfl

theorem measurable_packJointHilbert {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z] :
    Measurable (packJointHilbert : H_X × H_Y × H_Z → _) :=
  (jointHilbertCLE H_X H_Y H_Z).continuous.measurable

/-- The family of jointly Gaussian distributions on $H_X \times H_Y \times H_Z$ with injective joint
covariance operator (§2 & Appendix A.2, `article.tex:405–408, 1977`). -/
@[expose]
def hilbertNonsingularGaussianClass (H_X H_Y H_Z : Type*)
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z] [MeasurableSpace H_Z] :
    Set (Measure (H_X × H_Y × H_Z)) :=
  {P | IsGaussian (P.map packJointHilbert) ∧
    LinearMap.ker (covOp P packJointHilbert).toLinearMap = ⊥}

@[simp]
theorem mem_hilbertNonsingularGaussianClass {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X] [MeasurableSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y] [MeasurableSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z] [MeasurableSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)} :
    P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z ↔
      IsGaussian (P.map packJointHilbert) ∧
        LinearMap.ker (covOp P packJointHilbert).toLinearMap = ⊥ :=
  Iff.rfl

theorem isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass {H_X H_Y H_Z : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z) :
    IsProbabilityMeasure P := by
  have : IsGaussian (P.map (jointHilbertCLE H_X H_Y H_Z)) := hP.1
  have hP_eq : P = (P.map (jointHilbertCLE H_X H_Y H_Z)).map
      (jointHilbertCLE H_X H_Y H_Z).symm := by
    rw [Measure.map_map (jointHilbertCLE H_X H_Y H_Z).symm.continuous.measurable
      (jointHilbertCLE H_X H_Y H_Z).continuous.measurable]
    have hcomp : ((jointHilbertCLE H_X H_Y H_Z).symm ∘ jointHilbertCLE H_X H_Y H_Z) = id := by
      funext p; exact (jointHilbertCLE H_X H_Y H_Z).symm_apply_apply p
    rw [hcomp, Measure.map_id]
  rw [hP_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (jointHilbertCLE H_X H_Y H_Z).symm.continuous.measurable.aemeasurable).2 inferInstance

/-- Quadratic-form vanishing implies operator vanishing for `covOp`: if
$\langle \mathrm{Cov}_P(J) u, u \rangle = 0$ for an $L^2$ random variable $J$, then
$\mathrm{Cov}_P(J) u = 0$. -/
theorem covOp_apply_eq_zero_of_inner_self_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Ω → E} (hJ : MemLp J 2 P)
    {u : E} (hu : ⟪covOp P J u, u⟫_ℝ = 0) :
    covOp P J u = 0 := by
  let C := covOp P J
  let v := C u
  have hnonneg : ∀ w : E, 0 ≤ ⟪C w, w⟫_ℝ := fun w ↦ by
    dsimp only [C, covOp]
    rw [inner_crossCovOp hJ hJ w w]
    exact integral_nonneg fun ω ↦ mul_self_nonneg _
  have hsym : ∀ a b : E, ⟪C a, b⟫_ℝ = ⟪C b, a⟫_ℝ := fun a b ↦ by
    dsimp only [C, covOp]
    rw [inner_crossCovOp hJ hJ b a, inner_crossCovOp hJ hJ a b]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  let B : ℝ := ⟪C v, v⟫_ℝ
  have hB0 : 0 ≤ B := hnonneg v
  let D : ℝ := B + 1
  have hD_pos : 0 < D := by linarith
  let t : ℝ := ‖v‖ ^ 2 / D
  have hquad := hnonneg (u - t • v)
  have hexp : ⟪C (u - t • v), u - t • v⟫_ℝ = -2 * t * ‖v‖ ^ 2 + t ^ 2 * B := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real]
    have hvu : ⟪C v, u⟫_ℝ = ‖v‖ ^ 2 := by
      rw [hsym v u]; exact real_inner_self_eq_norm_sq v
    change ⟪C u, u⟫_ℝ - t * ⟪v, v⟫_ℝ - (t * ⟪C v, u⟫_ℝ - t * (t * B)) = _
    rw [hu, hvu, real_inner_self_eq_norm_sq v]
    ring
  rw [hexp] at hquad
  have hmul : 0 ≤ (-2 * t * ‖v‖ ^ 2 + t ^ 2 * B) * D ^ 2 :=
    mul_nonneg hquad (sq_nonneg D)
  have hsimp : (-2 * t * ‖v‖ ^ 2 + t ^ 2 * B) * D ^ 2 = -(‖v‖ ^ 4 * (B + 2)) := by
    dsimp only [t]
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    field_simp [hD_ne]
    dsimp only [D]
    ring
  rw [hsimp] at hmul
  have hv4 : ‖v‖ ^ 4 ≤ 0 := by nlinarith
  have hv0 : ‖v‖ = 0 := by
    by_contra hne
    have : 0 < ‖v‖ ^ 4 := pow_pos (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)) 4
    linarith
  exact norm_eq_zero.1 hv0

/-- Affine pushforward of a Gaussian random variable with injective covariance along a bounded
operator $L$ with injective adjoint remains Gaussian with injective covariance. -/
theorem isGaussian_and_ker_covOp_affine {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → E} (hJ : Measurable J) [IsGaussian (P.map J)]
    (hkerJ : LinearMap.ker (covOp P J).toLinearMap = ⊥)
    (L : E →L[ℝ] F) (b : F)
    (hkerL : LinearMap.ker (adjoint L).toLinearMap = ⊥) :
    IsGaussian (P.map fun ω ↦ L (J ω) + b) ∧
      LinearMap.ker (covOp P (fun ω ↦ L (J ω) + b)).toLinearMap = ⊥ := by
  refine ⟨isGaussian_map_clm_add_const hJ L b, ?_⟩
  have hJ_lp : MemLp J 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hJ.aemeasurable).1 IsGaussian.memLp_two_id
  unfold covOp
  rw [crossCovOp_affine hJ_lp hJ_lp L L b b, LinearMap.ker_eq_bot']
  intro y hy
  change L (covOp P J (adjoint L y)) = 0 at hy
  have hinner : ⟪covOp P J (adjoint L y), adjoint L y⟫_ℝ = 0 := by
    rw [adjoint_inner_right L, hy, inner_zero_left]
  have hCu : covOp P J (adjoint L y) = 0 :=
    covOp_apply_eq_zero_of_inner_self_eq_zero hJ_lp hinner
  have hu : adjoint L y = 0 := (LinearMap.ker_eq_bot'.1 hkerJ) _ hCu
  exact (LinearMap.ker_eq_bot'.1 hkerL) _ hu

theorem isGaussian_and_ker_covOp_comp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → E} (hJ : Measurable J) [IsGaussian (P.map J)]
    (hkerJ : LinearMap.ker (covOp P J).toLinearMap = ⊥)
    (L : E →L[ℝ] F)
    (hkerL : LinearMap.ker (adjoint L).toLinearMap = ⊥) :
    IsGaussian (P.map fun ω ↦ L (J ω)) ∧
      LinearMap.ker (covOp P (fun ω ↦ L (J ω))).toLinearMap = ⊥ := by
  simpa only [add_zero] using isGaussian_and_ker_covOp_affine hJ hkerJ L 0 hkerL

theorem ker_adjoint_eq_bot_of_comp_adjoint_eq_id {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ F) :
    LinearMap.ker (adjoint L).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro y hy
  change adjoint L y = 0 at hy
  have h := congrArg (fun T : F →L[ℝ] F ↦ T y) hL
  dsimp at h
  change L (adjoint L y) = y at h
  rw [hy, map_zero] at h
  exact h.symm

theorem ker_adjoint_cle_eq_bot {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (E_eq : E ≃L[ℝ] F) :
    LinearMap.ker (adjoint E_eq.toContinuousLinearMap).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro y hy
  change adjoint E_eq.toContinuousLinearMap y = 0 at hy
  apply ext_inner_left ℝ
  intro v
  have hv : v = E_eq.toContinuousLinearMap (E_eq.symm v) := (E_eq.apply_symm_apply v).symm
  rw [inner_zero_right, hv, ← adjoint_inner_right E_eq.toContinuousLinearMap, hy, inner_zero_right]

/-- Any continuous affine equivalence on $H_X \times H_Y \times H_Z$ preserves
`hilbertNonsingularGaussianClass`. -/
theorem map_affine_mem_hilbertNonsingularGaussianClass {H_X H_Y H_Z H_X' H_Y' H_Z' : Type*}
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X'] [InnerProductSpace ℝ H_X'] [CompleteSpace H_X']
    [SecondCountableTopology H_X'] [MeasurableSpace H_X'] [BorelSpace H_X']
    [NormedAddCommGroup H_Y'] [InnerProductSpace ℝ H_Y'] [CompleteSpace H_Y']
    [SecondCountableTopology H_Y'] [MeasurableSpace H_Y'] [BorelSpace H_Y']
    [NormedAddCommGroup H_Z'] [InnerProductSpace ℝ H_Z'] [CompleteSpace H_Z']
    [SecondCountableTopology H_Z'] [MeasurableSpace H_Z'] [BorelSpace H_Z']
    {P : Measure (H_X × H_Y × H_Z)}
    (hP : P ∈ hilbertNonsingularGaussianClass H_X H_Y H_Z)
    (E : (H_X × H_Y × H_Z) ≃L[ℝ] (H_X' × H_Y' × H_Z'))
    (c : H_X' × H_Y' × H_Z') :
    P.map (fun p ↦ E p + c) ∈ hilbertNonsingularGaussianClass H_X' H_Y' H_Z' := by
  have : IsGaussian (P.map packJointHilbert) := hP.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass hP
  let J₁ := jointHilbertCLE H_X H_Y H_Z
  let J₂ := jointHilbertCLE H_X' H_Y' H_Z'
  let L_cle := J₁.symm.trans (E.trans J₂)
  have hf_meas : Measurable fun p : H_X × H_Y × H_Z ↦ E p + c :=
    E.continuous.measurable.add measurable_const
  have : IsProbabilityMeasure (P.map fun p ↦ E p + c) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).2 inferInstance
  have hmap_eq : (P.map fun p ↦ E p + c).map packJointHilbert =
      P.map (fun p ↦ L_cle.toContinuousLinearMap (packJointHilbert p) + J₂ c) := by
    rw [Measure.map_map measurable_packJointHilbert hf_meas]
    congr 1; funext p
    change J₂ (E p + c) = J₂ (E (J₁.symm (J₁ p))) + J₂ c
    rw [J₁.symm_apply_apply, map_add]
  have haff := isGaussian_and_ker_covOp_affine (P := P) measurable_packJointHilbert hP.2
    L_cle.toContinuousLinearMap (J₂ c) (ker_adjoint_cle_eq_bot L_cle)
  have : IsGaussian (P.map fun p ↦ L_cle.toContinuousLinearMap (packJointHilbert p) + J₂ c) :=
    haff.1
  have hG2 : IsGaussian ((P.map fun p ↦ E p + c).map packJointHilbert) := by
    rw [hmap_eq]; exact haff.1
  have : IsGaussian ((P.map fun p ↦ E p + c).map packJointHilbert) := hG2
  refine ⟨hG2, ?_⟩
  have hlp1 : MemLp (packJointHilbert : H_X' × H_Y' × H_Z' → _) 2 (P.map fun p ↦ E p + c) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
      IsGaussian.memLp_two_id
  have hlp2_meas : Measurable (fun p : H_X × H_Y × H_Z ↦
      L_cle.toContinuousLinearMap (packJointHilbert p) + J₂ c) :=
    (L_cle.continuous.measurable.comp measurable_packJointHilbert).add measurable_const
  have hlp2 : MemLp (fun p : H_X × H_Y × H_Z ↦
      L_cle.toContinuousLinearMap (packJointHilbert p) + J₂ c) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlp2_meas.aemeasurable).1
      IsGaussian.memLp_two_id
  have hcov_eq : covOp (P.map fun p ↦ E p + c) packJointHilbert =
      covOp P (fun p ↦ L_cle.toContinuousLinearMap (packJointHilbert p) + J₂ c) := by
    rw [covOp_eq_centeredCovarianceOperator hlp1, hmap_eq,
      ← covOp_eq_centeredCovarianceOperator hlp2]
  rw [hcov_eq]
  exact haff.2

/-- Canonical linear equivalence `EuclideanSpace ℝ (MVJointIdx dX dY dZ) ≃L[ℝ]` joint Hilbert space
preserving inner products identically. -/
@[expose]
noncomputable def mvToJointHilbertCLE (dX dY dZ : ℕ) :
    EuclideanSpace ℝ (MVJointIdx dX dY dZ) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dX) ×
        WithLp 2 (EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ))) :=
  (equivMVObs dX dY dZ).trans
    (jointHilbertCLE (EuclideanSpace ℝ (Fin dX))
      (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin dZ)))

private theorem inner_mvToJointHilbertCLE (dX dY dZ : ℕ)
    (u v : EuclideanSpace ℝ (MVJointIdx dX dY dZ)) :
    ⟪mvToJointHilbertCLE dX dY dZ u, mvToJointHilbertCLE dX dY dZ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [mvToJointHilbertCLE, ContinuousLinearEquiv.trans_apply, jointHilbertCLE_apply,
    equivMVObs_apply]
  unfold packJointHilbert
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inlL2, inrL2,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, add_zero, zero_add]
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

private theorem adjoint_mvToJointHilbertCLE (dX dY dZ : ℕ) :
    adjoint (mvToJointHilbertCLE dX dY dZ).toContinuousLinearMap =
      (mvToJointHilbertCLE dX dY dZ).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right]
  calc ⟪mvToJointHilbertCLE dX dY dZ u, w⟫_ℝ
      = ⟪mvToJointHilbertCLE dX dY dZ u,
          mvToJointHilbertCLE dX dY dZ ((mvToJointHilbertCLE dX dY dZ).symm w)⟫_ℝ :=
        congrArg (fun x ↦ ⟪mvToJointHilbertCLE dX dY dZ u, x⟫_ℝ)
          ((mvToJointHilbertCLE dX dY dZ).apply_symm_apply w).symm
    _ = ⟪u, (mvToJointHilbertCLE dX dY dZ).symm w⟫_ℝ :=
        inner_mvToJointHilbertCLE dX dY dZ u ((mvToJointHilbertCLE dX dY dZ).symm w)

/-- A Gaussian measure on `EuclideanSpace ℝ ι` with injective `covOp` can be written as a
`multivariateGaussian` with strictly positive-definite covariance matrix. -/
theorem exists_multivariateGaussian_posDef_of_ker_covOp_eq_bot {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν]
    (hker : LinearMap.ker (covOp ν (id : EuclideanSpace ℝ ι → _)).toLinearMap = ⊥) :
    ∃ S : Matrix ι ι ℝ, S.PosDef ∧ ν = multivariateGaussian (∫ x, x ∂ν) S := by
  refine ⟨TauCeti.covMatrix ν, ?_, TauCeti.Probability.eq_multivariateGaussian_covMatrix ν⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨TauCeti.isHermitian_covMatrix ν, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hCu_ne : covOp ν id u ≠ 0 := fun h0 ↦
    hu_ne ((LinearMap.ker_eq_bot'.1 hker) _ h0)
  have hnn : 0 ≤ ⟪covOp ν id u, u⟫_ℝ := by
    unfold covOp
    rw [inner_crossCovOp IsGaussian.memLp_two_id IsGaussian.memLp_two_id]
    exact integral_nonneg fun ω ↦ mul_self_nonneg _
  have hpos : 0 < ⟪covOp ν id u, u⟫_ℝ :=
    lt_of_le_of_ne hnn fun h0 ↦
      hCu_ne (covOp_apply_eq_zero_of_inner_self_eq_zero IsGaussian.memLp_two_id h0.symm)
  rw [covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
    inner_centeredCovarianceOperator,
    TauCeti.covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id u u] at hpos
  simpa [u, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos

/-- On finite-dimensional Euclidean spaces $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y} \times
\mathbb{R}^{d_Z}$, `hilbertNonsingularGaussianClass` coincides identically with
`mvNonsingularGaussianClass dX dY dZ`. -/
theorem hilbertNonsingularGaussianClass_euclidean_eq (dX dY dZ : ℕ) :
    hilbertNonsingularGaussianClass
        (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin dZ)) =
      mvNonsingularGaussianClass dX dY dZ := by
  let Φ := mvToJointHilbertCLE dX dY dZ
  ext P
  rw [mem_hilbertNonsingularGaussianClass, mem_mvNonsingularGaussianClass]
  constructor
  · rintro ⟨hG, hker⟩
    have : IsGaussian (P.map packJointHilbert) := hG
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_of_mem_hilbertNonsingularGaussianClass ⟨hG, hker⟩
    let ν : Measure (EuclideanSpace ℝ (MVJointIdx dX dY dZ)) :=
      (P.map packJointHilbert).map Φ.symm.toContinuousLinearMap
    have : IsGaussian ν := by
      dsimp only [ν]
      exact isGaussian_map_of_measurable Φ.symm.toContinuousLinearMap.continuous.measurable
    have hP_eq : P = ν.map (equivMVObs dX dY dZ) := by
      dsimp only [ν]
      rw [Measure.map_map (equivMVObs dX dY dZ).continuous.measurable
        Φ.symm.toContinuousLinearMap.continuous.measurable,
        Measure.map_map ((equivMVObs dX dY dZ).continuous.measurable.comp
          Φ.symm.toContinuousLinearMap.continuous.measurable) measurable_packJointHilbert]
      have hcomp : ((equivMVObs dX dY dZ ∘ Φ.symm.toContinuousLinearMap) ∘ packJointHilbert) =
          id := by
        funext p
        change (equivMVObs dX dY dZ) ((equivMVObs dX dY dZ).symm
          ((jointHilbertCLE _ _ _).symm (jointHilbertCLE _ _ _ p))) = p
        rw [(jointHilbertCLE _ _ _).symm_apply_apply, (equivMVObs dX dY dZ).apply_symm_apply]
      rw [hcomp, Measure.map_id]
    have hν_map_Φ : ν.map Φ.toContinuousLinearMap = P.map packJointHilbert := by
      dsimp only [ν]
      rw [Measure.map_map Φ.toContinuousLinearMap.continuous.measurable
        Φ.symm.toContinuousLinearMap.continuous.measurable]
      have hcomp : (Φ.toContinuousLinearMap ∘ Φ.symm.toContinuousLinearMap) = id := by
        funext w; exact Φ.apply_symm_apply w
      rw [hcomp, Measure.map_id]
    have hJ_lp : MemLp (packJointHilbert : MVObs dX dY dZ → _) 2 P :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
        IsGaussian.memLp_two_id
    have hΦ_lp : MemLp (Φ.toContinuousLinearMap : _ → _) 2 ν :=
      Φ.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
    have hker_ν :
        LinearMap.ker (covOp ν (id : EuclideanSpace ℝ (MVJointIdx dX dY dZ) → _)).toLinearMap =
        ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      change covOp ν id u = 0 at hu
      have haff := crossCovOp_affine (P := ν) IsGaussian.memLp_two_id IsGaussian.memLp_two_id
        Φ.toContinuousLinearMap Φ.toContinuousLinearMap 0 0
      simp only [id_eq, add_zero] at haff
      have hcov_eq : covOp P packJointHilbert (Φ u) = Φ (covOp ν id u) := by
        rw [covOp_eq_centeredCovarianceOperator hJ_lp, ← hν_map_Φ,
          ← covOp_eq_centeredCovarianceOperator hΦ_lp]
        change crossCovOp ν (fun z ↦ Φ.toContinuousLinearMap z)
          (fun z ↦ Φ.toContinuousLinearMap z) (Φ u) = _
        rw [haff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          adjoint_mvToJointHilbertCLE]
        change Φ (covOp ν id (Φ.symm (Φ u))) = Φ (covOp ν id u)
        rw [Φ.symm_apply_apply]
      have h0 : covOp P packJointHilbert (Φ u) = 0 := by rw [hcov_eq, hu, map_zero]
      exact Φ.injective (((LinearMap.ker_eq_bot'.1 hker) _ h0).trans (map_zero Φ).symm)
    obtain ⟨S, hS_pd, hν_eq⟩ := exists_multivariateGaussian_posDef_of_ker_covOp_eq_bot ν hker_ν
    exact ⟨∫ x, x ∂ν, S, hS_pd, hP_eq.trans (congrArg (fun μ ↦ μ.map (equivMVObs dX dY dZ)) hν_eq)⟩
  · rintro ⟨m, S, hS, rfl⟩
    let ν := multivariateGaussian m S
    let P₀ := ν.map (equivMVObs dX dY dZ)
    have hmap : P₀.map packJointHilbert = ν.map Φ.toContinuousLinearMap := by
      dsimp only [P₀]
      rw [Measure.map_map measurable_packJointHilbert
        (equivMVObs dX dY dZ).continuous.measurable]
      congr 1
    have hG : IsGaussian (P₀.map packJointHilbert) := by
      rw [hmap]; exact isGaussian_map_of_measurable Φ.toContinuousLinearMap.continuous.measurable
    have : IsGaussian (P₀.map packJointHilbert) := hG
    have : IsProbabilityMeasure P₀ :=
      (Measure.isProbabilityMeasure_map_iff
        (equivMVObs dX dY dZ).continuous.measurable.aemeasurable).2 inferInstance
    change IsGaussian (P₀.map packJointHilbert) ∧
      LinearMap.ker (covOp P₀ packJointHilbert).toLinearMap = ⊥
    refine ⟨hG, ?_⟩
    have hJ_lp : MemLp (packJointHilbert : MVObs dX dY dZ → _) 2 P₀ :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_packJointHilbert.aemeasurable).1
        IsGaussian.memLp_two_id
    have hΦ_lp : MemLp (Φ.toContinuousLinearMap : _ → _) 2 ν :=
      Φ.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change covOp P₀ packJointHilbert w = 0 at hw
    let u := Φ.symm w
    have hw_eq : w = Φ u := (Φ.apply_symm_apply w).symm
    have hquad0 : ⟪covOp P₀ packJointHilbert (Φ u), Φ u⟫_ℝ = 0 := by
      rw [← hw_eq, hw, inner_zero_left]
    rw [covOp_eq_centeredCovarianceOperator hJ_lp, hmap,
      ← covOp_eq_centeredCovarianceOperator hΦ_lp] at hquad0
    have haff := crossCovOp_affine (P := ν) IsGaussian.memLp_two_id IsGaussian.memLp_two_id
      Φ.toContinuousLinearMap Φ.toContinuousLinearMap 0 0
    simp only [id_eq, add_zero] at haff
    change ⟪crossCovOp ν (fun z ↦ Φ.toContinuousLinearMap z)
      (fun z ↦ Φ.toContinuousLinearMap z) (Φ u), Φ u⟫_ℝ = 0 at hquad0
    rw [haff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      adjoint_mvToJointHilbertCLE] at hquad0
    change ⟪Φ (covOp ν id (Φ.symm (Φ u))), Φ u⟫_ℝ = 0 at hquad0
    rw [Φ.symm_apply_apply, inner_mvToJointHilbertCLE,
      covOp_eq_centeredCovarianceOperator IsGaussian.memLp_two_id, Measure.map_id,
      inner_centeredCovarianceOperator,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS.posSemidef] at hquad0
    have hu0 : u.ofLp = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hS).2 hne
      simp only [star_trivial] at hpos
      linarith
    have hu_eq0 : u = 0 := by apply WithLp.ofLp_injective; exact hu0
    rw [hw_eq, hu_eq0, map_zero]

/-! ## 2. Product Factorization and Auxiliary-Noise Lifting Identities -/

/-- If $U \perp\!\!\!\perp_P R \mid V$ and $R \perp\!\!\!\perp_P V$ on any probability space, then
$(U, V)$ is independent of $R$, i.e. the joint law of $((U, V), R)$ factors as
$(P.\mathrm{map}\;(U, V)) \otimes (P.\mathrm{map}\;R)$. -/
theorem map_prod_eq_prod_of_condIndepRV_of_indepFun {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [mβ : MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} {R : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hR : Measurable R)
    (hCI : CondIndepRV P U R V) (hInd : IndepFun R V P) :
    P.map (fun ω ↦ ((U ω, V ω), R ω)) =
      (P.map fun ω ↦ (U ω, V ω)).prod (P.map R) := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω ↦ ((U ω, V ω), R ω)) :=
    (Measure.isProbabilityMeasure_map_iff ((hU.prodMk hV).prodMk hR).aemeasurable).2 inferInstance
  have hrect : ∀ (A : Set α) (B : Set β) (C : Set γ),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      P.map (fun ω ↦ ((U ω, V ω), R ω)) ((A ×ˢ B) ×ˢ C) =
        ((P.map fun ω ↦ (U ω, V ω)).prod (P.map R)) ((A ×ˢ B) ×ˢ C) := by
    intro A B C hA hB hC
    let f : α → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    let g : γ → ℝ := C.indicator fun _ ↦ (1 : ℝ)
    have hf : Measurable f := measurable_const.indicator hA
    have hg : Measurable g := measurable_const.indicator hC
    have hmV : mβ.comap V ≤ mΩ := hV.comap_le
    have hgR_int : Integrable (fun ω ↦ g (R ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hR hC)
    have hfU_int : Integrable (fun ω ↦ f (U ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hU hA)
    have hfg_int : Integrable (fun ω ↦ f (U ω) * g (R ω)) P := by
      have heq : (fun ω ↦ f (U ω) * g (R ω)) =
          (U ⁻¹' A ∩ R ⁻¹' C).indicator fun _ ↦ (1 : ℝ) := by
        ext ω; by_cases ha : U ω ∈ A <;> by_cases hc : R ω ∈ C <;> simp [f, g, ha, hc]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator ((hU hA).inter (hR hC))
    have hce_g : P[(fun ω ↦ g (R ω)) | mβ.comap V] =ᵐ[P] fun _ ↦ ∫ ω', g (R ω') ∂P := by
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq hmV hgR_int
        (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
      rintro _ ⟨B', hB', rfl⟩ _
      rw [setIntegral_const, smul_eq_mul]
      let h_ind : β → ℝ := B'.indicator fun _ ↦ (1 : ℝ)
      have hh : Measurable h_ind := measurable_const.indicator hB'
      have hrealB : P.real (V ⁻¹' B') = ∫ ω, h_ind (V ω) ∂P := by
        have hindV : (fun ω ↦ h_ind (V ω)) = (V ⁻¹' B').indicator fun _ ↦ (1 : ℝ) := rfl
        rw [hindV, integral_indicator_const _ (hV hB'), smul_eq_mul, mul_one]
      have hmul_ind := (hInd.symm.comp hh hg).integral_fun_mul_eq_mul_integral
        (hh.comp hV).aestronglyMeasurable (hg.comp hR).aestronglyMeasurable
      dsimp only [Function.comp_apply] at hmul_ind
      rw [hrealB, ← hmul_ind, ← integral_indicator (hV hB')]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hb : V ω ∈ B' <;> simp [h_ind, hb]
    have hci_fg := hCI f g hf hg
      ⟨1, fun x ↦ by dsimp [f]; by_cases hx : x ∈ A <;> simp [hx]⟩
      ⟨1, fun z ↦ by dsimp [g]; by_cases hz : z ∈ C <;> simp [hz]⟩
    have hBM : MeasurableSet[mβ.comap V] (V ⁻¹' B) := ⟨B, hB, rfl⟩
    have hset_eq : ∫ ω in V ⁻¹' B, f (U ω) * g (R ω) ∂P =
        (∫ ω in V ⁻¹' B, f (U ω) ∂P) * (∫ ω', g (R ω') ∂P) := by
      have hae_prod : (P[fun ω ↦ f (U ω) * g (R ω) | mβ.comap V]) =ᵐ[P]
          fun ω ↦ (P[fun ω' ↦ f (U ω') | mβ.comap V]) ω * (∫ ω', g (R ω') ∂P) := by
        filter_upwards [hci_fg, hce_g] with ω h1 h2
        rw [h1, h2]
      rw [← setIntegral_condExp hmV hfg_int hBM,
        setIntegral_congr_ae (hV hB) (hae_prod.mono fun ω hω _ ↦ hω),
        integral_mul_const, setIntegral_condExp hmV hfU_int hBM]
    have hL_real : ∫ ω in V ⁻¹' B, f (U ω) * g (R ω) ∂P =
        P.real (((fun ω ↦ ((U ω, V ω), R ω)) ⁻¹' ((A ×ˢ B) ×ˢ C))) := by
      rw [← integral_indicator (hV hB)]
      have heq : (V ⁻¹' B).indicator (fun ω ↦ f (U ω) * g (R ω)) =
          ((fun ω ↦ ((U ω, V ω), R ω)) ⁻¹' ((A ×ˢ B) ×ˢ C)).indicator fun _ ↦ (1 : ℝ) := by
        ext ω
        by_cases ha : U ω ∈ A <;> by_cases hb : V ω ∈ B <;> by_cases hc : R ω ∈ C <;>
          simp [f, g, ha, hb, hc]
      rw [heq, integral_indicator_const _ (((hU.prodMk hV).prodMk hR) ((hA.prod hB).prod hC)),
        smul_eq_mul, mul_one]
    have hAB_real : ∫ ω in V ⁻¹' B, f (U ω) ∂P =
        P.real ((fun ω ↦ (U ω, V ω)) ⁻¹' (A ×ˢ B)) := by
      rw [← integral_indicator (hV hB)]
      have heq : (V ⁻¹' B).indicator (fun ω ↦ f (U ω)) =
          ((fun ω ↦ (U ω, V ω)) ⁻¹' (A ×ˢ B)).indicator fun _ ↦ (1 : ℝ) := by
        ext ω
        by_cases ha : U ω ∈ A <;> by_cases hb : V ω ∈ B <;> simp [f, ha, hb]
      rw [heq, integral_indicator_const _ ((hU.prodMk hV) (hA.prod hB)), smul_eq_mul, mul_one]
    have hC_real : ∫ ω', g (R ω') ∂P = P.real (R ⁻¹' C) := by
      have heq : (fun ω' ↦ g (R ω')) = (R ⁻¹' C).indicator fun _ ↦ (1 : ℝ) := rfl
      rw [heq, integral_indicator_const _ (hR hC), smul_eq_mul, mul_one]
    rw [hL_real, hAB_real, hC_real] at hset_eq
    rw [Measure.map_apply ((hU.prodMk hV).prodMk hR) ((hA.prod hB).prod hC),
      Measure.prod_prod, Measure.map_apply (hU.prodMk hV) (hA.prod hB),
      Measure.map_apply hR hC]
    have hfin1 : P ((fun ω ↦ ((U ω, V ω), R ω)) ⁻¹' ((A ×ˢ B) ×ˢ C)) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : P ((fun ω ↦ (U ω, V ω)) ⁻¹' (A ×ˢ B)) ≠ ⊤ := measure_ne_top _ _
    have hfin3 : P (R ⁻¹' C) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
      ← ENNReal.ofReal_toReal hfin3,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact congrArg ENNReal.ofReal hset_eq
  apply Measure.ext_prod
  intro E C hE hC
  let ν₁ : Measure (α × β) :=
    (P.map fun ω ↦ ((U ω, V ω), R ω)).restrict (Set.univ ×ˢ C) |>.map Prod.fst
  let ν₂ : Measure (α × β) :=
    ((P.map fun ω ↦ (U ω, V ω)).prod (P.map R)).restrict (Set.univ ×ˢ C) |>.map Prod.fst
  have hν : ν₁ = ν₂ := by
    have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
    apply Measure.ext_prod
    intro A B hA hB
    simp only [ν₁, ν₂, Measure.map_apply measurable_fst (hA.prod hB),
      Measure.restrict_apply (measurable_fst (hA.prod hB))]
    have hpre : Prod.fst ⁻¹' (A ×ˢ B) ∩ ((Set.univ : Set (α × β)) ×ˢ C) = (A ×ˢ B) ×ˢ C := by
      ext ⟨⟨a, b⟩, c⟩; simp
    rw [hpre, hrect A B C hA hB hC]
  have hval := congrArg (fun ν : Measure (α × β) ↦ ν E) hν
  simp only [ν₁, ν₂, Measure.map_apply measurable_fst hE,
    Measure.restrict_apply (measurable_fst hE)] at hval
  have hpre : Prod.fst ⁻¹' E ∩ ((Set.univ : Set (α × β)) ×ˢ C) = E ×ˢ C := by
    ext ⟨ab, c⟩; simp
  rwa [hpre] at hval

/-- Conditional expectation on a product space $P \otimes \nu$ of a function depending only on the
first factor $w_1$, conditioned on $(Z(w_1), w_2)$, reduces to the $P$-conditional expectation
given $Z$. -/
private theorem condExp_prod_fst_of_cond_pair {Ω₁ R₀ Z₀ : Type*}
    [m₁ : MeasurableSpace Ω₁] [MeasurableSpace R₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω₁} [IsProbabilityMeasure P]
    (ν : Measure R₀) [IsProbabilityMeasure ν]
    {Z : Ω₁ → Z₀} (hZ : Measurable Z)
    {F : Ω₁ → ℝ} (hF : Integrable F P) :
    (P.prod ν)[(fun w : Ω₁ × R₀ ↦ F w.1) |
        MeasurableSpace.comap (fun w : Ω₁ × R₀ ↦ (Z w.1, w.2)) inferInstance] =ᵐ[P.prod ν]
      fun w ↦ (P[F | mZ.comap Z]) w.1 := by
  let Φ : Ω₁ × R₀ → Z₀ × R₀ := fun w ↦ (Z w.1, w.2)
  have hΦ : Measurable Φ := (hZ.comp measurable_fst).prodMk measurable_snd
  have hmZ : mZ.comap Z ≤ m₁ := hZ.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap Φ inferInstance]
      (fun w : Ω₁ × R₀ ↦ (P[F | mZ.comap Z]) w.1) := by
    have hce_sm : StronglyMeasurable[(mZ.comap Z).comap (Prod.fst : Ω₁ × R₀ → Ω₁)]
        (fun w : Ω₁ × R₀ ↦ (P[F | mZ.comap Z]) w.1) :=
      stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
    refine hce_sm.mono ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : (Z ∘ (Prod.fst : Ω₁ × R₀ → Ω₁)) = Prod.fst ∘ Φ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hF_prod : Integrable (fun w : Ω₁ × R₀ ↦ F w.1) (P.prod ν) :=
    hF.comp_fst ν
  have hce_prod : Integrable (fun w : Ω₁ × R₀ ↦ (P[F | mZ.comap Z]) w.1) (P.prod ν) :=
    integrable_condExp.comp_fst ν
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hΦ.comap_le hF_prod
    (fun _ _ _ ↦ hce_prod.integrableOn) ?_ hsm.aestronglyMeasurable
  rintro _ ⟨E, hE, rfl⟩ _
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ ↦ ∫ w in Φ ⁻¹' U, (P[F | mZ.comap Z]) w.1 ∂(P.prod ν) =
      ∫ w in Φ ⁻¹' U, F w.1 ∂(P.prod ν))
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hpre : Φ ⁻¹' (A ×ˢ B) = (Z ⁻¹' A) ×ˢ B := rfl
    have hAM : MeasurableSet[mZ.comap Z] (Z ⁻¹' A) := ⟨A, hA, rfl⟩
    rw [hpre, ← Measure.prod_restrict]
    have h1 := integral_prod_mul (μ := P.restrict (Z ⁻¹' A)) (ν := ν.restrict B)
      (fun p ↦ (P[F | mZ.comap Z]) p) (fun _ : R₀ ↦ (1 : ℝ))
    have h2 := integral_prod_mul (μ := P.restrict (Z ⁻¹' A)) (ν := ν.restrict B)
      F (fun _ : R₀ ↦ (1 : ℝ))
    simp only [mul_one] at h1 h2
    rw [h1, h2, setIntegral_condExp hmZ hF hAM]
  · intro U hU ih
    have hU_m : MeasurableSet (Φ ⁻¹' U) := hΦ hU
    have hall : ∫ w, (P[F | mZ.comap Z]) w.1 ∂(P.prod ν) = ∫ w, F w.1 ∂(P.prod ν) := by
      have h1 := integral_prod_mul (μ := P) (ν := ν)
        (fun p ↦ (P[F | mZ.comap Z]) p) (fun _ : R₀ ↦ (1 : ℝ))
      have h2 := integral_prod_mul (μ := P) (ν := ν) F (fun _ : R₀ ↦ (1 : ℝ))
      simp only [mul_one] at h1 h2
      rw [h1, h2, integral_condExp hmZ]
    have hc1 := integral_add_compl hU_m hce_prod
    have hc2 := integral_add_compl hU_m hF_prod
    change ∫ w in (Φ ⁻¹' U)ᶜ, _ ∂(P.prod ν) = ∫ w in (Φ ⁻¹' U)ᶜ, _ ∂(P.prod ν)
    linarith
  · intro U hdisj hU ih
    rw [Set.preimage_iUnion,
      integral_iUnion (fun i ↦ hΦ (hU i))
        (hdisj.mono fun i j hij ↦ hij.preimage Φ) hce_prod.integrableOn,
      integral_iUnion (fun i ↦ hΦ (hU i))
        (hdisj.mono fun i j hij ↦ hij.preimage Φ) hF_prod.integrableOn]
    exact tsum_congr ih

/-- Adding an independent auxiliary noise $R \sim \nu$ to the conditioning variable preserves
conditional independence: if $(X, Y, Z) \sim P$ satisfies `IsCondIndepLaw P`, then under
$P \otimes \nu$, $X \perp\!\!\!\perp Y \mid (Z, R)$. -/
theorem condIndepRV_prod_aux_cond {X₀ Y₀ Z₀ R₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀] [MeasurableSpace R₀]
    {P : Measure (X₀ × Y₀ × Z₀)} [IsProbabilityMeasure P]
    (hCI : IsCondIndepLaw P)
    (ν : Measure R₀) [IsProbabilityMeasure ν] :
    CondIndepRV (P.prod ν)
      (fun w ↦ w.1.1) (fun w ↦ w.1.2.1) (fun w ↦ (w.1.2.2, w.2)) := by
  intro f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hZ : Measurable (fun p : X₀ × Y₀ × Z₀ ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hf_int : Integrable (fun p : X₀ × Y₀ × Z₀ ↦ f p.1) P :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable (max Cf 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hCf p.1).trans (le_max_left _ _))
  have hg_int : Integrable (fun p : X₀ × Y₀ × Z₀ ↦ g p.2.1) P :=
    Integrable.of_bound (hg.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      (max Cg 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hCg p.2.1).trans (le_max_left _ _))
  have hfg_int : Integrable (fun p : X₀ × Y₀ × Z₀ ↦ f p.1 * g p.2.1) P :=
    Integrable.of_bound
      ((hf.comp measurable_fst).mul
        (hg.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
      (max Cf 0 * max Cg 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCf p.1).trans (le_max_left _ _))
          ((hCg p.2.1).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
  have h1 := condExp_prod_fst_of_cond_pair ν hZ hfg_int
  have h2 := condExp_prod_fst_of_cond_pair ν hZ hf_int
  have h3 := condExp_prod_fst_of_cond_pair ν hZ hg_int
  have hci_P := ((isCondIndepLaw_iff P).1 hCI) f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hci_pull : (fun w : (X₀ × Y₀ × Z₀) × R₀ ↦
      (P[(fun p ↦ f p.1 * g p.2.1) | mZ.comap (fun p ↦ p.2.2)]) w.1) =ᵐ[P.prod ν]
      fun w ↦ (P[(fun p ↦ f p.1) | mZ.comap (fun p ↦ p.2.2)]) w.1 *
        (P[(fun p ↦ g p.2.1) | mZ.comap (fun p ↦ p.2.2)]) w.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae_eq_comp hci_P
  filter_upwards [h1, h2, h3, hci_pull] with w hw1 hw2 hw3 hwp
  rw [hw1, hwp, hw2, hw3]

/-- Under a product measure $P \otimes \nu$ on $\Omega_1 \times R_0$, any random variable $U(w_1)$
is conditionally independent of $w_2$ given any $V(w_1)$. -/
theorem condIndepRV_fst_snd_given_fst {Ω₁ R₀ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace R₀] [MeasurableSpace α] [mβ : MeasurableSpace β]
    (P : Measure Ω₁) [IsProbabilityMeasure P]
    (ν : Measure R₀) [IsProbabilityMeasure ν]
    {U : Ω₁ → α} {V : Ω₁ → β} (hU : Measurable U) (hV : Measurable V) :
    CondIndepRV (P.prod ν) (fun w ↦ U w.1) (fun w ↦ w.2) (fun w ↦ V w.1) := by
  intro f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hmV : mβ.comap (fun w : Ω₁ × R₀ ↦ V w.1) ≤ Prod.instMeasurableSpace :=
    (hV.comp measurable_fst).comap_le
  have hf_int : Integrable (fun p : Ω₁ ↦ f (U p)) P :=
    Integrable.of_bound (hf.comp hU).aestronglyMeasurable (max Cf 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hCf (U p)).trans (le_max_left _ _))
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg.aestronglyMeasurable (max Cg 0)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs]; exact (hCg r).trans (le_max_left _ _))
  have hf_prod : Integrable (fun w : Ω₁ × R₀ ↦ f (U w.1)) (P.prod ν) := hf_int.comp_fst ν
  have hg_prod : Integrable (fun w : Ω₁ × R₀ ↦ g w.2) (P.prod ν) := hg_int.comp_snd P
  have hfg_prod : Integrable (fun w : Ω₁ × R₀ ↦ f (U w.1) * g w.2) (P.prod ν) :=
    Integrable.of_bound
      ((hf.comp (hU.comp measurable_fst)).mul (hg.comp measurable_snd)).aestronglyMeasurable
      (max Cf 0 * max Cg 0)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCf (U w.1)).trans (le_max_left _ _))
          ((hCg w.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
  have hsm_f : StronglyMeasurable[mβ.comap (fun w : Ω₁ × R₀ ↦ V w.1)]
      (fun w : Ω₁ × R₀ ↦ (P[f ∘ U | mβ.comap V]) w.1) := by
    have h1 : StronglyMeasurable[(mβ.comap V).comap (Prod.fst : Ω₁ × R₀ → Ω₁)]
        (fun w : Ω₁ × R₀ ↦ (P[f ∘ U | mβ.comap V]) w.1) :=
      stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
    refine h1.mono ?_
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  have hce_f_int : Integrable (fun w : Ω₁ × R₀ ↦ (P[f ∘ U | mβ.comap V]) w.1) (P.prod ν) :=
    integrable_condExp.comp_fst ν
  have hce_f : (P.prod ν)[(fun w ↦ f (U w.1)) | mβ.comap (fun w : Ω₁ × R₀ ↦ V w.1)] =ᵐ[P.prod ν]
      fun w ↦ (P[f ∘ U | mβ.comap V]) w.1 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmV hf_prod
      (fun _ _ _ ↦ hce_f_int.integrableOn) ?_ hsm_f.aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ _
    have hpre : (fun w : Ω₁ × R₀ ↦ V w.1) ⁻¹' B = (V ⁻¹' B) ×ˢ Set.univ := by ext w; simp
    have hBM : MeasurableSet[mβ.comap V] (V ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [hpre, ← Measure.prod_restrict]
    have h1 := integral_prod_mul (μ := P.restrict (V ⁻¹' B)) (ν := ν.restrict Set.univ)
      (fun p ↦ (P[f ∘ U | mβ.comap V]) p) (fun _ : R₀ ↦ (1 : ℝ))
    have h2 := integral_prod_mul (μ := P.restrict (V ⁻¹' B)) (ν := ν.restrict Set.univ)
      (fun p ↦ f (U p)) (fun _ : R₀ ↦ (1 : ℝ))
    simp only [mul_one] at h1 h2
    rw [h1, h2, setIntegral_condExp (f := f ∘ U) hV.comap_le hf_int hBM]
    rfl
  have hce_g : (P.prod ν)[(fun w ↦ g w.2) | mβ.comap (fun w : Ω₁ × R₀ ↦ V w.1)] =ᵐ[P.prod ν]
      fun _ ↦ ∫ r, g r ∂ν := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmV hg_prod
      (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ _
    have hpre : (fun w : Ω₁ × R₀ ↦ V w.1) ⁻¹' B = (V ⁻¹' B) ×ˢ Set.univ := by ext w; simp
    rw [hpre, setIntegral_const, smul_eq_mul, Measure.real, Measure.prod_prod,
      measure_univ, mul_one, ← Measure.prod_restrict, Measure.restrict_univ]
    have h1 := integral_prod_mul (μ := P.restrict (V ⁻¹' B)) (ν := ν)
      (fun _ : Ω₁ ↦ (1 : ℝ)) g
    simp only [one_mul] at h1
    rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  have hce_fg : (P.prod ν)[(fun w ↦ f (U w.1) * g w.2) | mβ.comap (fun w : Ω₁ × R₀ ↦ V w.1)]
      =ᵐ[P.prod ν] fun w ↦ (P[f ∘ U | mβ.comap V]) w.1 * (∫ r, g r ∂ν) := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmV hfg_prod
      (fun _ _ _ ↦ (hce_f_int.mul_const _).integrableOn) ?_
      (hsm_f.mul stronglyMeasurable_const).aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ _
    have hpre : (fun w : Ω₁ × R₀ ↦ V w.1) ⁻¹' B = (V ⁻¹' B) ×ˢ Set.univ := by ext w; simp
    have hBM : MeasurableSet[mβ.comap V] (V ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [hpre, ← Measure.prod_restrict]
    have h1 := integral_prod_mul (μ := P.restrict (V ⁻¹' B)) (ν := ν.restrict Set.univ)
      (fun p : Ω₁ ↦ (P[f ∘ U | mβ.comap V]) p) (fun _ : R₀ ↦ ∫ r, g r ∂ν)
    have h2 := integral_prod_mul (μ := P.restrict (V ⁻¹' B)) (ν := ν.restrict Set.univ)
      (fun p : Ω₁ ↦ f (U p)) g
    rw [h1, h2, Measure.restrict_univ, integral_const, probReal_univ, one_smul,
      setIntegral_condExp (f := f ∘ U) hV.comap_le hf_int hBM]
    rfl
  filter_upwards [hce_fg, hce_f, hce_g] with w h1 h2 h3
  rw [h1, h2, h3]

/-- Zipping $n$ independent i.i.d. draws from $\mu_1$ and $\mu_2$ yields $n$ i.i.d. draws from
$\mu_1 \otimes \mu_2$. -/
theorem iidSampleLaw_prod_zip {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (μ₁ : Measure α) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure β) [IsProbabilityMeasure μ₂] :
    ((iidSampleLaw n μ₁).prod (iidSampleLaw n μ₂)).map
        (fun pr (t : Fin n) ↦ (pr.1 t, pr.2 t)) =
      iidSampleLaw n (μ₁.prod μ₂) := by
  let zipFn : (Fin n → α) × (Fin n → β) → (Fin n → α × β) :=
    fun pr t ↦ (pr.1 t, pr.2 t)
  have hzip_meas : Measurable zipFn :=
    measurable_pi_iff.2 fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
  symm; apply Measure.pi_eq; intro s hs
  rw [Measure.map_apply hzip_meas (MeasurableSet.univ_pi hs),
    ← lintegral_indicator_one (hzip_meas (MeasurableSet.univ_pi hs))]
  have hind_prod : ∀ pr : (Fin n → α) × (Fin n → β),
      (zipFn ⁻¹' Set.univ.pi s).indicator (fun _ ↦ (1 : ℝ≥0∞)) pr =
        ∏ t : Fin n, (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (pr.1 t, pr.2 t) := fun pr ↦ by
    by_cases hpr : pr ∈ zipFn ⁻¹' Set.univ.pi s
    · rw [Set.indicator_of_mem hpr]
      symm
      refine Finset.prod_eq_one fun t _ ↦ ?_
      have ht : (pr.1 t, pr.2 t) ∈ s t := hpr t (Set.mem_univ t)
      exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem hpr]
      simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall] at hpr
      rcases hpr with ⟨t₀, ht₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)).symm
  change ∫⁻ pr, (zipFn ⁻¹' Set.univ.pi s).indicator (fun _ ↦ (1 : ℝ≥0∞)) pr
      ∂((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂)) = _
  simp_rw [hind_prod]
  have hmeas_prod : Measurable fun pr : (Fin n → α) × (Fin n → β) ↦
      ∏ t : Fin n, (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (pr.1 t, pr.2 t) :=
    Finset.measurable_prod _ fun t _ ↦
      (measurable_const.indicator (hs t)).comp
        (((measurable_pi_apply t).comp measurable_fst).prodMk
          ((measurable_pi_apply t).comp measurable_snd))
  rw [MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ w : Fin n → α,
      ∫⁻ r : Fin n → β,
          (∏ t : Fin n, (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w t, r t))
          ∂(Measure.pi fun _ : Fin n ↦ μ₂) =
        ∏ t : Fin n, ∫⁻ r_t : β, (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w t, r_t) ∂μ₂ := fun w ↦
    TauCeti.lintegral_fintype_prod_eq_prod _
      (f := fun (t : Fin n) (r_t : β) ↦ (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w t, r_t))
      (fun t ↦ (measurable_const.indicator (hs t)).comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _
    (f := fun (t : Fin n) (w_t : α) ↦
      ∫⁻ r_t : β, (s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w_t, r_t) ∂μ₂)
    (fun t ↦ Measurable.lintegral_prod_right' (measurable_const.indicator (hs t)))]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← MeasureTheory.lintegral_prod _ (measurable_const.indicator (hs t)).aemeasurable]
  exact lintegral_indicator_one (hs t)

/-- Randomized test reduction through an auxiliary noise measure $\nu$: given any $n$-sample test
$\psi$ on $\Omega_2^n$ and a measurable single-sample lifting map
`liftMap : Ω₁ × R₀ → Ω₂`, averaging $\psi$ over $n$ i.i.d. auxiliary draws from $\nu$ defines a
valid test function $\tilde{\psi}$ on $\Omega_1^n$ whose rejection probability under $P^{\otimes n}$
equals that of $\psi$ under $((P \otimes \nu).\mathrm{map}\;\mathrm{liftMap})^{\otimes n}$. -/
theorem exists_averaged_test_of_lift {Ω₁ R₀ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace R₀] [MeasurableSpace Ω₂]
    (n : ℕ) (ν : Measure R₀) [IsProbabilityMeasure ν]
    {liftMap : Ω₁ × R₀ → Ω₂} (hlift : Measurable liftMap)
    {ψ : (Fin n → Ω₂) → ℝ} (hψ : IsTestFunction ψ) :
    ∃ ψ_avg : (Fin n → Ω₁) → ℝ,
      IsTestFunction ψ_avg ∧
      ∀ (P : Measure Ω₁) [IsProbabilityMeasure P],
        rejectionProb (iidSampleLaw n P) ψ_avg =
          rejectionProb (iidSampleLaw n ((P.prod ν).map liftMap)) ψ := by
  have hψ_iff := (isTestFunction_iff ψ).1 hψ
  let lift_n : (Fin n → Ω₁) × (Fin n → R₀) → (Fin n → Ω₂) :=
    fun pr t ↦ liftMap (pr.1 t, pr.2 t)
  have hlift_n_meas : Measurable lift_n :=
    measurable_pi_iff.2 fun t ↦
      hlift.comp (((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd))
  let F : (Fin n → Ω₁) × (Fin n → R₀) → ℝ := fun pr ↦ ψ (lift_n pr)
  have hF_meas : Measurable F := hψ_iff.1.comp hlift_n_meas
  let ψ_avg : (Fin n → Ω₁) → ℝ := fun w ↦ ∫ r, F (w, r) ∂(iidSampleLaw n ν)
  have hψ_avg_meas : Measurable ψ_avg :=
    hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hψ_avg_test : IsTestFunction ψ_avg := by
    rw [isTestFunction_iff]
    refine ⟨hψ_avg_meas, fun w ↦ ⟨integral_nonneg fun r ↦ (hψ_iff.2 _).1, ?_⟩⟩
    calc ∫ r, F (w, r) ∂(iidSampleLaw n ν)
        ≤ ∫ _, (1 : ℝ) ∂(iidSampleLaw n ν) :=
          integral_mono_of_nonneg (Eventually.of_forall fun r ↦ (hψ_iff.2 _).1)
            (integrable_const 1) (Eventually.of_forall fun r ↦ (hψ_iff.2 _).2)
      _ = 1 := by simp
  refine ⟨ψ_avg, hψ_avg_test, fun P _ ↦ ?_⟩
  have hF_int : Integrable F ((iidSampleLaw n P).prod (iidSampleLaw n ν)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun pr ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_iff.2 _).1]
        exact (hψ_iff.2 _).2)
  rw [rejectionProb_eq_integral, rejectionProb_eq_integral]
  dsimp only [ψ_avg]
  rw [← MeasureTheory.integral_prod F hF_int]
  let zipFn : (Fin n → Ω₁) × (Fin n → R₀) → (Fin n → Ω₁ × R₀) :=
    fun pr t ↦ (pr.1 t, pr.2 t)
  have hzip_m : Measurable zipFn :=
    measurable_pi_iff.2 fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  let map_n : (Fin n → Ω₁ × R₀) → (Fin n → Ω₂) := fun s t ↦ liftMap (s t)
  have hmap_n_meas : Measurable map_n :=
    measurable_pi_iff.2 fun t ↦ hlift.comp (measurable_pi_apply t)
  have hlaw_eq : ((iidSampleLaw n P).prod (iidSampleLaw n ν)).map lift_n =
      iidSampleLaw n ((P.prod ν).map liftMap) := by
    have hcomp : lift_n = map_n ∘ zipFn := rfl
    rw [hcomp, ← Measure.map_map hmap_n_meas hzip_m,
      iidSampleLaw_prod_zip n P ν, iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
    exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hlift, rfl⟩).map_eq
  rw [← hlaw_eq, integral_map hlift_n_meas.aemeasurable hψ_iff.1.aestronglyMeasurable]

end Papers.arxiv_2101_07108
