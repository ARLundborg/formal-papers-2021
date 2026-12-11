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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2101_07108.GaussianChiSqIntegral
public import Papers.arxiv_2101_07108.MinimaxTVBounds

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Simple Finite-Dimensional Gaussian Conditional Independence Power Bound

Formalization of **Appendix A.1 (`sec:power-finite-dimensional-gaussian-ci-testing`, Theorem 6)**
of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces
with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Theorem 6 (`thm6_gaussian_simple_power_bound`, `thm6_power_bound_tendsto_size`,
  `article.tex:1604–1804`)**: Finite-sample upper bound on the power of any size-$\alpha$ test over
  $\mathcal{P}_0^Q$ against the simple correlated Gaussian alternative on
  $\mathbb{R} \times \mathbb{R} \times \mathbb{R}^d$ ($d \ge 1$), and convergence of the bound to
  $\alpha$ as $d \to \infty$.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2101_07108

/-- Canonical linear equivalence between `EuclideanSpace ℝ (Fin 2 ⊕ Fin d)` and the single-sample
observation space `ℝ × ℝ × EuclideanSpace ℝ (Fin d)` of Theorem 6. -/
noncomputable def equivSimpleObs (d : ℕ) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin d) ≃L[ℝ] ℝ × ℝ × EuclideanSpace ℝ (Fin d) where
  toFun v := (v (Sum.inl 0), v (Sum.inl 1), WithLp.toLp 2 fun j ↦ v (Sum.inr j))
  invFun p := WithLp.toLp 2 (Sum.elim ![p.1, p.2.1] (WithLp.ofLp p.2.2))
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply WithLp.ofLp_injective; ext j; rfl
  map_smul' c v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply WithLp.ofLp_injective; ext j; rfl
  left_inv v := by
    apply WithLp.ofLp_injective; ext s
    rcases s with i | j
    · fin_cases i <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    simp
  continuous_toFun := by
    refine Continuous.prodMk (PiLp.continuous_apply 2 _ (Sum.inl 0))
      (Continuous.prodMk (PiLp.continuous_apply 2 _ (Sum.inl 1)) ?_)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Sum.inr j))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    rcases s with i | j
    · fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)

@[simp]
theorem equivSimpleObs_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin 2 ⊕ Fin d)) :
    equivSimpleObs d v =
      (v (Sum.inl 0), v (Sum.inl 1), WithLp.toLp 2 fun j ↦ v (Sum.inr j)) := by
  rfl

@[simp]
theorem equivSimpleObs_symm_apply (d : ℕ) (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    (equivSimpleObs d).symm p =
      WithLp.toLp 2 (Sum.elim ![p.1, p.2.1] (WithLp.ofLp p.2.2)) := by
  rfl

/-- The class $\mathcal{P}$ of all jointly Gaussian distributions on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}^d$ (Theorem 6, `article.tex:1605`). -/
def simpleGaussianClass (d : ℕ) :
    Set (Measure (ℝ × ℝ × EuclideanSpace ℝ (Fin d))) :=
  {P | ∃ (m : EuclideanSpace ℝ (Fin 2 ⊕ Fin d))
      (S : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ),
      S.PosSemidef ∧ P = (multivariateGaussian m S).map (equivSimpleObs d)}

@[simp]
theorem mem_simpleGaussianClass (d : ℕ) {P : Measure (ℝ × ℝ × EuclideanSpace ℝ (Fin d))} :
    P ∈ simpleGaussianClass d ↔
      ∃ (m : EuclideanSpace ℝ (Fin 2 ⊕ Fin d))
        (S : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ),
        S.PosSemidef ∧ P = (multivariateGaussian m S).map (equivSimpleObs d) := by
  rfl

/-- Single-observation covariance matrix $\Sigma_Q$ of Theorem 6 (`article.tex:1633–1639`). -/
def simpleAltCovMatrix (d : ℕ) (ρ : ℝ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (Matrix.of ![![1, ρ], ![ρ, 1]]) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)

theorem simpleAltCovMatrix_eq (d : ℕ) (ρ : ℝ) :
    simpleAltCovMatrix d ρ =
      Matrix.fromBlocks (Matrix.of ![![1, ρ], ![ρ, 1]]) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Single-observation law $Q_0 = \mathcal{N}(0, \Sigma_Q)$ of Theorem 6 (`article.tex:1605`). -/
noncomputable def simpleAltLaw (d : ℕ) (ρ : ℝ) :
    Measure (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0 (simpleAltCovMatrix d ρ)).map (equivSimpleObs d)

theorem simpleAltLaw_eq (d : ℕ) (ρ : ℝ) :
    simpleAltLaw d ρ =
      (multivariateGaussian 0 (simpleAltCovMatrix d ρ)).map (equivSimpleObs d) := by
  rfl

/-- Helper identifying a triple product `(gaussianReal 0 v₁) × (gaussianReal 0 v₂) × μZ` as the
pushforward of standard i.i.d. normal coordinates on `Fin 2 ⊕ Fin d`. -/
theorem prod_gaussianReal_pi_eq_map (d : ℕ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    (gaussianReal 0 (⟨a₁, ha₁⟩ : ℝ≥0)).prod ((gaussianReal 0 (⟨a₂, ha₂⟩ : ℝ≥0)).prod
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))) =
      (Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map
        (fun ξ ↦ (Real.sqrt a₁ * ξ (Sum.inl 0), Real.sqrt a₂ * ξ (Sum.inl 1),
          fun j ↦ ξ (Sum.inr j))) := by
  let v₁ : ℝ≥0 := ⟨a₁, ha₁⟩
  let v₂ : ℝ≥0 := ⟨a₂, ha₂⟩
  let μAll := Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let μZ := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hiid : iIndepFun (fun s (ξ : Fin 2 ⊕ Fin d → ℝ) ↦ ξ s) μAll :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hU1 : HasLaw (fun ξ : Fin 2 ⊕ Fin d → ℝ ↦ Real.sqrt a₁ * ξ (Sum.inl 0))
      (gaussianReal 0 v₁) μAll := by
    refine ⟨(measurable_const.mul (measurable_pi_apply _)).aemeasurable, ?_⟩
    have h0 : μAll.map (fun ξ ↦ ξ (Sum.inl 0)) = gaussianReal 0 1 :=
      (MeasureTheory.measurePreserving_eval _ (Sum.inl 0)).map_eq
    have hcomp : μAll.map (fun ξ ↦ Real.sqrt a₁ * ξ (Sum.inl 0)) =
        (μAll.map (fun ξ ↦ ξ (Sum.inl 0))).map (Real.sqrt a₁ * ·) :=
      (Measure.map_map (measurable_const_mul _) (measurable_pi_apply _)).symm
    rw [hcomp, h0]
    exact TauCeti.Probability.gaussianReal_zero_one_map_const_mul (Real.sqrt a₁)
      (Real.sq_sqrt ha₁)
  have hU2 : HasLaw (fun ξ : Fin 2 ⊕ Fin d → ℝ ↦ Real.sqrt a₂ * ξ (Sum.inl 1))
      (gaussianReal 0 v₂) μAll := by
    refine ⟨(measurable_const.mul (measurable_pi_apply _)).aemeasurable, ?_⟩
    have h0 : μAll.map (fun ξ ↦ ξ (Sum.inl 1)) = gaussianReal 0 1 :=
      (MeasureTheory.measurePreserving_eval _ (Sum.inl 1)).map_eq
    have hcomp : μAll.map (fun ξ ↦ Real.sqrt a₂ * ξ (Sum.inl 1)) =
        (μAll.map (fun ξ ↦ ξ (Sum.inl 1))).map (Real.sqrt a₂ * ·) :=
      (Measure.map_map (measurable_const_mul _) (measurable_pi_apply _)).symm
    rw [hcomp, h0]
    exact TauCeti.Probability.gaussianReal_zero_one_map_const_mul (Real.sqrt a₂)
      (Real.sq_sqrt ha₂)
  let projZ : (Fin 2 ⊕ Fin d → ℝ) → (Fin d → ℝ) := fun ξ j ↦ ξ (Sum.inr j)
  have hprojZ_meas : Measurable projZ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hUZ : HasLaw projZ μZ μAll := by
    refine ⟨hprojZ_meas.aemeasurable, ?_⟩
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hprojZ_meas (MeasurableSet.univ_pi hs)]
    have hpre : projZ ⁻¹' Set.univ.pi s =
        Set.univ.pi (Sum.elim (fun _ : Fin 2 ↦ Set.univ) s) := by ext ξ; simp [projZ]
    rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]; simp
  let S₁ : Finset (Fin 2 ⊕ Fin d) := {Sum.inl 0}
  let S₂ : Finset (Fin 2 ⊕ Fin d) := {Sum.inl 1}
  let S₃ : Finset (Fin 2 ⊕ Fin d) := Finset.univ.image Sum.inr
  have hind23 : IndepFun (fun ξ : Fin 2 ⊕ Fin d → ℝ ↦ Real.sqrt a₂ * ξ (Sum.inl 1))
      projZ μAll := by
    let φ₂ : (S₂ → ℝ) → ℝ := fun f ↦ Real.sqrt a₂ * f ⟨Sum.inl 1, by simp [S₂]⟩
    let ψ₃ : (S₃ → ℝ) → (Fin d → ℝ) := fun g j ↦ g ⟨Sum.inr j, by simp [S₃]⟩
    have hφ₂ : Measurable φ₂ := measurable_const.mul (measurable_pi_apply _)
    have hψ₃ : Measurable ψ₃ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    exact (hiid.indepFun_finset S₂ S₃ (by simp [S₂, S₃]) fun s ↦ measurable_pi_apply s).comp
      hφ₂ hψ₃
  have hind1_23 : IndepFun (fun ξ : Fin 2 ⊕ Fin d → ℝ ↦ Real.sqrt a₁ * ξ (Sum.inl 0))
      (fun ξ : Fin 2 ⊕ Fin d → ℝ ↦ (Real.sqrt a₂ * ξ (Sum.inl 1), projZ ξ)) μAll := by
    let φ₁ : (S₁ → ℝ) → ℝ := fun f ↦ Real.sqrt a₁ * f ⟨Sum.inl 0, by simp [S₁]⟩
    let ψ₂₃ : (↥(S₂ ∪ S₃) → ℝ) → ℝ × (Fin d → ℝ) := fun h ↦
      (Real.sqrt a₂ * h ⟨Sum.inl 1, by simp [S₂]⟩,
        fun j : Fin d ↦ h ⟨Sum.inr j, by simp [S₃]⟩)
    have hφ₁ : Measurable φ₁ := measurable_const.mul (measurable_pi_apply _)
    have hψ₂₃ : Measurable ψ₂₃ :=
      (measurable_const.mul (measurable_pi_apply _)).prodMk
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact (hiid.indepFun_finset S₁ (S₂ ∪ S₃) (by simp [S₁, S₂, S₃])
      fun s ↦ measurable_pi_apply s).comp hφ₁ hψ₂₃
  have hmap23 := (indepFun_iff_map_prod_eq_prod_map_map hU2.aemeasurable hUZ.aemeasurable).1 hind23
  rw [hU2.map_eq, hUZ.map_eq] at hmap23
  have hmap123 := (indepFun_iff_map_prod_eq_prod_map_map hU1.aemeasurable
    (hU2.aemeasurable.prodMk hUZ.aemeasurable)).1 hind1_23
  rw [hU1.map_eq, hmap23] at hmap123
  exact hmap123.symm

/-- **Theorem 6 (`thm:gaussian-conditional-independence-simple-power-bound`,
`article.tex:1604–1610`)**: Let $Q_0 = \mathcal{N}(0, \Sigma_Q)$ be the single-observation simple
Gaussian alternative on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}^d$ ($d \ge 1$) with
standard normal marginals, $\mathrm{Cov}(X, Z) = \mathrm{Cov}(Y, Z) = 0$, and
$\mathrm{Cov}(X, Y) = \rho \in (0, 1)$, and let $Q = Q_0^{\otimes n}$. For any measurable test
$\psi : (\mathrm{Fin}\;n \to \mathbb{R} \times \mathbb{R} \times \mathbb{R}^d) \to [0, 1]$ of size
$\le \alpha$ over $\{P_0^{\otimes n} : P_0 \in \mathcal{P}_0^{Q_0}\}$, its power $\beta =
\mathrm{rejectionProb}\;Q\;\psi$ satisfies
\[
  \beta \le \alpha + \frac{1}{2}\sqrt{-1 + (1 + \rho)^n \sum_{k=0}^d
    \frac{\binom{d}{k}}{2^d (1 + (3 - 4k/d)\rho)^n}}.
\] -/
theorem thm6_gaussian_simple_power_bound (n d : ℕ) (hd : 0 < d)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : (Fin n → ℝ × ℝ × EuclideanSpace ℝ (Fin d)) → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ}
    (hsize : ∀ P₀ ∈ marginalMatchedNullClass (simpleGaussianClass d) (simpleAltLaw d ρ),
      rejectionProb (iidSampleLaw n P₀) ψ ≤ α) :
    rejectionProb (iidSampleLaw n (simpleAltLaw d ρ)) ψ ≤
      α + (1 / 2 : ℝ) * Real.sqrt (-1 + simpleGaussianChiSqPlusOne n d ρ) := by
  let vPlus : ℝ≥0 := ⟨1 + ρ, by linarith⟩
  let vMinus : ℝ≥0 := ⟨1 - ρ, by linarith⟩
  have hvPlus_ne : vPlus ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    change 1 + ρ = 0 at this; linarith
  have hvMinus_ne : vMinus ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    change 1 - ρ = 0 at this; linarith
  let μZ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let Qrot : Measure (ℝ × ℝ × (Fin d → ℝ)) :=
    (gaussianReal 0 vPlus).prod ((gaussianReal 0 vMinus).prod μZ)
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let m : (Fin d → Bool) → (Fin d → ℝ) → ℝ :=
    fun τ z ↦ Real.sqrt (ρ / (d : ℝ)) * ∑ j : Fin d, sgn (τ j) * z j
  let r : (Fin d → Bool) → ℝ × ℝ × (Fin d → ℝ) → ℝ :=
    fun τ w ↦ gaussianPDFReal (Real.sqrt 2 * m τ w.2.2) vMinus w.1 /
      gaussianPDFReal 0 vPlus w.1
  let Φ : (ℝ × ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun w ↦
        ((w.1 + w.2.1) / Real.sqrt 2, (w.1 - w.2.1) / Real.sqrt 2, WithLp.toLp 2 w.2.2)
      invFun := fun p ↦
        ((p.1 + p.2.1) / Real.sqrt 2, (p.1 - p.2.1) / Real.sqrt 2, WithLp.ofLp p.2.2)
      left_inv := fun ⟨u₁, u₂, z⟩ ↦ by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
          (dsimp only; field_simp [h2ne]; rw [hsq2]; ring)
      right_inv := fun ⟨x, y, z⟩ ↦ by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
          (dsimp only; field_simp [h2ne]; rw [hsq2]; ring)
      measurable_toFun := by
        refine Measurable.prodMk
          ((measurable_fst.add (measurable_fst.comp measurable_snd)).div_const _)
          (Measurable.prodMk
            ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const _) ?_)
        exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_snd.comp measurable_snd)
      measurable_invFun := by
        refine Measurable.prodMk
          ((measurable_fst.add (measurable_fst.comp measurable_snd)).div_const _)
          (Measurable.prodMk
            ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const _) ?_)
        exact (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_snd.comp measurable_snd) }
  have hQrot_map : Qrot.map Φ = simpleAltLaw d ρ := by
    let L_Q : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
      Matrix.fromBlocks
        (Matrix.of ![![Real.sqrt ((1 + ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
          ![Real.sqrt ((1 + ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
        0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    have hLQ_sq : L_Q * L_Qᵀ = simpleAltCovMatrix d ρ := by
      dsimp only [L_Q, simpleAltCovMatrix]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_one]
      congr 1
      have hdiag : Real.sqrt (1 + ρ) / Real.sqrt 2 * (Real.sqrt (1 + ρ) / Real.sqrt 2) +
          Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) = 1 := by
        rw [div_mul_div_comm, div_mul_div_comm,
          Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 + ρ),
          Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hoff : Real.sqrt (1 + ρ) / Real.sqrt 2 * (Real.sqrt (1 + ρ) / Real.sqrt 2) +
          -(Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2)) = ρ := by
        rw [div_mul_div_comm, div_mul_div_comm,
          Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 + ρ),
          Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
    let μStd : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin d)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ)
    have h1_psd : (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ).PosSemidef :=
      Matrix.PosDef.one.posSemidef
    have hAlt_eq : multivariateGaussian 0 (simpleAltCovMatrix d ρ) =
        μStd.map (fun x ↦ L_Q.toEuclideanLin x + 0) := by
      rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd L_Q 0,
        map_zero, add_zero, Matrix.mul_one, hLQ_sq]
    have hLQ_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin d) ↦
        L_Q.toEuclideanLin x + 0 :=
      L_Q.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
    have htoLp_meas :
        Measurable (WithLp.toLp 2 : (Fin 2 ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin d)) :=
      (PiLp.continuous_toLp 2 _).measurable
    unfold simpleAltLaw
    rw [hAlt_eq]
    dsimp only [μStd]
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (equivSimpleObs d).continuous.measurable hLQ_meas,
      Measure.map_map ((equivSimpleObs d).continuous.measurable.comp hLQ_meas) htoLp_meas]
    let splitPi : (Fin 2 ⊕ Fin d → ℝ) → ℝ × ℝ × (Fin d → ℝ) := fun ξ ↦
      (Real.sqrt (1 + ρ) * ξ (Sum.inl 0), Real.sqrt (1 - ρ) * ξ (Sum.inl 1),
        fun j ↦ ξ (Sum.inr j))
    have hsplit_meas : Measurable splitPi := by
      refine Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
        (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
          (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
    have hQrot_pi : Qrot = (Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal 0 (1 : ℝ≥0)).map
        splitPi :=
      prod_gaussianReal_pi_eq_map d (by linarith) (by linarith)
    rw [hQrot_pi, Measure.map_map Φ.measurable hsplit_meas]
    congr 1
    funext ξ
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Φ, splitPi, equivSimpleObs, L_Q, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        dotProduct, Fin.sum_univ_two]
      ring
    · simp [Φ, splitPi, equivSimpleObs, L_Q, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        dotProduct, Fin.sum_univ_two]
      ring
    · apply WithLp.ofLp_injective; ext j
      simp [Φ, splitPi, equivSimpleObs, L_Q, Matrix.toLpLin_apply,
        Matrix.fromBlocks_mulVec]
  let Prot : (Fin d → Bool) → Measure (ℝ × ℝ × (Fin d → ℝ)) :=
    fun τ ↦ Qrot.withDensity (fun w ↦ ENNReal.ofReal (r τ w))
  let Pnull : (Fin d → Bool) → Measure (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ (Prot τ).map Φ
  have hr_nonneg : ∀ τ w, 0 ≤ r τ w := fun _ _ ↦
    div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hr_meas : ∀ τ, Measurable (r τ) := fun τ ↦ by
    dsimp [r, m, gaussianPDFReal]; fun_prop
  let GenBase : Measure (ℝ × ℝ × (Fin d → ℝ)) :=
    (gaussianReal 0 vMinus).prod ((gaussianReal 0 vMinus).prod μZ)
  let genMap : (Fin d → Bool) → (ℝ × ℝ × (Fin d → ℝ)) → (ℝ × ℝ × (Fin d → ℝ)) :=
    fun τ e ↦ (Real.sqrt 2 * m τ e.2.2 + e.1, e.2.1, e.2.2)
  have hgen_meas : ∀ τ, Measurable (genMap τ) := fun τ ↦ by
    dsimp [genMap, m]; fun_prop
  have hProt_eq_gen : ∀ τ : Fin d → Bool, Prot τ = GenBase.map (genMap τ) := by
    intro τ
    have hProt_prob : IsProbabilityMeasure (Prot τ) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      dsimp only [Qrot]
      rw [MeasureTheory.lintegral_prod_symm _ (hr_meas τ).ennreal_ofReal.aemeasurable]
      have h1 : ∀ p : ℝ × (Fin d → ℝ),
          ∫⁻ u, ENNReal.ofReal (r τ (u, p)) ∂gaussianReal 0 vPlus = 1 := by
        intro p
        have hpos : ∀ u, 0 < gaussianPDFReal 0 vPlus u := fun u ↦ by
          have hv_pos : (0 : ℝ) < (vPlus : ℝ) := by change 0 < 1 + ρ; linarith
          simp only [gaussianPDFReal]; positivity
        have hwd : gaussianReal 0 vPlus =
            volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) := by
          ext s hs; rw [gaussianReal_apply 0 hvPlus_ne s, withDensity_apply _ hs]; rfl
        rw [hwd, lintegral_withDensity_eq_lintegral_mul _
          (by dsimp [gaussianPDFReal]; fun_prop) (by dsimp [r, gaussianPDFReal]; fun_prop)]
        have hcancel : ((fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) *
            (fun u ↦ ENNReal.ofReal (r τ (u, p)))) =
            fun u ↦ ENNReal.ofReal (gaussianPDFReal (Real.sqrt 2 * m τ p.2) vMinus u) := by
          ext u
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (le_of_lt (hpos u))]
          dsimp [r]
          rw [mul_div_cancel₀ _ (ne_of_gt (hpos u))]
        rw [hcancel]
        have hint_pdf : Integrable (gaussianPDFReal (Real.sqrt 2 * m τ p.2) vMinus) volume :=
          integrable_gaussianPDFReal _ _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf
          (Eventually.of_forall fun u ↦ gaussianPDFReal_nonneg _ _ u),
          integral_gaussianPDFReal_eq_one _ hvMinus_ne, ENNReal.ofReal_one]
      simp_rw [h1]
      rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
    have : IsProbabilityMeasure (GenBase.map (genMap τ)) :=
      (Measure.isProbabilityMeasure_map_iff (hgen_meas τ).aemeasurable).2 inferInstance
    apply Measure.ext_prod
    intro A BC hA hBC
    revert A hA
    suffices h3 : ∀ (A : Set ℝ) (B : Set ℝ) (C : Set (Fin d → ℝ)),
        MeasurableSet A → MeasurableSet B → MeasurableSet C →
        Prot τ (A ×ˢ (B ×ˢ C)) = (GenBase.map (genMap τ)) (A ×ˢ (B ×ˢ C)) by
      intro A hA
      let μ₁ : Measure (ℝ × (Fin d → ℝ)) := (Prot τ).restrict (A ×ˢ Set.univ) |>.map Prod.snd
      let μ₂ : Measure (ℝ × (Fin d → ℝ)) :=
        (GenBase.map (genMap τ)).restrict (A ×ˢ Set.univ) |>.map Prod.snd
      have hμ_eq : μ₁ = μ₂ := by
        have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
        have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
        apply Measure.ext_prod
        intro B C hB hC
        simp only [μ₁, μ₂, Measure.map_apply measurable_snd (hB.prod hC),
          Measure.restrict_apply (measurable_snd (hB.prod hC))]
        have hpre : Prod.snd ⁻¹' (B ×ˢ C) ∩ (A ×ˢ (Set.univ : Set (ℝ × (Fin d → ℝ)))) =
            A ×ˢ (B ×ˢ C) := by ext ⟨u, v, z⟩; simp [and_comm]
        rw [hpre, h3 A B C hA hB hC]
      have hval := congrArg (fun ν : Measure (ℝ × (Fin d → ℝ)) ↦ ν BC) hμ_eq
      simp only [μ₁, μ₂, Measure.map_apply measurable_snd hBC,
        Measure.restrict_apply (measurable_snd hBC)] at hval
      have hpre : Prod.snd ⁻¹' BC ∩ (A ×ˢ (Set.univ : Set (ℝ × (Fin d → ℝ)))) = A ×ˢ BC := by
        ext ⟨u, p⟩; simp [and_comm]
      rwa [hpre] at hval
    intro A B C hA hB hC
    rw [withDensity_apply _ (hA.prod (hB.prod hC)),
      Measure.map_apply (hgen_meas τ) (hA.prod (hB.prod hC))]
    have hkern_meas : Measurable fun q : ℝ × (Fin d → ℝ) ↦
        gaussianReal (Real.sqrt 2 * m τ q.2) vMinus A := by
      have hm_meas : Measurable fun q : ℝ × (Fin d → ℝ) ↦ Real.sqrt 2 * m τ q.2 := by
        dsimp [m]; fun_prop
      have hkern : Measurable fun μ : ℝ ↦ gaussianReal μ vMinus A := by
        have heq : (fun μ : ℝ ↦ gaussianReal μ vMinus A) =
            fun μ ↦ ∫⁻ y, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + y) ∂gaussianReal 0 vMinus := by
          ext μ
          have hs : gaussianReal μ vMinus = (gaussianReal 0 vMinus).map (μ + ·) := by
            rw [gaussianReal_map_const_add, zero_add]
          rw [hs, Measure.map_apply (measurable_const_add μ) hA,
            ← lintegral_indicator_one (measurable_const_add μ hA)]
          rfl
        rw [heq]
        exact Measurable.lintegral_prod_right'
          ((measurable_const.indicator hA).comp (measurable_fst.add measurable_snd))
      exact hkern.comp hm_meas
    have hLHS : ∫⁻ w in A ×ˢ (B ×ˢ C), ENNReal.ofReal (r τ w) ∂Qrot =
        (gaussianReal 0 vMinus B) *
          ∫⁻ z in C, (gaussianReal (Real.sqrt 2 * m τ z) vMinus A) ∂μZ := by
      rw [← lintegral_indicator (hA.prod (hB.prod hC))]
      dsimp only [Qrot]
      rw [MeasureTheory.lintegral_prod_symm _
        ((hr_meas τ).ennreal_ofReal.indicator (hA.prod (hB.prod hC))).aemeasurable]
      have h1 : ∀ p : ℝ × (Fin d → ℝ),
          ∫⁻ u, (A ×ˢ (B ×ˢ C)).indicator (fun w ↦ ENNReal.ofReal (r τ w)) (u, p)
            ∂gaussianReal 0 vPlus =
            (B ×ˢ C).indicator
              (fun q : ℝ × (Fin d → ℝ) ↦ gaussianReal (Real.sqrt 2 * m τ q.2) vMinus A) p := by
        intro ⟨u₂, z⟩
        by_cases hp : (u₂, z) ∈ B ×ˢ C
        · simp only [hp, Set.indicator_of_mem]
          have hindA : (fun u ↦ (A ×ˢ (B ×ˢ C)).indicator
              (fun w ↦ ENNReal.ofReal (r τ w)) (u, u₂, z)) =
              A.indicator (fun u ↦ ENNReal.ofReal (r τ (u, u₂, z))) := by
            ext u; by_cases hu : u ∈ A <;> simp [hu, hp.1, hp.2]
          rw [hindA, lintegral_indicator hA]
          have hpos : ∀ u, 0 < gaussianPDFReal 0 vPlus u := fun u ↦ by
            have hv_pos : (0 : ℝ) < (vPlus : ℝ) := by change 0 < 1 + ρ; linarith
            simp only [gaussianPDFReal]; positivity
          have hwd : gaussianReal 0 vPlus =
              volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) := by
            ext s hs; rw [gaussianReal_apply 0 hvPlus_ne s, withDensity_apply _ hs]; rfl
          rw [hwd, MeasureTheory.restrict_withDensity hA,
            lintegral_withDensity_eq_lintegral_mul _
              (by dsimp [gaussianPDFReal]; fun_prop) (by dsimp [r, gaussianPDFReal]; fun_prop)]
          have hcancel : ((fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) *
              (fun u ↦ ENNReal.ofReal (r τ (u, u₂, z)))) =
              fun u ↦ ENNReal.ofReal (gaussianPDFReal (Real.sqrt 2 * m τ z) vMinus u) := by
            ext u
            simp only [Pi.mul_apply]
            rw [← ENNReal.ofReal_mul (le_of_lt (hpos u))]
            dsimp [r]
            rw [mul_div_cancel₀ _ (ne_of_gt (hpos u))]
          rw [hcancel, gaussianReal_apply _ hvMinus_ne A]; rfl
        · have h0 : (fun u ↦ (A ×ˢ (B ×ˢ C)).indicator
              (fun w ↦ ENNReal.ofReal (r τ w)) (u, u₂, z)) = 0 := by
            ext u; simp [Set.indicator_of_notMem (show (u, u₂, z) ∉ A ×ˢ (B ×ˢ C) by
              intro h; exact hp h.2)]
          rw [h0, lintegral_zero_fun, Set.indicator_of_notMem hp]
      simp_rw [h1]
      rw [MeasureTheory.lintegral_prod _ (hkern_meas.indicator (hB.prod hC)).aemeasurable]
      have hsplitBC : ∀ u₂ : ℝ,
          ∫⁻ z, (B ×ˢ C).indicator
            (fun q : ℝ × (Fin d → ℝ) ↦
              gaussianReal (Real.sqrt 2 * m τ q.2) vMinus A) (u₂, z) ∂μZ =
            B.indicator
              (fun _ ↦ ∫⁻ z in C, gaussianReal (Real.sqrt 2 * m τ z) vMinus A ∂μZ) u₂ := by
        intro u₂
        by_cases hu₂ : u₂ ∈ B
        · simp only [hu₂, Set.indicator_of_mem, ← lintegral_indicator hC]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ C <;> simp [hu₂, hz]
        · simp [hu₂]
      simp_rw [hsplitBC, lintegral_indicator hB, MeasureTheory.lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    rw [hLHS, ← lintegral_indicator_one ((hgen_meas τ) (hA.prod (hB.prod hC)))]
    dsimp only [GenBase]
    rw [MeasureTheory.lintegral_prod_symm
      ((genMap τ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator 1)
      (measurable_one.indicator ((hgen_meas τ) (hA.prod (hB.prod hC)))).aemeasurable]
    have hRHS1 : ∀ p : ℝ × (Fin d → ℝ),
        ∫⁻ e₁, (genMap τ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator 1 (e₁, p)
          ∂gaussianReal 0 vMinus =
          (B ×ˢ C).indicator
            (fun q : ℝ × (Fin d → ℝ) ↦ gaussianReal (Real.sqrt 2 * m τ q.2) vMinus A) p := by
      intro ⟨u₂, z⟩
      by_cases hp : (u₂, z) ∈ B ×ˢ C
      · simp only [hp, Set.indicator_of_mem]
        have hshift_eq : gaussianReal (Real.sqrt 2 * m τ z) vMinus A =
            (gaussianReal 0 vMinus).map (Real.sqrt 2 * m τ z + ·) A := by
          rw [gaussianReal_map_const_add, zero_add]
        rw [hshift_eq, Measure.map_apply (measurable_const_add _) hA,
          ← lintegral_indicator_one (measurable_const_add _ hA)]
        refine lintegral_congr fun e₁ ↦ ?_
        by_cases h1 : Real.sqrt 2 * m τ z + e₁ ∈ A <;>
          simp [genMap, hp.1, hp.2, h1]
      · have h0 : (fun e₁ ↦ (genMap τ ⁻¹' (A ×ˢ (B ×ˢ C))).indicator
            (1 : ℝ × ℝ × (Fin d → ℝ) → ℝ≥0∞) (e₁, u₂, z)) = 0 := by
          ext e₁
          have hnot : (e₁, u₂, z) ∉ genMap τ ⁻¹' (A ×ˢ (B ×ˢ C)) := by
            intro h; exact hp h.2
          simp [Set.indicator_of_notMem hnot]
        rw [h0, lintegral_zero_fun, Set.indicator_of_notMem hp]
    simp_rw [hRHS1]
    rw [MeasureTheory.lintegral_prod _ (hkern_meas.indicator (hB.prod hC)).aemeasurable]
    have hsplitBC : ∀ u₂ : ℝ,
        ∫⁻ z, (B ×ˢ C).indicator
          (fun q : ℝ × (Fin d → ℝ) ↦
            gaussianReal (Real.sqrt 2 * m τ q.2) vMinus A) (u₂, z) ∂μZ =
          B.indicator
            (fun _ ↦ ∫⁻ z in C, gaussianReal (Real.sqrt 2 * m τ z) vMinus A ∂μZ) u₂ := by
      intro u₂
      by_cases hu₂ : u₂ ∈ B
      · simp only [hu₂, Set.indicator_of_mem, ← lintegral_indicator hC]
        refine lintegral_congr fun z ↦ by by_cases hz : z ∈ C <;> simp [hu₂, hz]
      · simp [hu₂]
    simp_rw [hsplitBC, lintegral_indicator hB, MeasureTheory.lintegral_const,
      Measure.restrict_apply_univ, mul_comm]
  have hPnull_mem : ∀ τ : Fin d → Bool,
      Pnull τ ∈ marginalMatchedNullClass (simpleGaussianClass d) (simpleAltLaw d ρ) := by
    intro τ
    have hPnull_gen : Pnull τ = GenBase.map (Φ ∘ genMap τ) := by
      dsimp only [Pnull]
      rw [hProt_eq_gen τ, Measure.map_map Φ.measurable (hgen_meas τ)]
    let vτ : Fin d → ℝ := fun j ↦ Real.sqrt (ρ / (d : ℝ)) * sgn (τ j)
    let L_τ : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
      Matrix.fromBlocks
        (Matrix.of ![![Real.sqrt ((1 - ρ) / 2), Real.sqrt ((1 - ρ) / 2)],
          ![Real.sqrt ((1 - ρ) / 2), -Real.sqrt ((1 - ρ) / 2)]])
        (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ vτ j)
        0
        (1 : Matrix (Fin d) (Fin d) ℝ)
    let S_τ : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ := L_τ * L_τᵀ
    have hSτ_psd : S_τ.PosSemidef := by
      simpa [S_τ, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose L_τ
    let splitGen : (Fin 2 ⊕ Fin d → ℝ) → ℝ × ℝ × (Fin d → ℝ) := fun ξ ↦
      (Real.sqrt (1 - ρ) * ξ (Sum.inl 0), Real.sqrt (1 - ρ) * ξ (Sum.inl 1),
        fun j ↦ ξ (Sum.inr j))
    have hsplitGen_meas : Measurable splitGen := by
      refine Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
        (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
          (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
    have hGenBase_pi : GenBase =
        (Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)).map splitGen :=
      prod_gaussianReal_pi_eq_map d (by linarith) (by linarith)
    have h1_psd : (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ).PosSemidef :=
      Matrix.PosDef.one.posSemidef
    have hPnull_mv : Pnull τ = (multivariateGaussian 0 S_τ).map (equivSimpleObs d) := by
      have hmv : multivariateGaussian 0 S_τ =
          (multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ)).map
            (fun x ↦ L_τ.toEuclideanLin x + 0) := by
        rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd L_τ 0,
          map_zero, add_zero, Matrix.mul_one]
      have hLτ_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin d) ↦
          L_τ.toEuclideanLin x + 0 :=
        L_τ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
      have htoLp_meas :
          Measurable (WithLp.toLp 2 : (Fin 2 ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin d)) :=
        (PiLp.continuous_toLp 2 _).measurable
      rw [hmv, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
        Measure.map_map (equivSimpleObs d).continuous.measurable hLτ_meas,
        Measure.map_map ((equivSimpleObs d).continuous.measurable.comp hLτ_meas) htoLp_meas,
        hPnull_gen, hGenBase_pi,
        Measure.map_map (Φ.measurable.comp (hgen_meas τ)) hsplitGen_meas]
      congr 1; funext ξ
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
      have hvτ_sum : (∑ j : Fin d,
          Real.sqrt ρ / Real.sqrt (d : ℝ) * sgn (τ j) * ξ (Sum.inr j)) =
          Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · suffices (Real.sqrt 2 *
              (Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j)) +
              Real.sqrt (1 - ρ) * ξ (Sum.inl 0) + Real.sqrt (1 - ρ) * ξ (Sum.inl 1)) /
              Real.sqrt 2 =
            Real.sqrt (1 - ρ) / Real.sqrt 2 * ξ (Sum.inl 0) +
              Real.sqrt (1 - ρ) / Real.sqrt 2 * ξ (Sum.inl 1) +
              Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j) by
          simpa [Φ, genMap, splitGen, m, vτ, equivSimpleObs, L_τ, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.vecHead, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            hvτ_sum] using this
        field_simp [h2ne]; ring
      · suffices (Real.sqrt 2 *
              (Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j)) +
              Real.sqrt (1 - ρ) * ξ (Sum.inl 0) - Real.sqrt (1 - ρ) * ξ (Sum.inl 1)) /
              Real.sqrt 2 =
            Real.sqrt (1 - ρ) / Real.sqrt 2 * ξ (Sum.inl 0) +
              -(Real.sqrt (1 - ρ) / Real.sqrt 2 * ξ (Sum.inl 1)) +
              Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j) by
          simpa [Φ, genMap, splitGen, m, vτ, equivSimpleObs, L_τ, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, hvτ_sum] using this
        field_simp [h2ne]; ring
      · apply WithLp.ofLp_injective; ext j
        simp [Φ, genMap, splitGen, equivSimpleObs, L_τ, Matrix.toLpLin_apply,
          Matrix.fromBlocks_mulVec]
    have hPnull_gauss : Pnull τ ∈ simpleGaussianClass d := ⟨0, S_τ, hSτ_psd, hPnull_mv⟩
    have hPnull_ci : IsCondIndepLaw (Pnull τ) := by
      let L'_τ : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
        Matrix.fromBlocks
          (Matrix.of ![![0, Real.sqrt (1 - ρ)],
            ![Real.sqrt (1 - ρ), 0]])
          (Matrix.of fun (_ : Fin 2) (j : Fin d) ↦ vτ j)
          0
          (1 : Matrix (Fin d) (Fin d) ℝ)
      have hL'_sq : L'_τ * (L'_τ)ᵀ = S_τ := by
        dsimp only [L'_τ, S_τ, L_τ]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
          zero_add, Matrix.mul_one, Matrix.one_mul]
        refine congrArg (fun M ↦
          Matrix.fromBlocks
            (M + (Matrix.of fun _ j ↦ vτ j) * (Matrix.of fun _ j ↦ vτ j)ᵀ)
            (Matrix.of fun _ j ↦ vτ j) (Matrix.of fun _ j ↦ vτ j)ᵀ 1) ?_
        have hdiag' : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) =
            Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) +
              Real.sqrt (1 - ρ) / Real.sqrt 2 * (Real.sqrt (1 - ρ) / Real.sqrt 2) := by
          rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag'
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag'
      let ψDirect : ℝ × ℝ × (Fin d → ℝ) → ℝ × ℝ × EuclideanSpace ℝ (Fin d) :=
        fun e ↦ (m τ e.2.2 + e.2.1, m τ e.2.2 + e.1, WithLp.toLp 2 e.2.2)
      have hψDirect_meas : Measurable ψDirect := by
        refine Measurable.prodMk (by dsimp [m]; fun_prop)
          (Measurable.prodMk (by dsimp [m]; fun_prop)
            ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_snd.comp measurable_snd)))
      have hPnull_direct : Pnull τ = GenBase.map ψDirect := by
        have hmv' : multivariateGaussian 0 S_τ =
            (multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ)).map
              (fun x ↦ L'_τ.toEuclideanLin x + 0) := by
          rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd L'_τ 0,
            map_zero, add_zero, Matrix.mul_one, hL'_sq]
        have hL'τ_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin d) ↦
            L'_τ.toEuclideanLin x + 0 :=
          L'_τ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
        have htoLp_meas :
            Measurable (WithLp.toLp 2 : (Fin 2 ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin d)) :=
          (PiLp.continuous_toLp 2 _).measurable
        rw [hPnull_mv, hmv', TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
          Measure.map_map (equivSimpleObs d).continuous.measurable hL'τ_meas,
          Measure.map_map ((equivSimpleObs d).continuous.measurable.comp hL'τ_meas) htoLp_meas,
          hGenBase_pi, Measure.map_map hψDirect_meas hsplitGen_meas]
        congr 1; funext ξ
        have hvτ_sum : (∑ j : Fin d,
            Real.sqrt ρ / Real.sqrt (d : ℝ) * sgn (τ j) * ξ (Sum.inr j)) =
            Real.sqrt ρ / Real.sqrt (d : ℝ) * ∑ j : Fin d, sgn (τ j) * ξ (Sum.inr j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [ψDirect, splitGen, m, vτ, equivSimpleObs, L'_τ, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.vecHead, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            hvτ_sum, add_comm]
        · simp [ψDirect, splitGen, m, vτ, equivSimpleObs, L'_τ, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, hvτ_sum, add_comm]
        · apply WithLp.ofLp_injective; ext j
          simp [ψDirect, splitGen, equivSimpleObs, L'_τ, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec]
      let Xg : ℝ × ℝ × (Fin d → ℝ) → ℝ := fun e ↦ (ψDirect e).1
      let Yg : ℝ × ℝ × (Fin d → ℝ) → ℝ := fun e ↦ (ψDirect e).2.1
      let Zg : ℝ × ℝ × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun e ↦ (ψDirect e).2.2
      have hXg_meas : Measurable Xg := measurable_fst.comp hψDirect_meas
      have hZg_meas : Measurable Zg := (measurable_snd.comp measurable_snd).comp hψDirect_meas
      have hind_fst_snd : IndepFun Prod.fst Prod.snd GenBase := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B hA hB
        have hp1 : (Prod.fst : ℝ × ℝ × (Fin d → ℝ) → ℝ) ⁻¹' A = A ×ˢ Set.univ := by
          ext ⟨a, _⟩; simp
        have hp2 : (Prod.snd : ℝ × ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) ⁻¹' B =
            Set.univ ×ˢ B := by
          ext ⟨_, b⟩; simp
        have hp12 : (A ×ˢ (Set.univ : Set (ℝ × (Fin d → ℝ)))) ∩ (Set.univ ×ˢ B) = A ×ˢ B := by
          ext ⟨a, b⟩; simp
        dsimp only [GenBase]
        rw [hp1, hp2, hp12, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
          measure_univ, measure_univ, mul_one, one_mul]
      have hind_e1 : IndepFun Prod.fst (fun e : ℝ × ℝ × (Fin d → ℝ) ↦ (Xg e, Zg e)) GenBase := by
        have hcomp : (fun e : ℝ × ℝ × (Fin d → ℝ) ↦ (Xg e, Zg e)) =
            (fun q : ℝ × (Fin d → ℝ) ↦ (m τ q.2 + q.1, WithLp.toLp 2 q.2)) ∘ Prod.snd := by
          funext ⟨_, _, _⟩; rfl
        rw [hcomp]
        exact hind_fst_snd.comp measurable_id
          (Measurable.prodMk (by dsimp [m]; fun_prop)
            ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd))
      have he1_law : GenBase.map Prod.fst = gaussianReal 0 vMinus := by
        dsimp only [GenBase]; rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hQ0 : IsRegularCondDistrib GenBase (fun e ↦ (Xg e, Zg e)) Prod.fst
          (fun _ ↦ gaussianReal 0 vMinus) := by
        rw [isRegularCondDistrib_iff, isMarkovKernelMap_iff]
        refine ⟨⟨fun _ ↦ inferInstance, fun _ _ ↦ measurable_const⟩, fun B G hB hG ↦ ?_⟩
        rw [Measure.real, hind_e1.symm.measure_inter_preimage_eq_mul B G hB hG,
          ENNReal.toReal_mul, integral_const, smul_eq_mul]
        congr 1
        · simp [Measure.real, Measure.map_apply (hXg_meas.prodMk hZg_meas) hB]
        · rw [← he1_law]; simp [Measure.real, Measure.map_apply measurable_fst hG]
      let φY : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ :=
        fun p ↦ m τ (WithLp.ofLp p.1.2) + p.2
      have hφY_meas : Measurable φY := by
        dsimp [φY, m]
        refine Measurable.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ?_)) measurable_snd
        exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
          measurable_snd).comp measurable_fst
      have hsub :=
        (prop3_substitution_condDistrib (hXg_meas.prodMk hZg_meas) measurable_fst hQ0 hφY_meas).1
      have hYg_eq : (fun e ↦ φY ((Xg e, Zg e), e.1)) = Yg := by
        funext ⟨_, _, _⟩; rfl
      rw [hYg_eq] at hsub
      let Qkernel : EuclideanSpace ℝ (Fin d) → Measure ℝ :=
        fun z ↦ (gaussianReal 0 vMinus).map (fun y ↦ m τ (WithLp.ofLp z) + y)
      have hQprob : ∀ z, IsProbabilityMeasure (Qkernel z) := fun _ ↦
        (Measure.isProbabilityMeasure_map_iff (measurable_const_add _).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (Pnull τ) := by
        rw [hPnull_direct]
        exact (Measure.isProbabilityMeasure_map_iff hψDirect_meas.aemeasurable).2 inferInstance
      have hsub_map : IsRegularCondDistrib (Pnull τ)
          (fun p ↦ (p.1, p.2.2)) (fun p ↦ p.2.1) (fun q ↦ Qkernel q.2) := by
        rw [isRegularCondDistrib_iff]
        refine ⟨hsub.isMarkovKernelMap, fun B G hB hG ↦ ?_⟩
        have hXZ_meas : Measurable fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2.2) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have hY_meas : Measurable fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2.1 :=
          measurable_fst.comp measurable_snd
        rw [hPnull_direct, Measure.real,
          Measure.map_apply hψDirect_meas ((hXZ_meas hB).inter (hY_meas hG)),
          Measure.map_map hXZ_meas hψDirect_meas]
        exact ((isRegularCondDistrib_iff _ _ _ _).1 hsub).2 B G hB hG
      rw [isCondIndepLaw_iff]
      exact (prop4_condIndep_of_condDistrib_factor measurable_fst
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
        hsub_map hQprob (fun _ _ _ _ ↦ rfl)).2.2
    rw [mem_marginalMatchedNullClass]
    refine ⟨⟨hPnull_gauss, hPnull_ci⟩, ?_⟩
    have hpZ_meas : Measurable fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2.2 :=
      measurable_snd.comp measurable_snd
    rw [hPnull_gen, ← hQrot_map,
      Measure.map_map hpZ_meas (Φ.measurable.comp (hgen_meas τ)),
      Measure.map_map hpZ_meas Φ.measurable]
    have hm1 : ((fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2.2) ∘ (Φ ∘ genMap τ)) =
        WithLp.toLp 2 ∘ (Prod.snd ∘ Prod.snd) := by
      funext _; rfl
    have hm2 : ((fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2.2) ∘ Φ) =
        WithLp.toLp 2 ∘ (Prod.snd ∘ Prod.snd) := by
      funext _; rfl
    rw [hm1, hm2,
      ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_snd.comp measurable_snd),
      ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_snd.comp measurable_snd)]
    congr 1
    dsimp only [GenBase, Qrot]
    have hp1 : ((gaussianReal 0 vMinus).prod ((gaussianReal 0 vMinus).prod μZ)).map
        (Prod.snd ∘ Prod.snd) = μZ := by
      rw [← Measure.map_map measurable_snd measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hp2 : ((gaussianReal 0 vPlus).prod ((gaussianReal 0 vMinus).prod μZ)).map
        (Prod.snd ∘ Prod.snd) = μZ := by
      rw [← Measure.map_map measurable_snd measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_snd_prod, measure_univ, one_smul]
    exact hp1.trans hp2.symm
  let Φn : (Fin n → ℝ × ℝ × (Fin d → ℝ)) ≃ᵐ (Fin n → ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight fun _ ↦ Φ
  let Qrot_n : Measure (Fin n → ℝ × ℝ × (Fin d → ℝ)) := iidSampleLaw n Qrot
  let f_mix : (Fin n → ℝ × ℝ × (Fin d → ℝ)) → ℝ :=
    fun v ↦ ((2 : ℝ) ^ d)⁻¹ * ∑ τ : Fin d → Bool, ∏ i : Fin n, r τ (v i)
  have hf_mix_nonneg : ∀ v, 0 ≤ f_mix v := fun v ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦
      Finset.prod_nonneg fun i _ ↦ hr_nonneg τ (v i))
  have hf_mix_meas : Measurable f_mix :=
    measurable_const.mul (Finset.measurable_sum _ fun τ _ ↦
      Finset.measurable_prod _ fun i _ ↦ (hr_meas τ).comp (measurable_pi_apply i))
  let Pmix_rot : Measure (Fin n → ℝ × ℝ × (Fin d → ℝ)) :=
    Qrot_n.withDensity (fun v ↦ ENNReal.ofReal (f_mix v))
  let Pmix : Measure (Fin n → ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := Pmix_rot.map Φn
  have hProt_n : ∀ τ : Fin d → Bool,
      Qrot_n.withDensity (fun v ↦ ENNReal.ofReal (∏ i : Fin n, r τ (v i))) =
        iidSampleLaw n (Prot τ) := by
    intro τ
    have hProt_prob : IsProbabilityMeasure (Prot τ) := by
      rw [hProt_eq_gen τ]
      exact (Measure.isProbabilityMeasure_map_iff (hgen_meas τ).aemeasurable).2 inferInstance
    dsimp only [Qrot_n]
    rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
    symm
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hprod_ind : (fun v : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦
        (Set.univ.pi s).indicator (fun v' ↦ ENNReal.ofReal (∏ i : Fin n, r τ (v' i))) v) =
        fun v ↦ ∏ i : Fin n, (s i).indicator (fun w ↦ ENNReal.ofReal (r τ w)) (v i) := by
      ext v
      by_cases hv : v ∈ Set.univ.pi s
      · simp only [hv, Set.indicator_of_mem]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hr_nonneg τ (v i)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hvi : v i ∈ s i := hv i (Set.mem_univ i)
        simp only [hvi, Set.indicator_of_mem]
      · rw [Set.indicator_of_notMem hv]
        simp only [Set.mem_univ_pi, not_forall] at hv
        rcases hv with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hprod_ind]
    rw [TauCeti.lintegral_fintype_prod_eq_prod₀ _
      (fun i ↦ ((hr_meas τ).ennreal_ofReal.indicator (hs i)).aemeasurable)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]
  have hPmix_eq_sum : Pmix =
      ∑ τ : Fin d → Bool, ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) • iidSampleLaw n (Pnull τ) := by
    have hrot_sum : Pmix_rot =
        ∑ τ : Fin d → Bool, ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) • iidSampleLaw n (Prot τ) := by
      ext A hA
      rw [withDensity_apply _ hA]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      have hrew : (fun v : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦ ENNReal.ofReal (f_mix v)) =
          fun v ↦ ∑ τ : Fin d → Bool,
            ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) *
              ENNReal.ofReal (∏ i : Fin n, r τ (v i)) := by
        ext v
        dsimp only [f_mix]
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun τ _ ↦
            Finset.prod_nonneg fun i _ ↦ hr_nonneg τ (v i),
          Finset.mul_sum]
      simp_rw [hrew]
      rw [lintegral_finsetSum Finset.univ
        (f := fun (τ : Fin d → Bool) (v : Fin n → ℝ × ℝ × (Fin d → ℝ)) ↦
          ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) * ENNReal.ofReal (∏ i : Fin n, r τ (v i)))
        fun τ _ ↦ measurable_const.mul ((Finset.measurable_prod _ fun i _ ↦
          (hr_meas τ).comp (measurable_pi_apply i)).ennreal_ofReal)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [lintegral_const_mul (ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹))
        (f := fun v : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦ ENNReal.ofReal (∏ i : Fin n, r τ (v i)))
        ((Finset.measurable_prod _ fun i _ ↦
          (hr_meas τ).comp (measurable_pi_apply i)).ennreal_ofReal),
        ← withDensity_apply _ hA, hProt_n τ]
    dsimp only [Pmix]
    rw [hrot_sum]
    ext A hA
    rw [Measure.map_apply Φn.measurable hA]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have hProt_prob : IsProbabilityMeasure (Prot τ) := by
      rw [hProt_eq_gen τ]
      exact (Measure.isProbabilityMeasure_map_iff (hgen_meas τ).aemeasurable).2 inferInstance
    have hpi_map : (iidSampleLaw n (Prot τ)).map Φn = iidSampleLaw n (Pnull τ) := by
      rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
      symm
      apply Measure.pi_eq
      intro s hs
      rw [Measure.map_apply Φn.measurable (MeasurableSet.univ_pi hs)]
      have hpre : Φn ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ Φ ⁻¹' s i := by
        ext v; simp [Φn, MeasurableEquiv.piCongrRight]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply Φ.measurable (hs i)]
    rw [← hpi_map, Measure.map_apply Φn.measurable hA]
  have hPnull_prob : ∀ P₀ ∈ marginalMatchedNullClass (simpleGaussianClass d) (simpleAltLaw d ρ),
      IsProbabilityMeasure (iidSampleLaw n P₀) := by
    intro P₀ hP₀
    rw [mem_marginalMatchedNullClass] at hP₀
    rcases hP₀.1.1 with ⟨m₀, S₀, _, rfl⟩
    have : IsProbabilityMeasure ((multivariateGaussian m₀ S₀).map (equivSimpleObs d)) :=
      (Measure.isProbabilityMeasure_map_iff
        (equivSimpleObs d).continuous.measurable.aemeasurable).2 inferInstance
    infer_instance
  have hPmix_hull : Pmix ∈
      tvClosedConvexHull
        (iidSampleLaw n ''
          marginalMatchedNullClass (simpleGaussianClass d) (simpleAltLaw d ρ)) := by
    apply measureConvexHull_subset_tvClosedConvexHull
    · rintro _ ⟨P₀, hP₀, rfl⟩; exact hPnull_prob P₀ hP₀
    · rw [mem_measureConvexHull_iff]
      let eBool := Fintype.equivFin (Fin d → Bool)
      have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
      refine ⟨Fintype.card (Fin d → Bool), Fintype.card_pos,
        fun _ ↦ ((2 : ℝ) ^ d)⁻¹,
        fun idx ↦ iidSampleLaw n (Pnull (eBool.symm idx)),
        fun _ ↦ by positivity,
        by simp [hcard],
        fun idx ↦ ⟨Pnull (eBool.symm idx), hPnull_mem _, rfl⟩, ?_⟩
      rw [hPmix_eq_sum, ← eBool.sum_comp]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp
  have hQ_n_map : Qrot_n.map Φn = iidSampleLaw n (simpleAltLaw d ρ) := by
    have : IsProbabilityMeasure (simpleAltLaw d ρ) := by
      rw [← hQrot_map]
      exact (Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).2 inferInstance
    dsimp only [Qrot_n]
    rw [iidSampleLaw_eq_pi, iidSampleLaw_eq_pi]
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply Φn.measurable (MeasurableSet.univ_pi hs)]
    have hpre : Φn ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ Φ ⁻¹' s i := by
      ext v; simp [Φn, MeasurableEquiv.piCongrRight]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hQrot_map, Measure.map_apply Φ.measurable (hs i)]
  have hPmix_prob : IsProbabilityMeasure Pmix_rot := by
    have h1 : IsProbabilityMeasure Pmix := (mem_tvClosedConvexHull_iff.1 hPmix_hull).1
    refine ⟨?_⟩
    have : Pmix Set.univ = 1 := measure_univ
    rwa [Measure.map_apply Φn.measurable MeasurableSet.univ, Set.preimage_univ] at this
  have hdTV_eq : dTV Pmix (iidSampleLaw n (simpleAltLaw d ρ)) = dTV Pmix_rot Qrot_n := by
    rw [← hQ_n_map]
    exact dTV_map_measurableEquiv Pmix_rot Qrot_n Φn
  have hf_sq_exp : ∀ v : Fin n → ℝ × ℝ × (Fin d → ℝ),
      f_mix v ^ 2 = ((2 : ℝ) ^ d)⁻¹ ^ 2 *
        ∑ τ : Fin d → Bool, ∑ τ' : Fin d → Bool,
          ∏ i : Fin n, (r τ (v i) * r τ' (v i)) := by
    intro v
    dsimp only [f_mix]
    rw [mul_pow, sq (∑ τ : Fin d → Bool, _), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hpair_int : ∀ τ τ' : Fin d → Bool,
      Integrable (fun v : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦
        ∏ i : Fin n, (r τ (v i) * r τ' (v i))) Qrot_n := by
    intro τ τ'
    have h1 := (single_block_rotated_ratio_integral hd (le_of_lt hρ0) hρ1 τ τ').1
    have hm : Measurable fun v : Fin n → ℝ × ℝ × (Fin d → ℝ) ↦
        ∏ i : Fin n, (r τ (v i) * r τ' (v i)) :=
      Finset.measurable_prod _ fun i _ ↦
        ((hr_meas τ).mul (hr_meas τ')).comp (measurable_pi_apply i)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : ∀ v : Fin n → ℝ × ℝ × (Fin d → ℝ),
        ‖∏ i : Fin n, (r τ (v i) * r τ' (v i))‖ₑ =
          ∏ i : Fin n, ‖r τ (v i) * r τ' (v i)‖ₑ := fun v ↦ by
      have hnn : ∀ i : Fin n, 0 ≤ r τ (v i) * r τ' (v i) := fun i ↦
        mul_nonneg (hr_nonneg τ (v i)) (hr_nonneg τ' (v i))
      rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ hnn i),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i]
      exact Finset.prod_congr rfl fun i _ ↦ (Real.eNorm_eq_ofReal (hnn i)).symm
    simp_rw [henorm]
    dsimp only [Qrot_n]
    have hrprod_meas : Measurable fun w ↦ ‖r τ w * r τ' w‖ₑ :=
      (Measurable.mul (f := r τ) (g := r τ') (hr_meas τ) (hr_meas τ')).eNorm
    rw [iidSampleLaw_eq_pi, TauCeti.lintegral_fintype_prod_eq_prod _
      (f := fun (_ : Fin n) w ↦ ‖r τ w * r τ' w‖ₑ) (fun _ ↦ hrprod_meas)]
    exact ENNReal.prod_lt_top fun _ _ ↦ h1.2
  have hf2_int : Integrable (fun v ↦ f_mix v ^ 2) Qrot_n := by
    simp_rw [hf_sq_exp]
    exact (integrable_finsetSum _ fun τ _ ↦
      integrable_finsetSum _ fun τ' _ ↦ hpair_int τ τ').const_mul _
  have hf2_val : ∫ v, f_mix v ^ 2 ∂Qrot_n = simpleGaussianChiSqPlusOne n d ρ := by
    simp_rw [hf_sq_exp]
    rw [integral_const_mul,
      integral_finsetSum _ fun τ _ ↦ integrable_finsetSum _ fun τ' _ ↦ hpair_int τ τ']
    have hsum_inner : ∀ τ : Fin d → Bool,
        ∫ v, (∑ τ' : Fin d → Bool, ∏ i : Fin n, (r τ (v i) * r τ' (v i))) ∂Qrot_n =
          ∑ τ' : Fin d → Bool,
            ((1 + ρ) / (1 + (3 - 4 *
              ((Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card : ℝ) / (d : ℝ)) * ρ)) ^ n := by
      intro τ
      rw [integral_finsetSum _ fun τ' _ ↦ hpair_int τ τ']
      refine Finset.sum_congr rfl fun τ' _ ↦ ?_
      dsimp only [Qrot_n]
      rw [iidSampleLaw_eq_pi,
        MeasureTheory.integral_fintype_prod_eq_pow (fun w ↦ r τ w * r τ' w),
        Fintype.card_fin,
        (single_block_rotated_ratio_integral hd (le_of_lt hρ0) hρ1 τ τ').2]
    simp_rw [hsum_inner]
    let F : ℕ → ℝ := fun k ↦ ((1 + ρ) / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ)) ^ n
    change ((2 : ℝ) ^ d)⁻¹ ^ 2 *
        (∑ τ : Fin d → Bool, ∑ τ' : Fin d → Bool,
          F (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card) =
      simpleGaussianChiSqPlusOne n d ρ
    rw [sum_hypercube_pairs_hamming d F, simpleGaussianChiSqPlusOne_eq]
    have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    simp only [F, div_pow]
    calc ((2 : ℝ) ^ d)⁻¹ ^ 2 * ((2 : ℝ) ^ d *
          ∑ k ∈ Finset.range (d + 1),
            (Nat.choose d k : ℝ) * ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n))
        = ((2 : ℝ) ^ d)⁻¹ *
          ∑ k ∈ Finset.range (d + 1),
            (Nat.choose d k : ℝ) * ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) := by
            generalize ∑ k ∈ Finset.range (d + 1),
              (Nat.choose d k : ℝ) *
                ((1 + ρ) ^ n / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) = S
            field_simp [h2ne]
      _ = (1 + ρ) ^ n *
          ∑ k ∈ Finset.range (d + 1),
            (Nat.choose d k : ℝ) /
              ((2 : ℝ) ^ d * (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            generalize (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n = Dk
            simp only [div_eq_mul_inv, mul_inv]
            ring
  have htv_sq := lemma2_tv_sq_le_chiSq Pmix_rot Qrot_n hf_mix_meas hf_mix_nonneg rfl hf2_int
  rw [hf2_val] at htv_sq
  have htv_le : dTV Pmix_rot Qrot_n ≤
      (1 / 2 : ℝ) * Real.sqrt (-1 + simpleGaussianChiSqPlusOne n d ρ) := by
    have hd0 : 0 ≤ dTV Pmix_rot Qrot_n := dTV_nonneg Pmix_rot Qrot_n
    have hsq0 : 0 ≤ dTV Pmix_rot Qrot_n ^ 2 := sq_nonneg _
    have h1 : dTV Pmix_rot Qrot_n ^ 2 ≤
        ((1 / 2 : ℝ) * Real.sqrt (-1 + simpleGaussianChiSqPlusOne n d ρ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq h1 (by positivity)
  have : IsProbabilityMeasure (iidSampleLaw n (simpleAltLaw d ρ)) := by
    rw [← hQ_n_map]
    exact (Measure.isProbabilityMeasure_map_iff Φn.measurable.aemeasurable).2 inferInstance
  have hl1 := lemma1_power_le_size_add_tv
    (Pset := iidSampleLaw n ''
      marginalMatchedNullClass (simpleGaussianClass d) (simpleAltLaw d ρ))
    (by rintro _ ⟨P₀, hP₀, rfl⟩; exact hPnull_prob P₀ hP₀)
    hψ
    (by rintro _ ⟨P₀, hP₀, rfl⟩; exact hsize P₀ hP₀)
    hPmix_hull
    (iidSampleLaw n (simpleAltLaw d ρ))
  rw [hdTV_eq] at hl1
  linarith

/-- **Theorem 6, Asymptotic Limit (`article.tex:1609`)**: For fixed sample size $n$ and
correlation $\rho \in (0, 1)$, the Theorem 6 upper bound on power converges to the nominal size
$\alpha$ as $d \to \infty$. -/
theorem thm6_power_bound_tendsto_size (n : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (α : ℝ) :
    Tendsto
      (fun d : ℕ ↦ α + (1 / 2 : ℝ) * Real.sqrt (-1 + simpleGaussianChiSqPlusOne n d ρ))
      atTop (𝓝 α) := by
  have h1 := tendsto_simpleGaussianChiSqPlusOne_one n (le_of_lt hρ0) hρ1
  have h2 : Tendsto (fun d : ℕ ↦ -1 + simpleGaussianChiSqPlusOne n d ρ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add h1
  have h3 : Tendsto
      (fun d : ℕ ↦ α + (1 / 2 : ℝ) * Real.sqrt (-1 + simpleGaussianChiSqPlusOne n d ρ))
      atTop (𝓝 (α + (1 / 2 : ℝ) * Real.sqrt 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h2.sqrt)
  simpa using h3

end Papers.arxiv_2101_07108
