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

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Rotated Density-Ratio Integrals and Binomial Chebyshev Limit

Exact evaluation of the single-block rotated Gaussian density-ratio $L^2$-inner-product integral
(`single_block_rotated_ratio_integral`), hypercube Hamming-agreement sum
(`sum_hypercube_pairs_hamming`), and binomial Chebyshev $d \to \infty$ limit
(`tendsto_simpleGaussianChiSqPlusOne_one`) shared by **Theorems 6 and 7** in **Appendix A.1** of
Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with
Applications to Functional Data Analysis* (`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_07108

/-- The chi-square mixture quantity $(1 + \rho)^n \sum_{k=0}^d \frac{\binom{d}{k}}{2^d (1 + (3 -
4k/d)\rho)^n}$ appearing in Theorems 6 and 7 (`article.tex:1607, 1790`). -/
noncomputable def simpleGaussianChiSqPlusOne (n d : ℕ) (ρ : ℝ) : ℝ :=
  (1 + ρ) ^ n *
    ∑ k ∈ Finset.range (d + 1),
      (Nat.choose d k : ℝ) / ((2 : ℝ) ^ d * (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n)

theorem simpleGaussianChiSqPlusOne_eq (n d : ℕ) (ρ : ℝ) :
    simpleGaussianChiSqPlusOne n d ρ =
      (1 + ρ) ^ n *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) / ((2 : ℝ) ^ d * (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) ^ n) := by
  rfl

/-- Shifted 1D Gaussian integral: for $b > 0$ and $c \in \mathbb{R}$,
$\int_{\mathbb{R}} \exp(-b x^2 + c x)\,dx = \sqrt{\pi / b}\,\exp(c^2 / (4 b))$. -/
private lemma integral_gaussian_shift {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ x : ℝ, Real.exp (-b * x ^ 2 + c * x) =
      Real.sqrt (Real.pi / b) * Real.exp (c ^ 2 / (4 * b)) := by
  have hrew : (fun x : ℝ ↦ Real.exp (-b * x ^ 2 + c * x)) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / (4 * b)) *
        Real.exp (-b * (x - c / (2 * b)) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hb]
    ring
  rw [hrew, integral_const_mul, mul_comm]
  congr 1
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) (c / (2 * b))]
  exact integral_gaussian b

/-- Second-moment exponential integral under `gaussianReal 0 v`: for $v : \mathbb{R}_{\ge 0}$ and
$c \in \mathbb{R}$ with $2 c v < 1$,
$\int_{\mathbb{R}} \exp(c x^2)\,d\mathcal{N}(0, v)(x) = (1 - 2 c v)^{-1/2}$. -/
private lemma integral_exp_sq_gaussianReal (v : ℝ≥0) {c : ℝ} (hc : 2 * c * (v : ℝ) < 1) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂gaussianReal 0 v =
      1 / Real.sqrt (1 - 2 * c * (v : ℝ)) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    rw [integral_gaussianReal_eq_integral_smul hv]
    let b : ℝ := (1 - 2 * c * (v : ℝ)) / (2 * (v : ℝ))
    have hb_pos : 0 < b := div_pos (by linarith) (by positivity)
    have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 v x • Real.exp (c * x ^ 2)) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-b * x ^ 2) := by
      ext x
      simp only [gaussianPDFReal, smul_eq_mul, sub_zero, mul_assoc]
      congr 1
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      field_simp [ne_of_gt hv_pos]
      ring
    rw [hrew, integral_const_mul, integral_gaussian b]
    have hratio : Real.pi / b = 2 * Real.pi * (v : ℝ) / (1 - 2 * c * (v : ℝ)) := by
      dsimp [b]
      field_simp [ne_of_gt hv_pos, show 1 - 2 * c * (v : ℝ) ≠ 0 by linarith]
    rw [hratio, Real.sqrt_div (by positivity)]
    have h2piv : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
      Real.sqrt_ne_zero'.2 (by positivity)
    field_simp [h2piv]

/-- Under $\bigotimes_{j < d} \mathcal{N}(0, 1)$, for a subset $S \subseteq \mathrm{Fin}\;d$ and
signs $\tau : \mathrm{Fin}\;d \to \mathbb{R}$ with $\tau_j^2 = 1$, the signed partial sum
$z \mapsto \sum_{j \in S} \tau_j z_j$ has law `gaussianReal 0 S.card`. -/
private lemma hasLaw_signed_finset_sum_stdGaussian {d : ℕ}
    (S : Finset (Fin d)) {τ : Fin d → ℝ} (hτ : ∀ j, τ j ^ 2 = 1) :
    HasLaw (fun z : Fin d → ℝ ↦ ∑ j ∈ S, τ j * z j)
      (gaussianReal 0 (S.card : ℝ≥0)) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let μZ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hiid : iIndepFun (fun j (z : Fin d → ℝ) ↦ z j) μZ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord : ∀ j : Fin d, HasLaw (fun z : Fin d → ℝ ↦ τ j * z j) (gaussianReal 0 1) μZ := by
    intro j
    have hj : HasLaw (fun z : Fin d → ℝ ↦ z j) (gaussianReal 0 1) μZ :=
      ⟨(measurable_pi_apply j).aemeasurable, (MeasureTheory.measurePreserving_eval _ j).map_eq⟩
    refine ⟨(measurable_const.mul (measurable_pi_apply j)).aemeasurable, ?_⟩
    have hmap : μZ.map (fun z ↦ τ j * z j) = (gaussianReal 0 1).map (τ j * ·) := by
      rw [← hj.map_eq]
      exact (Measure.map_map (measurable_const_mul _) (measurable_pi_apply j)).symm
    rw [hmap, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [hτ j]
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [gaussianReal_zero_var]
  | @insert j₀ S' hj₀ ih =>
    have hsum_eq : (fun z : Fin d → ℝ ↦ ∑ j ∈ insert j₀ S', τ j * z j) =
        (fun z ↦ τ j₀ * z j₀) + (fun z ↦ ∑ j ∈ S', τ j * z j) := by
      ext z; simp [Finset.sum_insert hj₀]
    have hind_pair : IndepFun (fun z : Fin d → ℝ ↦ τ j₀ * z j₀)
        (fun z : Fin d → ℝ ↦ ∑ j ∈ S', τ j * z j) μZ := by
      have hind_scaled : iIndepFun (fun j (z : Fin d → ℝ) ↦ τ j * z j) μZ :=
        hiid.comp (fun j x ↦ τ j * x) fun _ ↦ measurable_const_mul _
      have hfn_sum : (∑ j ∈ S', fun z : Fin d → ℝ ↦ τ j * z j) =
          fun z ↦ ∑ j ∈ S', τ j * z j := by ext z; simp
      rw [← hfn_sum]
      exact (hind_scaled.indepFun_finsetSum_of_notMem
        (fun j ↦ measurable_const.mul (measurable_pi_apply j)) hj₀).symm
    rw [hsum_eq, Finset.card_insert_of_notMem hj₀]
    have hm1 : Measurable fun z : Fin d → ℝ ↦ τ j₀ * z j₀ :=
      measurable_const.mul (measurable_pi_apply j₀)
    have hm2 : Measurable fun z : Fin d → ℝ ↦ ∑ j ∈ S', τ j * z j :=
      Finset.measurable_sum S' fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    refine ⟨(hm1.add hm2).aemeasurable, ?_⟩
    apply Measure.ext_of_charFun
    ext t
    rw [congrFun (hind_pair.charFun_map_add_eq_mul hm1.aemeasurable hm2.aemeasurable) t,
      Pi.mul_apply, (hcoord j₀).map_eq, ih.map_eq, charFun_gaussianReal, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Single-block Theorem 6 chi-square integral on the rotated coordinates
$(u_+, u_-, z) \in \mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\;d \to \mathbb{R})$:
for $\rho \in [0, 1)$, $d > 0$, and $\tau, \tau' : \mathrm{Fin}\;d \to \{-1, 1\}$ agreeing on $k$
coordinates, $\int r_\tau r_{\tau'}\,d\tilde{Q}_0 = \frac{1 + \rho}{1 + (3 - 4k/d)\rho}$. -/
theorem single_block_rotated_ratio_integral {d : ℕ} (hd : 0 < d)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (τ τ' : Fin d → Bool) :
    let vPlus : ℝ≥0 := ⟨1 + ρ, by linarith⟩
    let vMinus : ℝ≥0 := ⟨1 - ρ, by linarith⟩
    let Qrot : Measure (ℝ × ℝ × (Fin d → ℝ)) :=
      (gaussianReal 0 vPlus).prod ((gaussianReal 0 vMinus).prod
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let m : (Fin d → Bool) → (Fin d → ℝ) → ℝ :=
      fun σ z ↦ Real.sqrt (ρ / (d : ℝ)) * ∑ j : Fin d, sgn (σ j) * z j
    let r : (Fin d → Bool) → ℝ × ℝ × (Fin d → ℝ) → ℝ :=
      fun σ w ↦ gaussianPDFReal (Real.sqrt 2 * m σ w.2.2) vMinus w.1 /
        gaussianPDFReal 0 vPlus w.1
    let k : ℕ := (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card
    Integrable (fun w ↦ r τ w * r τ' w) Qrot ∧
      ∫ w, r τ w * r τ' w ∂Qrot =
        (1 + ρ) / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ) := by
  intro vPlus vMinus Qrot sgn m r k
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hvPlus_coe : (vPlus : ℝ) = 1 + ρ := rfl
  have hvMinus_coe : (vMinus : ℝ) = 1 - ρ := rfl
  have hvPlus_ne : vPlus ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; change 1 + ρ = 0 at this; linarith
  have h13_pos : 0 < 1 + 3 * ρ := by linarith
  have h1m_pos : 0 < 1 - ρ := by linarith
  have h1p_pos : 0 < 1 + ρ := by linarith
  have hk_le : (k : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast ((Finset.card_le_univ
      (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j)).trans (by simp))
  have hdenom_pos : 0 < 1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ := by
    have h4 : 4 * (k : ℝ) / (d : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hd_pos]; linarith
    have : (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ ≥ -ρ := by
      nlinarith
    linarith
  have hinner_u : ∀ a b : ℝ,
      let g : ℝ → ℝ := fun u ↦
        (gaussianPDFReal (Real.sqrt 2 * a) vMinus u / gaussianPDFReal 0 vPlus u) *
          (gaussianPDFReal (Real.sqrt 2 * b) vMinus u / gaussianPDFReal 0 vPlus u)
      Integrable g (gaussianReal 0 vPlus) ∧
        ∫ u, g u ∂gaussianReal 0 vPlus =
          ((1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ))) *
            Real.exp ((a + b) ^ 2 / (2 * (1 + 3 * ρ)) - (a - b) ^ 2 / (2 * (1 - ρ))) := by
    intro a b g
    let αq : ℝ := (1 + 3 * ρ) / (2 * (1 - ρ) * (1 + ρ))
    have hαq_pos : 0 < αq := div_pos h13_pos (by positivity)
    let βq : ℝ := Real.sqrt 2 * (a + b) / (1 - ρ)
    let C₀ : ℝ := Real.sqrt (1 + ρ) / (Real.sqrt (2 * Real.pi) * (1 - ρ))
    have hpoint : ∀ u : ℝ, gaussianPDFReal 0 vPlus u * g u =
        C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ)) * Real.exp (-αq * u ^ 2 + βq * u) := by
      intro u
      have hpos_pdf : 0 < gaussianPDFReal 0 vPlus u := by
        simp only [gaussianPDFReal, hvPlus_coe]
        positivity
      dsimp only [g]
      have hcancel : gaussianPDFReal 0 vPlus u *
          ((gaussianPDFReal (Real.sqrt 2 * a) vMinus u / gaussianPDFReal 0 vPlus u) *
            (gaussianPDFReal (Real.sqrt 2 * b) vMinus u / gaussianPDFReal 0 vPlus u)) =
          gaussianPDFReal (Real.sqrt 2 * a) vMinus u *
            gaussianPDFReal (Real.sqrt 2 * b) vMinus u / gaussianPDFReal 0 vPlus u := by
        field_simp [ne_of_gt hpos_pdf]
      rw [hcancel]
      simp only [gaussianPDFReal, hvMinus_coe, hvPlus_coe, sub_zero]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2pi_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
      have hsm_pos : (0 : ℝ) < Real.sqrt (1 - ρ) := Real.sqrt_pos.2 h1m_pos
      have hsp_pos : (0 : ℝ) < Real.sqrt (1 + ρ) := Real.sqrt_pos.2 h1p_pos
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hpref : (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ))⁻¹ *
          Real.exp (-(u - Real.sqrt 2 * a) ^ 2 / (2 * (1 - ρ))) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ))⁻¹ *
            Real.exp (-(u - Real.sqrt 2 * b) ^ 2 / (2 * (1 - ρ)))) /
          ((Real.sqrt (2 * Real.pi) * Real.sqrt (1 + ρ))⁻¹ *
            Real.exp (-u ^ 2 / (2 * (1 + ρ)))) =
          C₀ * (Real.exp (-(u - Real.sqrt 2 * a) ^ 2 / (2 * (1 - ρ))) *
            Real.exp (-(u - Real.sqrt 2 * b) ^ 2 / (2 * (1 - ρ))) /
            Real.exp (-u ^ 2 / (2 * (1 + ρ)))) := by
        dsimp [C₀]
        have hsm_sq : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) = 1 - ρ :=
          Real.mul_self_sqrt (le_of_lt h1m_pos)
        field_simp [ne_of_gt h2pi_pos, ne_of_gt hsm_pos, ne_of_gt hsp_pos, ne_of_gt h1m_pos]
        nlinarith [hsm_sq]
      rw [hpref, mul_assoc]
      congr 1
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      dsimp [αq, βq]
      field_simp [ne_of_gt h1m_pos, ne_of_gt h1p_pos]
      ring_nf
      rw [hsq2]; ring
    have hint_lebesgue : Integrable (fun u ↦ gaussianPDFReal 0 vPlus u * g u) volume := by
      simp_rw [hpoint]
      have hgauss_int : Integrable (fun y : ℝ ↦ Real.exp (-αq * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq hαq_pos
      have hshift_int : Integrable (fun u : ℝ ↦
          Real.exp (βq ^ 2 / (4 * αq)) * Real.exp (-αq * (u - βq / (2 * αq)) ^ 2)) volume :=
        (hgauss_int.comp_sub_right (βq / (2 * αq))).const_mul _
      have hrew : (fun u : ℝ ↦ Real.exp (-αq * u ^ 2 + βq * u)) =
          fun u : ℝ ↦ Real.exp (βq ^ 2 / (4 * αq)) *
            Real.exp (-αq * (u - βq / (2 * αq)) ^ 2) := by
        ext u; rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt hαq_pos]; ring
      have hEq : (fun u ↦ C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ)) *
          Real.exp (-αq * u ^ 2 + βq * u)) =
          fun u ↦ (C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ))) *
            (Real.exp (βq ^ 2 / (4 * αq)) * Real.exp (-αq * (u - βq / (2 * αq)) ^ 2)) := by
        ext u; rw [congrFun hrew u]
      rw [hEq]
      exact hshift_int.const_mul _
    have hg_int : Integrable g (gaussianReal 0 vPlus) := by
      have hwd : gaussianReal 0 vPlus =
          volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vPlus u)) := by
        ext s hs
        rw [gaussianReal_apply 0 hvPlus_ne s, withDensity_apply _ hs]
        rfl
      rw [hwd]
      refine (integrable_withDensity_iff_integrable_smul'
        (by dsimp [gaussianPDFReal]; fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
      exact hint_lebesgue.congr (Eventually.of_forall fun u ↦ by
        simp [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 vPlus u)])
    refine ⟨hg_int, ?_⟩
    rw [integral_gaussianReal_eq_integral_smul hvPlus_ne]
    simp only [smul_eq_mul]
    simp_rw [hpoint]
    have hpull : (fun u ↦ C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ)) *
        Real.exp (-αq * u ^ 2 + βq * u)) =
        fun u ↦ (C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ))) *
          Real.exp (-αq * u ^ 2 + βq * u) := rfl
    rw [hpull, integral_const_mul, integral_gaussian_shift hαq_pos βq]
    have hexp_eq : Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ)) * Real.exp (βq ^ 2 / (4 * αq)) =
        Real.exp ((a + b) ^ 2 / (2 * (1 + 3 * ρ)) - (a - b) ^ 2 / (2 * (1 - ρ))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [αq, βq]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt h1m_pos, ne_of_gt h13_pos, ne_of_gt h1p_pos]
      rw [hsq2]; ring
    have hconst_eq : C₀ * Real.sqrt (Real.pi / αq) =
        (1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ)) := by
      dsimp [C₀, αq]
      have hpi_div : Real.pi / ((1 + 3 * ρ) / (2 * (1 - ρ) * (1 + ρ))) =
          (2 * Real.pi) * ((1 - ρ) * (1 + ρ)) / (1 + 3 * ρ) := by
        field_simp [ne_of_gt h13_pos]
      rw [hpi_div, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (le_of_lt h1m_pos),
        Real.sqrt_mul (le_of_lt h1m_pos)]
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
      have hsm_ne : Real.sqrt (1 - ρ) ≠ 0 := Real.sqrt_ne_zero'.2 h1m_pos
      have hsp_sq : Real.sqrt (1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt (le_of_lt h1p_pos)
      have hsm_sq : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (le_of_lt h1m_pos)
      field_simp [h2pi_ne, hsm_ne, Real.sqrt_ne_zero'.2 h13_pos, ne_of_gt h1m_pos]
      nlinarith [hsp_sq, hsm_sq, Real.mul_self_sqrt (le_of_lt h1p_pos),
        Real.mul_self_sqrt (le_of_lt h1m_pos)]
    calc (C₀ * Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ))) *
          (Real.sqrt (Real.pi / αq) * Real.exp (βq ^ 2 / (4 * αq)))
        = (C₀ * Real.sqrt (Real.pi / αq)) *
            (Real.exp (-(a ^ 2 + b ^ 2) / (1 - ρ)) * Real.exp (βq ^ 2 / (4 * αq))) := by ring
      _ = ((1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ))) *
            Real.exp ((a + b) ^ 2 / (2 * (1 + 3 * ρ)) - (a - b) ^ 2 / (2 * (1 - ρ))) := by
            rw [hconst_eq, hexp_eq]
  let μZ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let Splus : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ τ j = τ' j
  let Sminus : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ τ j ≠ τ' j
  have hSdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  have hSunion : Splus ∪ Sminus = Finset.univ := by
    ext j
    by_cases h : τ j = τ' j <;> simp [Splus, Sminus, h]
  have hcard_minus : Sminus.card = d - k := by
    have := Finset.card_union_of_disjoint hSdisj
    rw [hSunion, Finset.card_univ, Fintype.card_fin] at this
    dsimp [k, Splus] at this ⊢
    omega
  have hsgn_sq : ∀ j : Fin d, sgn (τ j) ^ 2 = 1 := by
    intro j; cases τ j <;> simp [sgn]
  have hsgn_add : ∀ z : Fin d → ℝ,
      m τ z + m τ' z = 2 * Real.sqrt (ρ / (d : ℝ)) * ∑ j ∈ Splus, sgn (τ j) * z j := by
    intro z
    dsimp only [m]
    rw [← mul_add, ← Finset.sum_add_distrib, ← hSunion,
      Finset.sum_union hSdisj]
    have h1 : ∑ j ∈ Splus, (sgn (τ j) * z j + sgn (τ' j) * z j) =
        2 * ∑ j ∈ Splus, sgn (τ j) * z j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have heq : τ j = τ' j := (Finset.mem_filter.1 hj).2
      rw [← heq]; ring
    have h2 : ∑ j ∈ Sminus, (sgn (τ j) * z j + sgn (τ' j) * z j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : τ j ≠ τ' j := (Finset.mem_filter.1 hj).2
      cases hτj : τ j <;> cases hτ'j : τ' j
      · exact False.elim (hne (hτj.trans hτ'j.symm))
      · simp [sgn]
      · simp [sgn]
      · exact False.elim (hne (hτj.trans hτ'j.symm))
    rw [h1, h2, add_zero]; ring
  have hsgn_sub : ∀ z : Fin d → ℝ,
      m τ z - m τ' z = 2 * Real.sqrt (ρ / (d : ℝ)) * ∑ j ∈ Sminus, sgn (τ j) * z j := by
    intro z
    dsimp only [m]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← hSunion,
      Finset.sum_union hSdisj]
    have h1 : ∑ j ∈ Splus, (sgn (τ j) * z j - sgn (τ' j) * z j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [(Finset.mem_filter.1 hj).2, sub_self]
    have h2 : ∑ j ∈ Sminus, (sgn (τ j) * z j - sgn (τ' j) * z j) =
        2 * ∑ j ∈ Sminus, sgn (τ j) * z j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : τ j ≠ τ' j := (Finset.mem_filter.1 hj).2
      cases hτj : τ j <;> cases hτ'j : τ' j
      · exact False.elim (hne (hτj.trans hτ'j.symm))
      · simp [sgn]; ring
      · simp [sgn]; ring
      · exact False.elim (hne (hτj.trans hτ'j.symm))
    rw [h1, h2, zero_add]; ring
  let Zplus : (Fin d → ℝ) → ℝ := fun z ↦ ∑ j ∈ Splus, sgn (τ j) * z j
  let Zminus : (Fin d → ℝ) → ℝ := fun z ↦ ∑ j ∈ Sminus, sgn (τ j) * z j
  have hLawPlus : HasLaw Zplus (gaussianReal 0 (k : ℝ≥0)) μZ :=
    hasLaw_signed_finset_sum_stdGaussian Splus hsgn_sq
  have hLawMinus : HasLaw Zminus (gaussianReal 0 ((d - k : ℕ) : ℝ≥0)) μZ := by
    rw [← hcard_minus]
    exact hasLaw_signed_finset_sum_stdGaussian Sminus hsgn_sq
  have hindZ : IndepFun Zplus Zminus μZ := by
    have hiid : iIndepFun (fun j (z : Fin d → ℝ) ↦ sgn (τ j) * z j) μZ :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp _ fun _ ↦ measurable_const_mul _
    have hset := hiid.indepFun_finset Splus Sminus hSdisj
      fun j ↦ measurable_const.mul (measurable_pi_apply j)
    let sumS : ∀ (T : Finset (Fin d)), (T → ℝ) → ℝ := fun T f ↦ ∑ x : T, f x
    have h1 : Zplus = sumS Splus ∘ fun z (x : Splus) ↦ sgn (τ x) * z x := by
      ext z; dsimp [Zplus, sumS]
      exact (Finset.sum_attach Splus (fun j ↦ sgn (τ j) * z j)).symm
    have h2 : Zminus = sumS Sminus ∘ fun z (x : Sminus) ↦ sgn (τ x) * z x := by
      ext z; dsimp [Zminus, sumS]
      exact (Finset.sum_attach Sminus (fun j ↦ sgn (τ j) * z j)).symm
    rw [h1, h2]
    exact hset.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  let cPlus : ℝ := 2 * ρ / ((d : ℝ) * (1 + 3 * ρ))
  let cMinus : ℝ := -(2 * ρ / ((d : ℝ) * (1 - ρ)))
  have hcPlus_lt : 2 * cPlus * ((k : ℝ≥0) : ℝ) < 1 := by
    dsimp [cPlus]
    rw [NNReal.coe_natCast]
    have : 4 * ρ * (k : ℝ) < (d : ℝ) * (1 + 3 * ρ) := by
      have hk' : ρ * (k : ℝ) ≤ ρ * (d : ℝ) := mul_le_mul_of_nonneg_left hk_le hρ0
      nlinarith
    rw [show 2 * (2 * ρ / ((d : ℝ) * (1 + 3 * ρ))) * (k : ℝ) =
        (4 * ρ * (k : ℝ)) / ((d : ℝ) * (1 + 3 * ρ)) by ring]
    exact (div_lt_one (mul_pos hd_pos h13_pos)).2 this
  have hcMinus_lt : 2 * cMinus * (((d - k : ℕ) : ℝ≥0) : ℝ) < 1 := by
    dsimp [cMinus]
    have : 2 * (-(2 * ρ / ((d : ℝ) * (1 - ρ)))) * (((d - k : ℕ) : ℝ≥0) : ℝ) ≤ 0 := by
      have h1 : 0 ≤ 2 * ρ / ((d : ℝ) * (1 - ρ)) := div_nonneg (by linarith) (by positivity)
      have h2 : (0 : ℝ) ≤ (((d - k : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    linarith
  have hexp_z_eq : ∀ z : Fin d → ℝ,
      Real.exp ((m τ z + m τ' z) ^ 2 / (2 * (1 + 3 * ρ)) -
        (m τ z - m τ' z) ^ 2 / (2 * (1 - ρ))) =
        Real.exp (cPlus * Zplus z ^ 2) * Real.exp (cMinus * Zminus z ^ 2) := by
    intro z
    rw [← Real.exp_add, hsgn_add z, hsgn_sub z]
    congr 1
    dsimp [cPlus, cMinus, Zplus, Zminus]
    have hmul_sq : ∀ s : ℝ, (2 * Real.sqrt (ρ / (d : ℝ)) * s) ^ 2 = 4 * (ρ / (d : ℝ)) * s ^ 2 :=
      fun s ↦ by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hρ0 (le_of_lt hd_pos))]
        ring
    rw [hmul_sq, hmul_sq]
    field_simp [ne_of_gt h13_pos, ne_of_gt h1m_pos, ne_of_gt hd_pos]
    ring
  let fExpPlus : ℝ → ℝ := fun x ↦ Real.exp (cPlus * x ^ 2)
  let fExpMinus : ℝ → ℝ := fun x ↦ Real.exp (cMinus * x ^ 2)
  have hfExpPlus : Measurable fExpPlus :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))
  have hfExpMinus : Measurable fExpMinus :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))
  have hZm_meas : Measurable Zminus :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hint_Zplus : Integrable (fun z ↦ Real.exp (cPlus * Zplus z ^ 2)) μZ := by
    have h1d : Integrable fExpPlus (gaussianReal 0 (k : ℝ≥0)) := by
      by_cases hk0 : k = 0
      · rw [hk0, Nat.cast_zero, gaussianReal_zero_var]
        exact integrable_dirac (by simp [fExpPlus])
      · have hne : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk0
        have hb : 0 < (1 - 2 * cPlus * ((k : ℝ≥0) : ℝ)) / (2 * ((k : ℝ≥0) : ℝ)) :=
          div_pos (by linarith) (by positivity)
        have hleb : Integrable (fun x : ℝ ↦
            gaussianPDFReal 0 (k : ℝ≥0) x * fExpPlus x) volume := by
          have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 (k : ℝ≥0) x * fExpPlus x) =
              fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * ((k : ℝ≥0) : ℝ)))⁻¹ *
                Real.exp (-((1 - 2 * cPlus * ((k : ℝ≥0) : ℝ)) /
                  (2 * ((k : ℝ≥0) : ℝ))) * x ^ 2) := by
            ext x
            simp only [fExpPlus, gaussianPDFReal, sub_zero, mul_assoc]
            congr 1
            rw [← Real.exp_add]; congr 1
            have hkpos : (0 : ℝ) < ((k : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne)
            field_simp [ne_of_gt hkpos]; ring
          rw [hrew]
          exact (integrable_exp_neg_mul_sq hb).const_mul _
        have hwd : gaussianReal 0 (k : ℝ≥0) =
            volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 (k : ℝ≥0) u)) := by
          ext s hs; rw [gaussianReal_apply 0 hne s, withDensity_apply _ hs]; rfl
        rw [hwd]
        refine (integrable_withDensity_iff_integrable_smul'
          (by dsimp [gaussianPDFReal]; fun_prop)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
        exact hleb.congr (Eventually.of_forall fun u ↦ by
          simp [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 _ u)])
    rw [← hLawPlus.map_eq] at h1d
    exact (integrable_map_measure hfExpPlus.aestronglyMeasurable hLawPlus.aemeasurable).1 h1d
  have hint_Zminus : Integrable (fun z ↦ Real.exp (cMinus * Zminus z ^ 2)) μZ := by
    refine Integrable.of_bound (hfExpMinus.comp hZm_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : cMinus ≤ 0 := by
      dsimp [cMinus]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ0)
        (mul_pos hd_pos h1m_pos).le]
    exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
  have hind_exp : IndepFun (fun z ↦ Real.exp (cPlus * Zplus z ^ 2))
      (fun z ↦ Real.exp (cMinus * Zminus z ^ 2)) μZ :=
    hindZ.comp hfExpPlus hfExpMinus
  have hint_Zprod : Integrable
      (fun z ↦ Real.exp ((m τ z + m τ' z) ^ 2 / (2 * (1 + 3 * ρ)) -
        (m τ z - m τ' z) ^ 2 / (2 * (1 - ρ)))) μZ := by
    simp_rw [hexp_z_eq]
    exact hind_exp.integrable_mul hint_Zplus hint_Zminus
  have hr_nonneg : ∀ w, 0 ≤ r τ w * r τ' w := fun _ ↦
    mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
  have hr_meas : Measurable fun w ↦ r τ w * r τ' w := by
    dsimp [r, m, gaussianPDFReal]
    fun_prop
  have hlintegral : ∫⁻ w, ENNReal.ofReal (r τ w * r τ' w) ∂Qrot =
      ENNReal.ofReal ((1 + ρ) / (1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ)) := by
    dsimp only [Qrot]
    rw [MeasureTheory.lintegral_prod_symm _ hr_meas.ennreal_ofReal.aemeasurable]
    have hinner_enn : ∀ p : ℝ × (Fin d → ℝ),
        ∫⁻ u, ENNReal.ofReal (r τ (u, p) * r τ' (u, p)) ∂gaussianReal 0 vPlus =
          ENNReal.ofReal (((1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ))) *
            Real.exp ((m τ p.2 + m τ' p.2) ^ 2 / (2 * (1 + 3 * ρ)) -
              (m τ p.2 - m τ' p.2) ^ 2 / (2 * (1 - ρ)))) := by
      intro p
      have h1 := hinner_u (m τ p.2) (m τ' p.2)
      rw [← ofReal_integral_eq_lintegral_ofReal h1.1
        (Eventually.of_forall fun u ↦ hr_nonneg (u, p)), h1.2]
    simp_rw [hinner_enn]
    rw [MeasureTheory.lintegral_prod _ (by dsimp [m]; fun_prop)]
    simp only [MeasureTheory.lintegral_const, measure_univ, mul_one]
    have hZ_nonneg : ∀ z : Fin d → ℝ,
        0 ≤ ((1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ))) *
          Real.exp ((m τ z + m τ' z) ^ 2 / (2 * (1 + 3 * ρ)) -
            (m τ z - m τ' z) ^ 2 / (2 * (1 - ρ))) := fun _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_Zprod.const_mul _)
      (Eventually.of_forall hZ_nonneg)]
    congr 1
    rw [integral_const_mul]
    simp_rw [hexp_z_eq]
    rw [hind_exp.integral_fun_mul_eq_mul_integral
      hint_Zplus.aestronglyMeasurable hint_Zminus.aestronglyMeasurable]
    have hIplus : ∫ z, Real.exp (cPlus * Zplus z ^ 2) ∂μZ =
        1 / Real.sqrt (1 - 2 * cPlus * ((k : ℝ≥0) : ℝ)) := by
      change ∫ z, fExpPlus (Zplus z) ∂μZ = _
      rw [← integral_map hLawPlus.aemeasurable hfExpPlus.aestronglyMeasurable, hLawPlus.map_eq,
        integral_exp_sq_gaussianReal (k : ℝ≥0) hcPlus_lt]
    have hIminus : ∫ z, Real.exp (cMinus * Zminus z ^ 2) ∂μZ =
        1 / Real.sqrt (1 - 2 * cMinus * (((d - k : ℕ) : ℝ≥0) : ℝ)) := by
      change ∫ z, fExpMinus (Zminus z) ∂μZ = _
      rw [← integral_map hLawMinus.aemeasurable hfExpMinus.aestronglyMeasurable, hLawMinus.map_eq,
        integral_exp_sq_gaussianReal ((d - k : ℕ) : ℝ≥0) hcMinus_lt]
    rw [hIplus, hIminus]
    have hdk_cast : (((d - k : ℕ) : ℝ≥0) : ℝ) = (d : ℝ) - (k : ℝ) := by
      rw [NNReal.coe_natCast, Nat.cast_sub (by exact_mod_cast hk_le)]
    rw [NNReal.coe_natCast, hdk_cast]
    let D_val : ℝ := 1 + (3 - 4 * (k : ℝ) / (d : ℝ)) * ρ
    have eq1 : 1 - 2 * cPlus * (k : ℝ) = D_val / (1 + 3 * ρ) := by
      dsimp [cPlus, D_val]; field_simp [ne_of_gt hd_pos, ne_of_gt h13_pos]; ring
    have eq2 : 1 - 2 * cMinus * ((d : ℝ) - (k : ℝ)) = D_val / (1 - ρ) := by
      dsimp [cMinus, D_val]; field_simp [ne_of_gt hd_pos, ne_of_gt h1m_pos]; ring
    change ((1 + ρ) / Real.sqrt ((1 - ρ) * (1 + 3 * ρ))) *
        ((1 / Real.sqrt (1 - 2 * cPlus * (k : ℝ))) *
          (1 / Real.sqrt (1 - 2 * cMinus * ((d : ℝ) - (k : ℝ))))) =
      (1 + ρ) / D_val
    rw [eq1, eq2, Real.sqrt_div (le_of_lt hdenom_pos), Real.sqrt_div (le_of_lt hdenom_pos),
      Real.sqrt_mul (le_of_lt h1m_pos)]
    have hs1 : Real.sqrt (1 - ρ) ≠ 0 := Real.sqrt_ne_zero'.2 h1m_pos
    have hs2 : Real.sqrt (1 + 3 * ρ) ≠ 0 := Real.sqrt_ne_zero'.2 h13_pos
    have hsD : Real.sqrt D_val ≠ 0 := Real.sqrt_ne_zero'.2 hdenom_pos
    calc ((1 + ρ) / (Real.sqrt (1 - ρ) * Real.sqrt (1 + 3 * ρ))) *
          ((1 / (Real.sqrt D_val / Real.sqrt (1 + 3 * ρ))) *
            (1 / (Real.sqrt D_val / Real.sqrt (1 - ρ))))
        = (1 + ρ) / (Real.sqrt D_val * Real.sqrt D_val) := by
            generalize Real.sqrt D_val = sD at hsD ⊢
            field_simp [hs1, hs2, hsD]
      _ = (1 + ρ) / D_val := by
            rw [Real.mul_self_sqrt (le_of_lt hdenom_pos)]
  have hint_Qrot : Integrable (fun w ↦ r τ w * r τ' w) Qrot := by
    refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : ∀ w, ‖r τ w * r τ' w‖ₑ = ENNReal.ofReal (r τ w * r τ' w) := fun w ↦
      Real.eNorm_eq_ofReal (hr_nonneg w)
    simp_rw [henorm]
    rw [hlintegral]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_Qrot, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hr_nonneg)
    hr_meas.aestronglyMeasurable, hlintegral,
    ENNReal.toReal_ofReal (div_nonneg (le_of_lt h1p_pos) (le_of_lt hdenom_pos))]

/-- Combinatorial Hamming-agreement sum over hypercube pairs:
$\sum_{\tau, \tau' \in \mathrm{Bool}^d} F(|\{j : \tau_j = \tau'_j\}|) =
2^d \sum_{k=0}^d \binom{d}{k} F(k)$. -/
theorem sum_hypercube_pairs_hamming (d : ℕ) (F : ℕ → ℝ) :
    (∑ τ : Fin d → Bool, ∑ τ' : Fin d → Bool,
      F (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card) =
      (2 : ℝ) ^ d * ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * F k := by
  have hinner : ∀ τ : Fin d → Bool,
      (∑ τ' : Fin d → Bool, F (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card) =
        ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * F k := by
    intro τ
    let ev : (Fin d → Bool) ≃ Finset (Fin d) :=
      { toFun := fun τ' ↦ Finset.univ.filter fun j ↦ τ j = τ' j
        invFun := fun S j ↦ if j ∈ S then τ j else !τ j
        left_inv := fun τ' ↦ by
          ext j
          by_cases h : τ j = τ' j
          · simp [h]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
            cases h1 : τ j <;> cases h2 : τ' j <;> simp_all
        right_inv := fun S ↦ by
          ext j
          by_cases hj : j ∈ S <;> simp [hj] }
    rw [Fintype.sum_equiv ev
      (fun τ' ↦ F (Finset.univ.filter fun j : Fin d ↦ τ j = τ' j).card)
      (fun S : Finset (Fin d) ↦ F S.card) (fun _ ↦ rfl)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.range (d + 1))
      (fun S _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (S.card_le_univ.trans (by simp))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (Finset.univ.filter fun S : Finset (Fin d) ↦ S.card = k) =
        (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.1 hS).2]),
      Finset.sum_const, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const]
  simp [nsmul_eq_mul]

/-- Binomial Chebyshev limit: for fixed $n \in \mathbb{N}$ and $\rho \in [0, 1)$,
`simpleGaussianChiSqPlusOne n d ρ` converges to $1$ as $d \to \infty$
(`article.tex:1609, 1795–1803`). -/
theorem tendsto_simpleGaussianChiSqPlusOne_one (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun d : ℕ ↦ simpleGaussianChiSqPlusOne n d ρ) atTop (𝓝 1) := by
  have hsum0 : ∀ d : ℕ, ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) = (2 : ℝ) ^ d := by
    intro d; exact_mod_cast Nat.sum_range_choose d
  have hsum1 : ∀ d : ℕ,
      ∑ k ∈ Finset.range (d + 1), (k : ℝ) * (Nat.choose d k : ℝ) =
        (d : ℝ) * (2 : ℝ) ^ d / 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d _ =>
      have hk : ∀ k ∈ Finset.range (d + 2),
          (k : ℝ) * (Nat.choose (d + 1) k : ℝ) =
            if k = 0 then 0 else ((d + 1 : ℕ) : ℝ) * (Nat.choose d (k - 1) : ℝ) := by
        intro k _
        rcases k with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hnat : (k + 1) * Nat.choose (d + 1) (k + 1) = (d + 1) * Nat.choose d k :=
            (mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq d k).symm
          exact_mod_cast hnat
      rw [Finset.sum_congr rfl hk, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Finset.mul_sum,
        hsum0 d, pow_succ]
      push_cast; ring
  have hsum2 : ∀ d : ℕ,
      ∑ k ∈ Finset.range (d + 1), ((2 * (k : ℝ) - (d : ℝ)) ^ 2) * (Nat.choose d k : ℝ) =
        (d : ℝ) * (2 : ℝ) ^ d := by
    intro d
    have hfall2 : ∑ k ∈ Finset.range (d + 1),
        ((k : ℝ) * ((k : ℝ) - 1)) * (Nat.choose d k : ℝ) =
        (d : ℝ) * ((d : ℝ) - 1) * (2 : ℝ) ^ d / 4 := by
      rcases d with _ | _ | d
      · simp
      · simp [Finset.sum_range_succ]
      · have hk2 : ∀ k : ℕ,
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (Nat.choose (d + 2) (k + 2) : ℝ) =
              ((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (Nat.choose d k : ℝ) := by
          intro k
          have h1 : (k + 2) * Nat.choose (d + 2) (k + 2) = (d + 2) * Nat.choose (d + 1) (k + 1) :=
            (mul_comm (k + 1 + 1) _).trans (Nat.add_one_mul_choose_eq (d + 1) (k + 1)).symm
          have h2 : (k + 1) * Nat.choose (d + 1) (k + 1) = (d + 1) * Nat.choose d k :=
            (mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq d k).symm
          have h3 : (k + 2) * (k + 1) * Nat.choose (d + 2) (k + 2) =
              (d + 2) * (d + 1) * Nat.choose d k := by
            calc (k + 2) * (k + 1) * Nat.choose (d + 2) (k + 2)
                = (k + 1) * ((k + 2) * Nat.choose (d + 2) (k + 2)) := by ring
              _ = (k + 1) * ((d + 2) * Nat.choose (d + 1) (k + 1)) := by rw [h1]
              _ = (d + 2) * ((k + 1) * Nat.choose (d + 1) (k + 1)) := by ring
              _ = (d + 2) * ((d + 1) * Nat.choose d k) := by rw [h2]
              _ = (d + 2) * (d + 1) * Nat.choose d k := by ring
          have h3r : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (Nat.choose (d + 2) (k + 2) : ℝ) =
              ((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (Nat.choose d k : ℝ) := by
            exact_mod_cast h3
          have hsub : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rwa [hsub]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero_terms : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * (Nat.choose (d + 2) 0 : ℝ) = 0 ∧
            ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * (Nat.choose (d + 2) 1 : ℝ) = 0 := by norm_num
        rw [hzero_terms.1, hzero_terms.2, add_zero, add_zero]
        simp_rw [show ∀ k : ℕ, (k + 1 + 1 : ℕ) = k + 2 from fun _ ↦ rfl, hk2, ← Finset.mul_sum,
          hsum0 d]
        push_cast [pow_succ]; ring
    have hpoly : ∀ k : ℕ,
        ((2 * (k : ℝ) - (d : ℝ)) ^ 2) * (Nat.choose d k : ℝ) =
          4 * (((k : ℝ) * ((k : ℝ) - 1)) * (Nat.choose d k : ℝ)) +
            (4 - 4 * (d : ℝ)) * ((k : ℝ) * (Nat.choose d k : ℝ)) +
            (d : ℝ) ^ 2 * (Nat.choose d k : ℝ) := fun _ ↦ by ring
    simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, hfall2, hsum1 d, hsum0 d]
    ring
  let g : ℝ → ℝ := fun t ↦ ((1 + ρ) / (1 + (3 - 4 * t) * ρ)) ^ n
  have hg_half : g (1 / 2) = 1 := by
    dsimp [g]
    have : 1 + (3 - 4 * (1 / 2 : ℝ)) * ρ = 1 + ρ := by ring
    rw [this, div_self (by linarith), one_pow]
  have hg_cont : ContinuousAt g (1 / 2) := by
    dsimp [g]
    have hden_ne : 1 + (3 - 4 * (1 / 2 : ℝ)) * ρ ≠ 0 := by linarith
    exact ((continuousAt_const.div
      (continuousAt_const.add ((continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).mul continuousAt_const)) hden_ne).pow n)
  let M : ℝ := ((1 + ρ) / (1 - ρ)) ^ n
  have hg_bdd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g t - 1| ≤ M + 1 := by
    intro t _ ht1
    have hden : 1 - ρ ≤ 1 + (3 - 4 * t) * ρ := by nlinarith
    have hden_pos : 0 < 1 + (3 - 4 * t) * ρ := by linarith
    have hg0 : 0 ≤ g t := pow_nonneg (div_nonneg (by linarith) (le_of_lt hden_pos)) n
    have hgle : g t ≤ M := by
      dsimp [g, M]
      refine pow_le_pow_left₀ (div_nonneg (by linarith) (le_of_lt hden_pos)) ?_ n
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) hden
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.continuousAt_iff] at hg_cont
  rcases hg_cont (ε / 2) (by positivity) with ⟨η, hη, hη_close⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + 1) / (2 * η ^ 2 * ε) + 1)
  refine ⟨max N 1, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right N 1) hd
  have hdN : N ≤ d := le_trans (le_max_left N 1) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hdiff_eq : simpleGaussianChiSqPlusOne n d ρ - 1 =
      ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range (d + 1),
        (Nat.choose d k : ℝ) * (g ((k : ℝ) / (d : ℝ)) - 1) := by
    have h1 : (1 : ℝ) = ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) := by
      rw [hsum0 d, inv_mul_cancel₀ (ne_of_gt h2d_pos)]
    have hrew : simpleGaussianChiSqPlusOne n d ρ =
        ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) * g ((k : ℝ) / (d : ℝ)) := by
      unfold simpleGaussianChiSqPlusOne
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      rw [div_pow, show 4 * ((k : ℝ) / (d : ℝ)) = 4 * (k : ℝ) / (d : ℝ) by ring]
      field_simp [ne_of_gt h2d_pos]
    calc simpleGaussianChiSqPlusOne n d ρ - 1
        = ((2 : ℝ) ^ d)⁻¹ *
            (∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * g ((k : ℝ) / (d : ℝ))) -
          ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) := by
          rw [hrew, ← h1]
      _ = ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range (d + 1),
            (Nat.choose d k : ℝ) * (g ((k : ℝ) / (d : ℝ)) - 1) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 h2d_pos)]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      |(Nat.choose d k : ℝ) * (g ((k : ℝ) / (d : ℝ)) - 1)| ≤
        (Nat.choose d k : ℝ) *
          (ε / 2 + ((M + 1) / η ^ 2) * ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2))) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hchoose_nonneg : (0 : ℝ) ≤ (Nat.choose d k : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hchoose_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hchoose_nonneg
    by_cases hclose : |(k : ℝ) / (d : ℝ) - 1 / 2| < η
    · have hlt : |g ((k : ℝ) / (d : ℝ)) - 1| < ε / 2 := by
        have hd1 : dist ((k : ℝ) / (d : ℝ)) (1 / 2) < η := by rwa [Real.dist_eq]
        have hd2 := hη_close hd1
        rwa [Real.dist_eq, hg_half] at hd2
      have hextra : 0 ≤ ((M + 1) / η ^ 2) *
          ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2)) := by
        have hM0 : 0 ≤ M := pow_nonneg (div_nonneg (by linarith) (by linarith)) n
        positivity
      linarith
    · push Not at hclose
      have hsq_ge : η ^ 2 ≤ (2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2) := by
        have h1 : ((k : ℝ) / (d : ℝ) - 1 / 2) ^ 2 =
            (2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2) := by
          field_simp [ne_of_gt hd_pos]; ring
        rw [← h1, ← sq_abs ((k : ℝ) / (d : ℝ) - 1 / 2)]
        exact pow_le_pow_left₀ (le_of_lt hη) hclose 2
      have hgb := hg_bdd ((k : ℝ) / (d : ℝ)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hd_pos))
        ((div_le_one hd_pos).2 hk_le)
      have hM0 : 0 ≤ M + 1 := by
        have : 0 ≤ M := pow_nonneg (div_nonneg (by linarith) (by linarith)) n
        linarith
      have htail : M + 1 ≤ ((M + 1) / η ^ 2) *
          ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2)) := by
        calc M + 1
            = ((M + 1) / η ^ 2) * η ^ 2 := by field_simp [ne_of_gt hη]
          _ ≤ ((M + 1) / η ^ 2) *
              ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_ge (div_nonneg hM0 (sq_nonneg η))
      linarith
  calc ((2 : ℝ) ^ d)⁻¹ *
        |∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * (g ((k : ℝ) / (d : ℝ)) - 1)|
      ≤ ((2 : ℝ) ^ d)⁻¹ *
        ∑ k ∈ Finset.range (d + 1),
          |(Nat.choose d k : ℝ) * (g ((k : ℝ) / (d : ℝ)) - 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.2 (le_of_lt h2d_pos))
    _ ≤ ((2 : ℝ) ^ d)⁻¹ *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℝ) *
            (ε / 2 + ((M + 1) / η ^ 2) *
              ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 (le_of_lt h2d_pos))
    _ = ε / 2 + (M + 1) / (4 * η ^ 2 * (d : ℝ)) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum0 d]
          have h2sum : (∑ k ∈ Finset.range (d + 1),
              (Nat.choose d k : ℝ) *
                (((M + 1) / η ^ 2) *
                  ((2 * (k : ℝ) - (d : ℝ)) ^ 2 / (4 * (d : ℝ) ^ 2)))) =
              (((M + 1) / η ^ 2) / (4 * (d : ℝ) ^ 2)) *
                ∑ k ∈ Finset.range (d + 1),
                  ((2 * (k : ℝ) - (d : ℝ)) ^ 2) * (Nat.choose d k : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h2sum, hsum2 d]
          field_simp [ne_of_gt h2d_pos, ne_of_gt hd_pos, ne_of_gt hη]
    _ < ε := by
          have hd_gt : (M + 1) / (2 * η ^ 2 * ε) < (d : ℝ) := by
            have hN' : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdN
            linarith
          have hquarter : (M + 1) / (4 * η ^ 2 * (d : ℝ)) < ε / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : M + 1 < (d : ℝ) * (2 * η ^ 2 * ε) :=
              (div_lt_iff₀ (by positivity)).1 hd_gt
            linarith
          linarith

end Papers.arxiv_2101_07108
