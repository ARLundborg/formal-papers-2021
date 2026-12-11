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

public import Papers.arxiv_2101_07108.MultivariateGaussianSetup

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Rademacher-Planted Gaussian Null Constructions for Theorem 7

Block-coordinate decomposition and Rademacher-planted non-singular Gaussian null constructions
supporting the proof of **Theorem 7** (`article.tex:1809–1872`) in Appendix A.1 of Lundborg,
Shah, and Peters (2021/2022) (`arXiv:2101.07108v3`).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal Topology Matrix ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## Coordinate Decomposition Carriers for Theorem 7 -/

/-- Measurable equivalence between `EuclideanSpace ℝ ι` and `ι → ℝ` on a finite index type. -/
def equivEuclideanPi (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) where
  toFun := WithLp.ofLp; invFun := WithLp.toLp 2; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := (PiLp.continuous_ofLp 2 _).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 _).measurable

@[simp] theorem equivEuclideanPi_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    equivEuclideanPi ι x = WithLp.ofLp x := by rfl
@[simp] theorem equivEuclideanPi_symm_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (equivEuclideanPi ι).symm x = WithLp.toLp 2 x := by rfl

/-- Block-to-$Z$ coordinate map $(i, j) \mapsto i \cdot \lfloor d_Z / r \rfloor + j$. -/
def thm7ZCoord (dX dY dZ : ℕ)
    (i : Fin (min dX dY)) (j : Fin (dZ / min dX dY)) : Fin dZ :=
  ⟨i.1 * (dZ / min dX dY) + j.1, by
    have hrd : min dX dY * (dZ / min dX dY) ≤ dZ := Nat.mul_div_le dZ (min dX dY)
    have h1 : (i.1 + 1) * (dZ / min dX dY) ≤ min dX dY * (dZ / min dX dY) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.2)
    have h2 : i.1 * (dZ / min dX dY) + j.1 < (i.1 + 1) * (dZ / min dX dY) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.2 _
    exact lt_of_lt_of_le h2 (le_trans h1 hrd)⟩

@[simp] theorem thm7ZCoord_coe (dX dY dZ : ℕ)
    (i : Fin (min dX dY)) (j : Fin (dZ / min dX dY)) :
    (thm7ZCoord dX dY dZ i j).1 = i.1 * (dZ / min dX dY) + j.1 := by rfl

/-- Embedding of the $r = \min(d_X, d_Y)$ active $(2 + d)$-blocks into `MVJointIdx dX dY dZ`. -/
def thm7BlockEmbed (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :
    (Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) ↪ MVJointIdx dX dY dZ where
  toFun
    | (i, Sum.inl a) =>
        if a = 0 then Sum.inl (Sum.inl ⟨i.1, (Nat.lt_min.1 i.2).1⟩)
        else Sum.inl (Sum.inr ⟨i.1, (Nat.lt_min.1 i.2).2⟩)
    | (i, Sum.inr j) => Sum.inr (thm7ZCoord dX dY dZ i j)
  inj' := by
    have hd : 0 < dZ / min dX dY := Nat.div_pos hrZ hr
    rintro ⟨i₁, a₁ | j₁⟩ ⟨i₂, a₂ | j₂⟩
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [Fin.ext_iff]
    · fin_cases a₁ <;> simp
    · fin_cases a₂ <;> simp
    · simp only [Sum.inr.injEq, Fin.ext_iff, thm7ZCoord_coe]
      intro h
      have hdiv1 : (i₁.1 * (dZ / min dX dY) + j₁.1) / (dZ / min dX dY) = i₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j₁.2, add_zero]
      have hdiv2 : (i₂.1 * (dZ / min dX dY) + j₂.1) / (dZ / min dX dY) = i₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j₂.2, add_zero]
      have hi : i₁ = i₂ := Fin.ext (by rw [← hdiv1, h, hdiv2])
      subst hi
      have hj : j₁ = j₂ := Fin.ext (Nat.add_left_cancel h)
      rw [hj]

@[simp] theorem thm7BlockEmbed_inl (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (i : Fin (min dX dY)) (a : Fin 2) :
    thm7BlockEmbed dX dY dZ hr hrZ (i, Sum.inl a) =
      if a = 0 then Sum.inl (Sum.inl ⟨i.1, (Nat.lt_min.1 i.2).1⟩)
      else Sum.inl (Sum.inr ⟨i.1, (Nat.lt_min.1 i.2).2⟩) := by rfl

@[simp] theorem thm7BlockEmbed_inr (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (i : Fin (min dX dY)) (j : Fin (dZ / min dX dY)) :
    thm7BlockEmbed dX dY dZ hr hrZ (i, Sum.inr j) = Sum.inr (thm7ZCoord dX dY dZ i j) := by rfl

/-- Residual coordinates outside the $r$ active $(2 + d)$-blocks. -/
def thm7RemSet (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :
    Finset (MVJointIdx dX dY dZ) :=
  Finset.univ \ Finset.univ.map (thm7BlockEmbed dX dY dZ hr hrZ)

/-- Subtype of residual coordinates outside the $r$ active blocks. -/
abbrev Thm7RemIdx (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :=
  {s : MVJointIdx dX dY dZ // s ∈ thm7RemSet dX dY dZ hr hrZ}

/-- Combined rotated coordinate index type. -/
abbrev Thm7RotIdx (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :=
  (Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) ⊕ Thm7RemIdx dX dY dZ hr hrZ

/-- Bijection between `Thm7RotIdx` and `MVJointIdx`. -/
noncomputable def thm7IdxEquiv (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) :
    Thm7RotIdx dX dY dZ hr hrZ ≃ MVJointIdx dX dY dZ := by
  let emb := thm7BlockEmbed dX dY dZ hr hrZ
  have hmem_iff : ∀ s : MVJointIdx dX dY dZ,
      s ∈ Finset.univ.map emb ↔ ∃ b, emb b = s := by
    intro s; simp
  exact
    { toFun := Sum.elim emb Subtype.val
      invFun := fun s ↦
        if hs : s ∈ Finset.univ.map emb then
          Sum.inl (Classical.choose ((hmem_iff s).1 hs))
        else
          Sum.inr ⟨s, Finset.mem_sdiff.2 ⟨Finset.mem_univ s, hs⟩⟩
      left_inv := fun u ↦ by
        rcases u with b | ⟨s, hs⟩
        · have hmem : emb b ∈ Finset.univ.map emb :=
            Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte, Sum.inl.injEq]
          exact emb.injective (Classical.choose_spec ((hmem_iff (emb b)).1 hmem))
        · have hnot : s ∉ Finset.univ.map emb := (Finset.mem_sdiff.1 hs).2
          simp [hnot]
      right_inv := fun s ↦ by
        by_cases hs : s ∈ Finset.univ.map emb
        · simp only [hs, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec ((hmem_iff s).1 hs)
        · simp [hs] }

@[simp] theorem thm7IdxEquiv_inl (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    (b : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) :
    thm7IdxEquiv dX dY dZ hr hrZ (Sum.inl b) = thm7BlockEmbed dX dY dZ hr hrZ b := by rfl

@[simp] theorem thm7IdxEquiv_inr (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    (rem : Thm7RemIdx dX dY dZ hr hrZ) :
    thm7IdxEquiv dX dY dZ hr hrZ (Sum.inr rem) = rem.1 := by rfl

/-- Rotated single-observation product carrier for Theorem 7. -/
abbrev Thm7RotSpace (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :=
  (Fin (min dX dY) → ℝ × ℝ × (Fin (dZ / min dX dY) → ℝ)) × (Thm7RemIdx dX dY dZ hr hrZ → ℝ)

private noncomputable def thm7BlockFlatEquiv (d : ℕ) :
    (ℝ × ℝ × (Fin d → ℝ)) ≃ᵐ (Fin 2 ⊕ Fin d → ℝ) :=
  (blockRotEquiv d).trans
    ((equivSimpleObs d).symm.toHomeomorph.toMeasurableEquiv.trans
      (equivEuclideanPi (Fin 2 ⊕ Fin d)))

private noncomputable def thm7RotFlatEquiv (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) :
    Thm7RotSpace dX dY dZ hr hrZ ≃ᵐ (Thm7RotIdx dX dY dZ hr hrZ → ℝ) :=
  (((MeasurableEquiv.piCongrRight fun _ : Fin (min dX dY) ↦
      thm7BlockFlatEquiv (dZ / min dX dY)).trans
    (MeasurableEquiv.curry (Fin (min dX dY)) (Fin 2 ⊕ Fin (dZ / min dX dY)) ℝ).symm).prodCongr
    (MeasurableEquiv.refl (Thm7RemIdx dX dY dZ hr hrZ → ℝ))).trans
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ ℝ)).symm

@[simp] private theorem thm7BlockFlatEquiv_inl_zero (d : ℕ) (v : ℝ × ℝ × (Fin d → ℝ)) :
    thm7BlockFlatEquiv d v (Sum.inl 0) = (v.1 + v.2.1) / Real.sqrt 2 := by
  simp [thm7BlockFlatEquiv, equivSimpleObs_symm_apply]
@[simp] private theorem thm7BlockFlatEquiv_inl_one (d : ℕ) (v : ℝ × ℝ × (Fin d → ℝ)) :
    thm7BlockFlatEquiv d v (Sum.inl 1) = (v.1 - v.2.1) / Real.sqrt 2 := by
  simp [thm7BlockFlatEquiv, equivSimpleObs_symm_apply]
@[simp] private theorem thm7BlockFlatEquiv_inr (d : ℕ) (v : ℝ × ℝ × (Fin d → ℝ)) (j : Fin d) :
    thm7BlockFlatEquiv d v (Sum.inr j) = v.2.2 j := by
  simp [thm7BlockFlatEquiv, equivSimpleObs_symm_apply]
@[simp] private theorem thm7RotFlatEquiv_inl (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (w : Thm7RotSpace dX dY dZ hr hrZ)
    (b : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) :
    thm7RotFlatEquiv dX dY dZ hr hrZ w (Sum.inl b) =
      thm7BlockFlatEquiv (dZ / min dX dY) (w.1 b.1) b.2 := by rfl
@[simp] private theorem thm7RotFlatEquiv_inr (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (w : Thm7RotSpace dX dY dZ hr hrZ)
    (rem : Thm7RemIdx dX dY dZ hr hrZ) :
    thm7RotFlatEquiv dX dY dZ hr hrZ w (Sum.inr rem) = w.2 rem := by rfl

/-- Measurable equivalence mapping rotated block-plus-remainder coordinates to `MVObs dX dY dZ`. -/
noncomputable def thm7ObsEquiv (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) :
    Thm7RotSpace dX dY dZ hr hrZ ≃ᵐ MVObs dX dY dZ :=
  (thm7RotFlatEquiv dX dY dZ hr hrZ).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ)
        (thm7IdxEquiv dX dY dZ hr hrZ)).trans
      ((equivEuclideanPi (MVJointIdx dX dY dZ)).symm.trans
        (equivMVObs dX dY dZ).toHomeomorph.toMeasurableEquiv))

/-- Standard Gaussian product law on the residual coordinates. -/
noncomputable def thm7RemLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) : Measure (Thm7RemIdx dX dY dZ hr hrZ → ℝ) :=
  Measure.pi fun _ : Thm7RemIdx dX dY dZ hr hrZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
instance (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) :
    IsProbabilityMeasure (thm7RemLaw dX dY dZ hr hrZ) := by unfold thm7RemLaw; infer_instance

/-- Product law of the $r$ rotated single-block alternatives. -/
noncomputable def thm7RotBlocksLaw (dX dY dZ : ℕ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    Measure (Fin (min dX dY) → ℝ × ℝ × (Fin (dZ / min dX dY) → ℝ)) :=
  Measure.pi fun i : Fin (min dX dY) ↦ blockRotLaw (dZ / min dX dY) (ρ i) (hρ0 i) (hρ1 i)
theorem thm7RotBlocksLaw_eq (dX dY dZ : ℕ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    thm7RotBlocksLaw dX dY dZ hρ0 hρ1 =
      Measure.pi fun i ↦ blockRotLaw (dZ / min dX dY) (ρ i) (hρ0 i) (hρ1 i) := by rfl
instance (dX dY dZ : ℕ) {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    IsProbabilityMeasure (thm7RotBlocksLaw dX dY dZ hρ0 hρ1) := by
  unfold thm7RotBlocksLaw; infer_instance

/-- Rotated single-sample alternative law on `Thm7RotSpace`. -/
noncomputable def thm7RotAltLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    Measure (Thm7RotSpace dX dY dZ hr hrZ) :=
  (thm7RotBlocksLaw dX dY dZ hρ0 hρ1).prod (thm7RemLaw dX dY dZ hr hrZ)
theorem thm7RotAltLaw_eq (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1 =
      (thm7RotBlocksLaw dX dY dZ hρ0 hρ1).prod (thm7RemLaw dX dY dZ hr hrZ) := by rfl
instance (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    IsProbabilityMeasure (thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1) := by
  unfold thm7RotAltLaw; infer_instance

private noncomputable def thm7GenBlocksLaw (dX dY dZ : ℕ)
    {ρ : Fin (min dX dY) → ℝ} (hρ1 : ∀ i, ρ i < 1) :
    Measure (Fin (min dX dY) → ℝ × ℝ × (Fin (dZ / min dX dY) → ℝ)) :=
  Measure.pi fun i : Fin (min dX dY) ↦ blockGenLaw (dZ / min dX dY) (ρ i) (hρ1 i)
private instance (dX dY dZ : ℕ) {ρ : Fin (min dX dY) → ℝ} (hρ1 : ∀ i, ρ i < 1) :
    IsProbabilityMeasure (thm7GenBlocksLaw dX dY dZ hρ1) := by
  unfold thm7GenBlocksLaw; infer_instance
private noncomputable def thm7GenBaseLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ} (hρ1 : ∀ i, ρ i < 1) :
    Measure (Thm7RotSpace dX dY dZ hr hrZ) :=
  (thm7GenBlocksLaw dX dY dZ hρ1).prod (thm7RemLaw dX dY dZ hr hrZ)
private instance (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ1 : ∀ i, ρ i < 1) :
    IsProbabilityMeasure (thm7GenBaseLaw dX dY dZ hr hrZ hρ1) := by
  unfold thm7GenBaseLaw; infer_instance

/-- Single-sample product likelihood ratio over the $r$ active blocks. -/
noncomputable def thm7Ratio (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool)
    (w : Thm7RotSpace dX dY dZ hr hrZ) : ℝ :=
  ∏ i : Fin (min dX dY), blockRatio (dZ / min dX dY) (ρ i) (hρ0 i) (hρ1 i) (τ i) (w.1 i)

theorem thm7Ratio_eq (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool)
    (w : Thm7RotSpace dX dY dZ hr hrZ) :
    thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w =
      ∏ i, blockRatio (dZ / min dX dY) (ρ i) (hρ0 i) (hρ1 i) (τ i) (w.1 i) := by rfl

theorem thm7Ratio_nonneg (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool)
    (w : Thm7RotSpace dX dY dZ hr hrZ) : 0 ≤ thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w :=
  Finset.prod_nonneg fun i _ ↦ blockRatio_nonneg _ (ρ i) (hρ0 i) (hρ1 i) (τ i) (w.1 i)

theorem measurable_thm7Ratio (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    Measurable (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ) :=
  Finset.measurable_prod _ fun i _ ↦
    (measurable_blockRatio _ (ρ i) (hρ0 i) (hρ1 i) (τ i)).comp
      ((measurable_pi_apply i).comp measurable_fst)

private noncomputable def thm7GenMap (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    (ρ : Fin (min dX dY) → ℝ) (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool)
    (w : Thm7RotSpace dX dY dZ hr hrZ) : Thm7RotSpace dX dY dZ hr hrZ :=
  (fun i ↦ blockGenMap (dZ / min dX dY) (ρ i) (τ i) (w.1 i), w.2)

private theorem measurable_thm7GenMap (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    (ρ : Fin (min dX dY) → ℝ) (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    Measurable (thm7GenMap dX dY dZ hr hrZ ρ τ) :=
  Measurable.prodMk (measurable_pi_iff.2 fun i ↦
    (measurable_blockGenMap _ (ρ i) (τ i)).comp ((measurable_pi_apply i).comp measurable_fst))
    measurable_snd

/-- Rotated single-sample Rademacher-planted null law on `Thm7RotSpace`. -/
noncomputable def thm7RotNullLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) : Measure (Thm7RotSpace dX dY dZ hr hrZ) :=
  (thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1).withDensity
    (fun w ↦ ENNReal.ofReal (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w))

theorem thm7RotNullLaw_eq (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
      (thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1).withDensity
        (fun w ↦ ENNReal.ofReal (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w)) := by rfl

/-- Single-sample Rademacher-planted null law on `MVObs dX dY dZ`. -/
noncomputable def thm7NullLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) : Measure (MVObs dX dY dZ) :=
  (thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ).map (thm7ObsEquiv dX dY dZ hr hrZ)

theorem thm7NullLaw_eq (dX dY dZ : ℕ) (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ)
    {ρ : Fin (min dX dY) → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
      (thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ).map (thm7ObsEquiv dX dY dZ hr hrZ) := by rfl

/-! ## Pushforward and Marginal-Matched Null Membership Identities -/

theorem thm7_rotAltLaw_map_eq (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    (thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1).map (thm7ObsEquiv dX dY dZ hr hrZ) =
      mvSimpleAltLaw dX dY dZ ρ := by
  have hd : 0 < dZ / min dX dY := Nat.div_pos hrZ hr
  let eIdx := thm7IdxEquiv dX dY dZ hr hrZ
  let emb := thm7BlockEmbed dX dY dZ hr hrZ
  let LQ_blk : ∀ i : Fin (min dX dY), Matrix (Fin 2 ⊕ Fin (dZ / min dX dY))
      (Fin 2 ⊕ Fin (dZ / min dX dY)) ℝ :=
    fun i ↦ blockAltFactor (dZ / min dX dY) (ρ i)
  have hLQ_blk_sq : ∀ i : Fin (min dX dY),
      LQ_blk i * (LQ_blk i)ᵀ = simpleAltCovMatrix (dZ / min dX dY) (ρ i) :=
    fun i ↦ blockAltFactor_mul_transpose (dZ / min dX dY) (hρ0 i) (hρ1 i)
  let LQ_rot : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) ↦
        if p.1 = q.1 then LQ_blk p.1 p.2 q.2 else 0)
      0 0 (1 : Matrix (Thm7RemIdx dX dY dZ hr hrZ) (Thm7RemIdx dX dY dZ hr hrZ) ℝ)
  let LQ : Matrix (MVJointIdx dX dY dZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
    LQ_rot.submatrix eIdx.symm id
  have hLQ_sq : LQ * LQᵀ = mvSimpleAltCovMatrix dX dY dZ ρ := by
    have hrot_sq : LQ_rot * LQ_rotᵀ =
        (mvSimpleAltCovMatrix dX dY dZ ρ).submatrix eIdx eIdx := by
      dsimp only [eIdx]
      ext u v
      rcases u with ⟨i₁, s₁⟩ | ⟨rem₁, hrem₁⟩ <;> rcases v with ⟨i₂, s₂⟩ | ⟨rem₂, hrem₂⟩
      · have hsum_blk : (LQ_rot * LQ_rotᵀ) (Sum.inl (i₁, s₁)) (Sum.inl (i₂, s₂)) =
            if i₁ = i₂ then (LQ_blk i₁ * (LQ_blk i₁)ᵀ) s₁ s₂ else 0 := by
          have hfb : (LQ_rot * LQ_rotᵀ) (Sum.inl (i₁, s₁)) (Sum.inl (i₂, s₂)) =
              ((Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) ↦
                if p.1 = q.1 then LQ_blk p.1 p.2 q.2 else 0) *
              (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY))) ↦
                if p.1 = q.1 then LQ_blk p.1 p.2 q.2 else 0)ᵀ) (i₁, s₁) (i₂, s₂) := by
            dsimp only [LQ_rot]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
          rw [hfb]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          rw [Fintype.sum_prod_type]
          by_cases hi : i₁ = i₂
          · subst hi; simp only [↓reduceIte]; rw [Finset.sum_eq_single i₁]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases h1 : i₁ = k
            · subst h1; simp [Ne.symm hi]
            · simp [h1]
        rw [hsum_blk]
        by_cases hi : i₁ = i₂
        · subst hi; simp only [↓reduceIte, hLQ_blk_sq i₁]
          rcases s₁ with a₁ | j₁ <;> rcases s₂ with a₂ | j₂
          · fin_cases a₁ <;> fin_cases a₂ <;> simp [mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
          · fin_cases a₁ <;> simp [mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
          · fin_cases a₂ <;> simp [mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq, simpleAltCovMatrix_eq, Matrix.one_apply, Fin.ext_iff]
        · simp only [hi, ↓reduceIte]
          have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
          rcases s₁ with a₁ | j₁ <;> rcases s₂ with a₂ | j₂
          · fin_cases a₁ <;> fin_cases a₂
            · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff, hne_val]
            · simp [mvSimpleAltCovMatrix_eq, hne_val]
            · simp [mvSimpleAltCovMatrix_eq, Ne.symm hne_val]
            · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff, hne_val]
          · fin_cases a₁ <;> simp [mvSimpleAltCovMatrix_eq]
          · fin_cases a₂ <;> simp [mvSimpleAltCovMatrix_eq]
          · have hneZ : i₁.1 * (dZ / min dX dY) + j₁.1 ≠ i₂.1 * (dZ / min dX dY) + j₂.1 := by
              intro h
              have hd1 : (i₁.1 * (dZ / min dX dY) + j₁.1) / (dZ / min dX dY) = i₁.1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j₁.2, add_zero]
              have hd2 : (i₂.1 * (dZ / min dX dY) + j₂.1) / (dZ / min dX dY) = i₂.1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j₂.2, add_zero]
              exact hne_val (by rw [← hd1, h, hd2])
            simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff, hneZ]
      · have h0 : (LQ_rot * LQ_rotᵀ) (Sum.inl (i₁, s₁)) (Sum.inr ⟨rem₂, hrem₂⟩) = 0 := by
          dsimp only [LQ_rot]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
        rw [h0]; symm
        have hne_emb : ∀ b, emb b ≠ rem₂ := fun b hb ↦
          (Finset.mem_sdiff.1 hrem₂).2 (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)
        rcases s₁ with a₁ | j₁
        · fin_cases a₁ <;> rcases rem₂ with (x₂ | y₂) | z₂
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show i₁.1 ≠ x₂.1 from fun h ↦ hne_emb (i₁, Sum.inl 0) (by simp [emb, h])]
          · simp [mvSimpleAltCovMatrix_eq, show i₁.1 ≠ y₂.1 from fun h ↦
              hne_emb (i₁, Sum.inl 1) (by simp [emb, h])]
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq, show x₂.1 ≠ i₁.1 from fun h ↦
              hne_emb (i₁, Sum.inl 0) (by simp [emb, h.symm])]
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show i₁.1 ≠ y₂.1 from fun h ↦ hne_emb (i₁, Sum.inl 1) (by simp [emb, h])]
          · simp [mvSimpleAltCovMatrix_eq]
        · rcases rem₂ with (x₂ | y₂) | z₂
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show i₁.1 * (dZ / min dX dY) + j₁.1 ≠ z₂.1 from fun h ↦
                hne_emb (i₁, Sum.inr j₁) (by simp [emb, Fin.ext_iff, h])]
      · have h0 : (LQ_rot * LQ_rotᵀ) (Sum.inr ⟨rem₁, hrem₁⟩) (Sum.inl (i₂, s₂)) = 0 := by
          dsimp only [LQ_rot]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
        rw [h0]; symm
        have hne_emb : ∀ b, emb b ≠ rem₁ := fun b hb ↦
          (Finset.mem_sdiff.1 hrem₁).2 (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)
        rcases s₂ with a₂ | j₂
        · fin_cases a₂ <;> rcases rem₁ with (x₁ | y₁) | z₁
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show x₁.1 ≠ i₂.1 from fun h ↦ hne_emb (i₂, Sum.inl 0) (by simp [emb, h.symm])]
          · simp [mvSimpleAltCovMatrix_eq, show i₂.1 ≠ y₁.1 from fun h ↦
              hne_emb (i₂, Sum.inl 1) (by simp [emb, h])]
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq, show x₁.1 ≠ i₂.1 from fun h ↦
              hne_emb (i₂, Sum.inl 0) (by simp [emb, h.symm])]
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show y₁.1 ≠ i₂.1 from fun h ↦ hne_emb (i₂, Sum.inl 1) (by simp [emb, h.symm])]
          · simp [mvSimpleAltCovMatrix_eq]
        · rcases rem₁ with (x₁ | y₁) | z₁
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq]
          · simp [mvSimpleAltCovMatrix_eq, Fin.ext_iff,
              show z₁.1 ≠ i₂.1 * (dZ / min dX dY) + j₂.1 from fun h ↦
                hne_emb (i₂, Sum.inr j₂) (by simp [emb, Fin.ext_iff, h.symm])]
      · have h1 : (LQ_rot * LQ_rotᵀ) (Sum.inr ⟨rem₁, hrem₁⟩) (Sum.inr ⟨rem₂, hrem₂⟩) =
            if rem₁ = rem₂ then 1 else 0 := by
          dsimp only [LQ_rot]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp [Matrix.one_apply, Subtype.ext_iff]
        rw [h1]
        have hnot₁ : rem₁ ∉ Finset.univ.map emb := (Finset.mem_sdiff.1 hrem₁).2
        have hnot₂ : rem₂ ∉ Finset.univ.map emb := (Finset.mem_sdiff.1 hrem₂).2
        rcases rem₁ with (x₁ | y₁) | z₁ <;> rcases rem₂ with (x₂ | y₂) | z₂
        · simp [mvSimpleAltCovMatrix_eq, Matrix.one_apply]
        · have hne : x₁.1 ≠ y₂.1 := fun h ↦
            hnot₁ (Finset.mem_map.2 ⟨(⟨x₁.1, Nat.lt_min.2 ⟨x₁.2, h ▸ y₂.2⟩⟩, Sum.inl 0),
              Finset.mem_univ _, by simp [emb]⟩)
          simp [mvSimpleAltCovMatrix_eq, hne]
        · simp [mvSimpleAltCovMatrix_eq]
        · have hne : x₂.1 ≠ y₁.1 := fun h ↦
            hnot₂ (Finset.mem_map.2 ⟨(⟨x₂.1, Nat.lt_min.2 ⟨x₂.2, h ▸ y₁.2⟩⟩, Sum.inl 0),
              Finset.mem_univ _, by simp [emb]⟩)
          simp [mvSimpleAltCovMatrix_eq, hne]
        · simp [mvSimpleAltCovMatrix_eq, Matrix.one_apply]
        · simp [mvSimpleAltCovMatrix_eq]
        · simp [mvSimpleAltCovMatrix_eq]
        · simp [mvSimpleAltCovMatrix_eq]
        · simp [mvSimpleAltCovMatrix_eq, Matrix.one_apply]
    ext s₁ s₂
    have hmul_sub : (LQ * LQᵀ) s₁ s₂ = (LQ_rot * LQ_rotᵀ) (eIdx.symm s₁) (eIdx.symm s₂) := by
      simp [LQ, Matrix.mul_apply]
    rw [hmul_sub, hrot_sq, Matrix.submatrix_apply, eIdx.apply_symm_apply, eIdx.apply_symm_apply]
  let μPiRot : Measure (Thm7RotIdx dX dY dZ hr hrZ → ℝ) :=
    Measure.pi fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have h1_psd :
      (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ).PosSemidef :=
    Matrix.PosDef.one.posSemidef
  have hAlt_eq : multivariateGaussian 0 (mvSimpleAltCovMatrix dX dY dZ ρ) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ))
        (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ)).map
        (fun x ↦ LQ.toEuclideanLin x + 0) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd LQ 0,
      map_zero, add_zero, Matrix.mul_one, hLQ_sq]
  have hLQ_meas : Measurable fun x : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ) ↦
      LQ.toEuclideanLin x + 0 :=
    LQ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have htoLp_meas : Measurable (WithLp.toLp 2 :
      (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ)) :=
    (PiLp.continuous_toLp 2 _).measurable
  let scaleRot : (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → Thm7RotSpace dX dY dZ hr hrZ := fun ξ ↦
    (fun i ↦
      (Real.sqrt (1 + ρ i) * ξ (Sum.inl (i, Sum.inl 0)),
        Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1)),
        fun j ↦ ξ (Sum.inl (i, Sum.inr j))),
      fun rem ↦ ξ (Sum.inr rem))
  have hscale_meas : Measurable scaleRot := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
      (measurable_pi_iff.2 fun rem ↦ measurable_pi_apply _)
    refine Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
      (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
  have hQrot_from_pi : thm7RotAltLaw dX dY dZ hr hrZ hρ0 hρ1 = μPiRot.map scaleRot := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ ℝ))
        μPiRot
        ((Measure.pi fun _ : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)) ↦
            gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod
          (thm7RemLaw dX dY dZ hr hrZ)) :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi _
    have h2 : MeasurePreserving
        (MeasurableEquiv.curry (Fin (min dX dY)) (Fin 2 ⊕ Fin (dZ / min dX dY)) ℝ)
        (Measure.pi fun _ : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)) ↦
          gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (Measure.pi fun _ : Fin (min dX dY) ↦
          Measure.pi fun _ : Fin 2 ⊕ Fin (dZ / min dX dY) ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
      TauCeti.measurePreserving_curry fun _ _ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
    let blkScale : ∀ i : Fin (min dX dY),
        (Fin 2 ⊕ Fin (dZ / min dX dY) → ℝ) → ℝ × ℝ × (Fin (dZ / min dX dY) → ℝ) := fun i ξ ↦
      (Real.sqrt (1 + ρ i) * ξ (Sum.inl 0), Real.sqrt (1 - ρ i) * ξ (Sum.inl 1),
        fun j ↦ ξ (Sum.inr j))
    have h3 : MeasurePreserving
        (fun (a : Fin (min dX dY) → Fin 2 ⊕ Fin (dZ / min dX dY) → ℝ) (i : Fin (min dX dY)) ↦
          blkScale i (a i))
        (Measure.pi fun _ : Fin (min dX dY) ↦
          Measure.pi fun _ : Fin 2 ⊕ Fin (dZ / min dX dY) ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (thm7RotBlocksLaw dX dY dZ hρ0 hρ1) := by
      dsimp only [thm7RotBlocksLaw]
      refine MeasureTheory.measurePreserving_pi _ _ fun i ↦ ⟨?_, ?_⟩
      · exact Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
          (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
            (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
      · rw [blockRotLaw_eq]
        exact (prod_gaussianReal_pi_eq_map (dZ / min dX dY)
          (a₁ := 1 + ρ i) (a₂ := 1 - ρ i)
          (by linarith [hρ0 i]) (by linarith [hρ1 i])).symm
    exact (((h3.comp h2).prod (MeasurePreserving.id _)).comp h1).map_eq.symm
  rw [mvSimpleAltLaw_eq, hAlt_eq,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ)),
    Measure.map_map (equivMVObs dX dY dZ).continuous.measurable hLQ_meas,
    Measure.map_map ((equivMVObs dX dY dZ).continuous.measurable.comp hLQ_meas) htoLp_meas,
    hQrot_from_pi, Measure.map_map (thm7ObsEquiv dX dY dZ hr hrZ).measurable hscale_meas]
  congr 1; funext ξ
  have hvec : ∀ s : MVJointIdx dX dY dZ,
      (LQ.toEuclideanLin (WithLp.toLp 2 ξ) + 0) s =
        ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
          (thm7RotFlatEquiv dX dY dZ hr hrZ (scaleRot ξ))) s := by
    intro s
    have hs_eq : s = eIdx (eIdx.symm s) := (eIdx.apply_symm_apply s).symm
    rw [hs_eq]
    generalize eIdx.symm s = u
    simp only [add_zero, Matrix.toLpLin_apply, LQ, Matrix.mulVec, dotProduct]
    have hpi_left :
        ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
          (thm7RotFlatEquiv dX dY dZ hr hrZ (scaleRot ξ))) (eIdx u) =
          thm7RotFlatEquiv dX dY dZ hr hrZ (scaleRot ξ) u := by
      simpa using MeasurableEquiv.piCongrLeft_apply_apply eIdx (β := fun _ ↦ ℝ)
        (thm7RotFlatEquiv dX dY dZ hr hrZ (scaleRot ξ)) u
    rw [hpi_left]
    rcases u with ⟨i, c⟩ | rem
    · simp only [LQ_rot, Matrix.submatrix_apply, id_eq, eIdx.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      have hrem0 : ∑ x : Thm7RemIdx dX dY dZ hr hrZ,
          LQ_rot (Sum.inl (i, c)) (Sum.inr x) * ξ (Sum.inr x) = 0 := by
        simp [LQ_rot]
      rw [hrem0, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rcases c with a | j
        · fin_cases a
          · have h0 : Real.sqrt ((1 + ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 0)) +
                Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 1)) =
                (Real.sqrt (1 + ρ i) * ξ (Sum.inl (i, Sum.inl 0)) +
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1))) / Real.sqrt 2 := by
              rw [Real.sqrt_div (by linarith [hρ0 i]), Real.sqrt_div (by linarith [hρ1 i])]; ring
            simpa [LQ_blk, blockAltFactor_eq, scaleRot, Fin.sum_univ_two] using h0
          · have h1 : Real.sqrt ((1 + ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 0)) +
                -Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 1)) =
                (Real.sqrt (1 + ρ i) * ξ (Sum.inl (i, Sum.inl 0)) -
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1))) / Real.sqrt 2 := by
              rw [Real.sqrt_div (by linarith [hρ0 i]), Real.sqrt_div (by linarith [hρ1 i])]; ring
            simpa [LQ_blk, blockAltFactor_eq, scaleRot, Fin.sum_univ_two] using h1
        · simp [LQ_blk, blockAltFactor_eq, scaleRot, Matrix.one_apply]
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [LQ_rot, Matrix.submatrix_apply, id_eq, eIdx.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      have hblk0 : ∑ x : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)),
          LQ_rot (Sum.inr rem) (Sum.inl x) * ξ (Sum.inl x) = 0 := by
        simp [LQ_rot]
      rw [hblk0, zero_add]
      simp [Matrix.one_apply, scaleRot]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (apply WithLp.ofLp_injective; ext idx;
      simpa [thm7ObsEquiv, equivMVObs_apply] using (hvec _).symm)

private theorem thm7_rotNullLaw_eq_map_gen (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
      (thm7GenBaseLaw dX dY dZ hr hrZ hρ1).map (thm7GenMap dX dY dZ hr hrZ ρ τ) := by
  let d := dZ / min dX dY
  have hblocks_wd :
      (thm7RotBlocksLaw dX dY dZ hρ0 hρ1).withDensity
        (fun b ↦ ENNReal.ofReal
          (∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b i))) =
        (thm7GenBlocksLaw dX dY dZ hρ1).map
          (fun b i ↦ blockGenMap d (ρ i) (τ i) (b i)) := by
    have hmap_pi :
        (thm7GenBlocksLaw dX dY dZ hρ1).map (fun b i ↦ blockGenMap d (ρ i) (τ i) (b i)) =
          Measure.pi fun i : Fin (min dX dY) ↦
            (blockGenLaw d (ρ i) (hρ1 i)).map (blockGenMap d (ρ i) (τ i)) :=
      (MeasureTheory.measurePreserving_pi _ _ fun i ↦
        ⟨measurable_blockGenMap d (ρ i) (τ i), rfl⟩).map_eq
    rw [hmap_pi]
    have : ∀ i : Fin (min dX dY), IsProbabilityMeasure
        ((blockGenLaw d (ρ i) (hρ1 i)).map (blockGenMap d (ρ i) (τ i))) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff
        (measurable_blockGenMap d (ρ i) (τ i)).aemeasurable).2 inferInstance
    symm; apply Measure.pi_eq; intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hprod_ind :
        (fun b : Fin (min dX dY) → ℝ × ℝ × (Fin d → ℝ) ↦
          (Set.univ.pi s).indicator
            (fun b' ↦ ENNReal.ofReal
              (∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b' i))) b) =
        fun b ↦ ∏ i : Fin (min dX dY),
          (s i).indicator
            (fun u ↦ ENNReal.ofReal (blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) u)) (b i) := by
      ext b
      by_cases hb : b ∈ Set.univ.pi s
      · simp only [hb, Set.indicator_of_mem]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          blockRatio_nonneg d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b i)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hbi : b i ∈ s i := hb i (Set.mem_univ i)
        simp only [hbi, Set.indicator_of_mem]
      · rw [Set.indicator_of_notMem hb]
        simp only [Set.mem_univ_pi, not_forall] at hb
        rcases hb with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hprod_ind]
    dsimp only [thm7RotBlocksLaw]
    rw [TauCeti.lintegral_fintype_prod_eq_prod₀ _
      (fun i ↦ ((measurable_blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i)).ennreal_ofReal.indicator
        (hs i)).aemeasurable)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
      blockRotLaw_withDensity_eq_map_gen d (hρ0 i) (hρ1 i) (τ i)]
  have : IsFiniteMeasure (thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ) := by
    have hwd_univ : thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ Set.univ = 1 := by
      dsimp only [thm7RotNullLaw, thm7RotAltLaw]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        MeasureTheory.lintegral_prod _
          (measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).ennreal_ofReal.aemeasurable]
      have hconst : ∀ b, ∫⁻ rem, ENNReal.ofReal
          (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ (b, rem))
          ∂(thm7RemLaw dX dY dZ hr hrZ) =
          ENNReal.ofReal
            (∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b i)) := by
        intro b; dsimp only [thm7Ratio]; rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
      simp_rw [hconst]
      rw [← Measure.restrict_univ (μ := thm7RotBlocksLaw dX dY dZ hρ0 hρ1),
        ← withDensity_apply _ MeasurableSet.univ, hblocks_wd]
      have : IsProbabilityMeasure
          ((thm7GenBlocksLaw dX dY dZ hρ1).map
            (fun b i ↦ blockGenMap d (ρ i) (τ i) (b i))) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_pi_iff.2 fun i ↦
            (measurable_blockGenMap d (ρ i) (τ i)).comp (measurable_pi_apply i)).aemeasurable).2
          inferInstance
      exact measure_univ
    exact ⟨by rw [hwd_univ]; exact ENNReal.one_lt_top⟩
  have : IsProbabilityMeasure
      ((thm7GenBaseLaw dX dY dZ hr hrZ hρ1).map (thm7GenMap dX dY dZ hr hrZ ρ τ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ).aemeasurable).2 inferInstance
  apply Measure.ext_prod; intro A B hA hB
  rw [thm7RotNullLaw, withDensity_apply _ (hA.prod hB),
    Measure.map_apply (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ) (hA.prod hB)]
  have hpre_gen : thm7GenMap dX dY dZ hr hrZ ρ τ ⁻¹' (A ×ˢ B) =
      ((fun b i ↦ blockGenMap d (ρ i) (τ i) (b i)) ⁻¹' A) ×ˢ B := by
    ext ⟨b, rem⟩; simp only [Set.mem_preimage, Set.mem_prod, thm7GenMap]; rfl
  have hbg_meas : Measurable
      (fun (b : Fin (min dX dY) → ℝ × ℝ × (Fin d → ℝ)) i ↦ blockGenMap d (ρ i) (τ i) (b i)) :=
    measurable_pi_iff.2 fun i ↦
      (measurable_blockGenMap d (ρ i) (τ i)).comp (measurable_pi_apply i)
  dsimp only [thm7RotAltLaw, thm7GenBaseLaw]
  rw [hpre_gen, Measure.prod_prod, ← Measure.map_apply hbg_meas hA,
    ← hblocks_wd, withDensity_apply _ hA, ← lintegral_indicator (hA.prod hB),
    MeasureTheory.lintegral_prod _
      ((measurable_thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ).ennreal_ofReal.indicator
        (hA.prod hB)).aemeasurable]
  have hslice : ∀ b : Fin (min dX dY) → ℝ × ℝ × (Fin d → ℝ),
      ∫⁻ rem, (A ×ˢ B).indicator
        (fun w ↦ ENNReal.ofReal (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w)) (b, rem)
        ∂(thm7RemLaw dX dY dZ hr hrZ) =
        A.indicator (fun b' ↦ ENNReal.ofReal
          (∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b' i))) b *
          thm7RemLaw dX dY dZ hr hrZ B := by
    intro b
    by_cases hb : b ∈ A
    · have h1 : (fun rem ↦ (A ×ˢ B).indicator
          (fun w ↦ ENNReal.ofReal (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w)) (b, rem)) =
          B.indicator (fun _ ↦ ENNReal.ofReal
            (∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b i))) := by
        ext rem; by_cases hr' : rem ∈ B <;> simp [hb, hr', thm7Ratio, d]
      rw [h1, lintegral_indicator hB, MeasureTheory.lintegral_const, Measure.restrict_apply_univ,
        Set.indicator_of_mem hb]
    · have h1 : (fun rem ↦ (A ×ˢ B).indicator
          (fun w ↦ ENNReal.ofReal (thm7Ratio dX dY dZ hr hrZ hρ0 hρ1 τ w)) (b, rem)) = 0 := by
        ext rem; simp [Set.indicator_of_notMem (show (b, rem) ∉ A ×ˢ B by
          intro h; exact hb h.1)]
      rw [h1, lintegral_zero_fun, Set.indicator_of_notMem hb, zero_mul]
  simp_rw [hslice]
  have hprod_meas : Measurable (fun b' : Fin (min dX dY) → ℝ × ℝ × (Fin d → ℝ) ↦
      ∏ i : Fin (min dX dY), blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i) (b' i)) :=
    Finset.measurable_prod _ fun i _ ↦
      (measurable_blockRatio d (ρ i) (hρ0 i) (hρ1 i) (τ i)).comp (measurable_pi_apply i)
  rw [lintegral_mul_const _ (hprod_meas.ennreal_ofReal.indicator hA), lintegral_indicator hA]

theorem isProbabilityMeasure_thm7RotNullLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    IsProbabilityMeasure (thm7RotNullLaw dX dY dZ hr hrZ hρ0 hρ1 τ) := by
  rw [thm7_rotNullLaw_eq_map_gen dX dY dZ hr hrZ hρ0 hρ1 τ]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ).aemeasurable).2 inferInstance

private noncomputable def thm7NullDecoupledRotFactor (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (ρ : Fin (min dX dY) → ℝ)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
  let d := dZ / min dX dY
  let vτ : Fin (min dX dY) → Fin d → ℝ :=
    fun i j ↦ Real.sqrt (ρ i / (d : ℝ)) * (if τ i j then (1 : ℝ) else -1)
  Matrix.fromBlocks
    (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
      if p.1 = q.1 then blockNullDecoupledFactor d (ρ p.1) (vτ p.1) p.2 q.2 else 0)
    0 0 (1 : Matrix (Thm7RemIdx dX dY dZ hr hrZ) (Thm7RemIdx dX dY dZ hr hrZ) ℝ)

private noncomputable def thm7NullDecoupledFactor (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (ρ : Fin (min dX dY) → ℝ)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    Matrix (MVJointIdx dX dY dZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
  (thm7NullDecoupledRotFactor dX dY dZ hr hrZ ρ τ).submatrix
    (thm7IdxEquiv dX dY dZ hr hrZ).symm id

private noncomputable def thm7NullCovMatrix (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) (ρ : Fin (min dX dY) → ℝ)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    Matrix (MVJointIdx dX dY dZ) (MVJointIdx dX dY dZ) ℝ :=
  let L' := thm7NullDecoupledFactor dX dY dZ hr hrZ ρ τ
  L' * L'ᵀ

private theorem thm7_nullCovMatrix_posDef_and_law (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    (thm7NullCovMatrix dX dY dZ hr hrZ ρ τ).PosDef ∧
      thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
        (multivariateGaussian 0 (thm7NullCovMatrix dX dY dZ hr hrZ ρ τ)).map
          (equivMVObs dX dY dZ) := by
  let d := dZ / min dX dY; let eIdx := thm7IdxEquiv dX dY dZ hr hrZ
  let vτ : Fin (min dX dY) → Fin d → ℝ :=
    fun i j ↦ Real.sqrt (ρ i / (d : ℝ)) * (if τ i j then (1 : ℝ) else -1)
  let Lτ_blk : ∀ i : Fin (min dX dY), Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
    fun i ↦ blockNullRotFactor d (ρ i) (vτ i)
  let L'τ_blk : ∀ i : Fin (min dX dY), Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
    fun i ↦ blockNullDecoupledFactor d (ρ i) (vτ i)
  have hL'_blk_sq : ∀ i : Fin (min dX dY), L'τ_blk i * (L'τ_blk i)ᵀ = Lτ_blk i * (Lτ_blk i)ᵀ :=
    fun i ↦ blockNullDecoupledFactor_mul_transpose d (ρ i) (vτ i)
  let Lτ_rot : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
      if p.1 = q.1 then Lτ_blk p.1 p.2 q.2 else 0) 0 0
      (1 : Matrix (Thm7RemIdx dX dY dZ hr hrZ) (Thm7RemIdx dX dY dZ hr hrZ) ℝ)
  let L'τ_rot := thm7NullDecoupledRotFactor dX dY dZ hr hrZ ρ τ
  let Lτ : Matrix (MVJointIdx dX dY dZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ :=
    Lτ_rot.submatrix eIdx.symm id
  let L'τ := thm7NullDecoupledFactor dX dY dZ hr hrZ ρ τ
  have hLτ_eq_cov : Lτ * Lτᵀ = thm7NullCovMatrix dX dY dZ hr hrZ ρ τ := by
    ext s₁ s₂
    have hrot_eq : (Lτ_rot * Lτ_rotᵀ) (eIdx.symm s₁) (eIdx.symm s₂) =
        (L'τ_rot * L'τ_rotᵀ) (eIdx.symm s₁) (eIdx.symm s₂) := by
      generalize eIdx.symm s₁ = u; generalize eIdx.symm s₂ = v
      rcases u with ⟨i₁, c₁⟩ | rem₁ <;> rcases v with ⟨i₂, c₂⟩ | rem₂
      · have hfb1 : (Lτ_rot * Lτ_rotᵀ) (Sum.inl (i₁, c₁)) (Sum.inl (i₂, c₂)) =
            ((Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
              if p.1 = q.1 then Lτ_blk p.1 p.2 q.2 else 0) *
            (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
              if p.1 = q.1 then Lτ_blk p.1 p.2 q.2 else 0)ᵀ) (i₁, c₁) (i₂, c₂) := by
          dsimp only [Lτ_rot]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
        have hfb2 : (L'τ_rot * L'τ_rotᵀ) (Sum.inl (i₁, c₁)) (Sum.inl (i₂, c₂)) =
            ((Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
              if p.1 = q.1 then L'τ_blk p.1 p.2 q.2 else 0) *
            (Matrix.of fun (p q : Fin (min dX dY) × (Fin 2 ⊕ Fin d)) ↦
              if p.1 = q.1 then L'τ_blk p.1 p.2 q.2 else 0)ᵀ) (i₁, c₁) (i₂, c₂) := by
          dsimp only [L'τ_rot, thm7NullDecoupledRotFactor, L'τ_blk, vτ, d]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
        rw [hfb1, hfb2]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        by_cases hi : i₁ = i₂
        · subst hi
          rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
          · simpa [Matrix.mul_apply] using congrFun (congrFun (hL'_blk_sq i₁).symm c₁) c₂
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : ∀ (B : ∀ i, Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ),
              (∑ k : Fin (min dX dY), ∑ t : Fin 2 ⊕ Fin d,
                (if i₁ = k then B i₁ c₁ t else 0) * (if i₂ = k then B i₂ c₂ t else 0)) = 0 := by
            intro B
            refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases h1 : i₁ = k
            · subst h1; simp [Ne.symm hi]
            · simp [h1]
          rw [hzero Lτ_blk, hzero L'τ_blk]
      · dsimp only [Lτ_rot, L'τ_rot, thm7NullDecoupledRotFactor]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
      · dsimp only [Lτ_rot, L'τ_rot, thm7NullDecoupledRotFactor]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
      · dsimp only [Lτ_rot, L'τ_rot, thm7NullDecoupledRotFactor]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
    simpa [thm7NullCovMatrix, L'τ, thm7NullDecoupledFactor, Lτ, Matrix.mul_apply] using
      hrot_eq
  have hPosDef : (thm7NullCovMatrix dX dY dZ hr hrZ ρ τ).PosDef := by
    apply posDef_mul_transpose_of_ker_transpose L'τ
    intro x hx
    let y : Thm7RotIdx dX dY dZ hr hrZ → ℝ := x ∘ eIdx
    have hy_ker : L'τ_rotᵀ *ᵥ y = 0 := by
      ext u
      have hval := congrFun hx u
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, L'τ,
        thm7NullDecoupledFactor, Matrix.submatrix_apply, id_eq] at hval ⊢
      rw [← eIdx.sum_comp] at hval
      simpa [y, eIdx, L'τ_rot] using hval
    have hy_rem : ∀ rem : Thm7RemIdx dX dY dZ hr hrZ, y (Sum.inr rem) = 0 := fun rem ↦ by
      have hval := congrFun hy_ker (Sum.inr rem)
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        L'τ_rot, thm7NullDecoupledRotFactor] at hval
      rw [Fintype.sum_sum_type] at hval; simpa [Matrix.one_apply] using hval
    have hy_blk1 : ∀ i : Fin (min dX dY), y (Sum.inl (i, Sum.inl 1)) = 0 := fun i ↦ by
      have hval := congrFun hy_ker (Sum.inl (i, Sum.inl 0))
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        L'τ_rot, thm7NullDecoupledRotFactor] at hval
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hval
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply] at hval
      rw [Finset.sum_eq_single i] at hval
      · simp only [↓reduceIte, Fintype.sum_sum_type, Fin.sum_univ_two,
          blockNullDecoupledFactor_eq] at hval
        have h1 : Real.sqrt (1 - ρ i) * y (Sum.inl (i, Sum.inl 1)) = 0 := by simpa using hval
        exact (mul_eq_zero.1 h1).resolve_left (Real.sqrt_ne_zero'.2 (by linarith [hρ1 i]))
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy_blk0 : ∀ i : Fin (min dX dY), y (Sum.inl (i, Sum.inl 0)) = 0 := fun i ↦ by
      have hval := congrFun hy_ker (Sum.inl (i, Sum.inl 1))
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        L'τ_rot, thm7NullDecoupledRotFactor] at hval
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hval
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply] at hval
      rw [Finset.sum_eq_single i] at hval
      · simp only [↓reduceIte, Fintype.sum_sum_type, Fin.sum_univ_two,
          blockNullDecoupledFactor_eq] at hval
        have h1 : Real.sqrt (1 - ρ i) * y (Sum.inl (i, Sum.inl 0)) = 0 := by simpa using hval
        exact (mul_eq_zero.1 h1).resolve_left (Real.sqrt_ne_zero'.2 (by linarith [hρ1 i]))
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy_blkZ : ∀ (i : Fin (min dX dY)) (j : Fin d), y (Sum.inl (i, Sum.inr j)) = 0 :=
      fun i j ↦ by
        have hval := congrFun hy_ker (Sum.inl (i, Sum.inr j))
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          L'τ_rot, thm7NullDecoupledRotFactor] at hval
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hval
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply] at hval
        rw [Finset.sum_eq_single i] at hval
        · simp only [↓reduceIte, Fintype.sum_sum_type, Fin.sum_univ_two,
            blockNullDecoupledFactor_eq, hy_blk0 i, hy_blk1 i, mul_zero, add_zero,
            zero_add] at hval
          simpa [Matrix.one_apply] using hval
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    ext s
    have hs : x s = y (eIdx.symm s) := by simp [y]
    rw [hs]
    rcases eIdx.symm s with ⟨i, a | j⟩ | rem
    · fin_cases a; exacts [hy_blk0 i, hy_blk1 i]
    · exact hy_blkZ i j
    · exact hy_rem rem
  refine ⟨hPosDef, ?_⟩
  let μPiRot : Measure (Thm7RotIdx dX dY dZ hr hrZ → ℝ) :=
    Measure.pi fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let scaleGen : (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → Thm7RotSpace dX dY dZ hr hrZ := fun ξ ↦
    (fun i ↦
      (Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 0)),
        Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1)),
        fun j ↦ ξ (Sum.inl (i, Sum.inr j))),
      fun rem ↦ ξ (Sum.inr rem))
  have hscaleGen_meas : Measurable scaleGen := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
      (measurable_pi_iff.2 fun rem ↦ measurable_pi_apply _)
    refine Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
      (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
  have hGenBase_from_pi : thm7GenBaseLaw dX dY dZ hr hrZ hρ1 = μPiRot.map scaleGen := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ ℝ))
        μPiRot
        ((Measure.pi fun _ : Fin (min dX dY) × (Fin 2 ⊕ Fin d) ↦
            gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod
          (thm7RemLaw dX dY dZ hr hrZ)) :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi _
    have h2 : MeasurePreserving
        (MeasurableEquiv.curry (Fin (min dX dY)) (Fin 2 ⊕ Fin d) ℝ)
        (Measure.pi fun _ : Fin (min dX dY) × (Fin 2 ⊕ Fin d) ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (Measure.pi fun _ : Fin (min dX dY) ↦
          Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
      TauCeti.measurePreserving_curry fun _ _ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
    let blkScaleG : ∀ i : Fin (min dX dY),
        (Fin 2 ⊕ Fin d → ℝ) → ℝ × ℝ × (Fin d → ℝ) := fun i ξ ↦
      (Real.sqrt (1 - ρ i) * ξ (Sum.inl 0), Real.sqrt (1 - ρ i) * ξ (Sum.inl 1),
        fun j ↦ ξ (Sum.inr j))
    have h3 : MeasurePreserving
        (fun (a : Fin (min dX dY) → Fin 2 ⊕ Fin d → ℝ) (i : Fin (min dX dY)) ↦ blkScaleG i (a i))
        (Measure.pi fun _ : Fin (min dX dY) ↦
          Measure.pi fun _ : Fin 2 ⊕ Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (thm7GenBlocksLaw dX dY dZ hρ1) := by
      dsimp only [thm7GenBlocksLaw]
      refine MeasureTheory.measurePreserving_pi _ _ fun i ↦ ⟨?_, ?_⟩
      · exact Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
          (Measurable.prodMk (measurable_const.mul (measurable_pi_apply _))
            (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
      · rw [blockGenLaw_eq]
        exact (prod_gaussianReal_pi_eq_map d (a₁ := 1 - ρ i) (a₂ := 1 - ρ i)
          (by linarith [hρ1 i]) (by linarith [hρ1 i])).symm
    exact (((h3.comp h2).prod (MeasurePreserving.id _)).comp h1).map_eq.symm
  have h1_psd :
      (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ).PosSemidef :=
    Matrix.PosDef.one.posSemidef
  have hmv : multivariateGaussian 0 (thm7NullCovMatrix dX dY dZ hr hrZ ρ τ) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ))
        (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ)).map
        (fun x ↦ Lτ.toEuclideanLin x + 0) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd Lτ 0,
      map_zero, add_zero, Matrix.mul_one, hLτ_eq_cov]
  have hLτ_meas : Measurable fun x : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ) ↦
      Lτ.toEuclideanLin x + 0 :=
    Lτ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have htoLp_meas : Measurable (WithLp.toLp 2 :
      (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hPnull_gen : thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
      (thm7GenBaseLaw dX dY dZ hr hrZ hρ1).map
        (thm7ObsEquiv dX dY dZ hr hrZ ∘ thm7GenMap dX dY dZ hr hrZ ρ τ) := by
    rw [thm7NullLaw, thm7_rotNullLaw_eq_map_gen dX dY dZ hr hrZ hρ0 hρ1 τ,
      Measure.map_map (thm7ObsEquiv dX dY dZ hr hrZ).measurable
        (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ)]
  rw [hmv, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (equivMVObs dX dY dZ).continuous.measurable hLτ_meas,
    Measure.map_map ((equivMVObs dX dY dZ).continuous.measurable.comp hLτ_meas) htoLp_meas,
    hPnull_gen, hGenBase_from_pi,
    Measure.map_map ((thm7ObsEquiv dX dY dZ hr hrZ).measurable.comp
      (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ)) hscaleGen_meas]
  congr 1; funext ξ
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hvec : ∀ s : MVJointIdx dX dY dZ,
      (Lτ.toEuclideanLin (WithLp.toLp 2 ξ) + 0) s =
        ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
          (thm7RotFlatEquiv dX dY dZ hr hrZ
            (thm7GenMap dX dY dZ hr hrZ ρ τ (scaleGen ξ)))) s := by
    intro s
    have hs_eq : s = eIdx (eIdx.symm s) := (eIdx.apply_symm_apply s).symm
    rw [hs_eq]; generalize eIdx.symm s = u
    simp only [add_zero, Matrix.toLpLin_apply, Lτ, Matrix.mulVec, dotProduct]
    have hpi_left :
        ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
          (thm7RotFlatEquiv dX dY dZ hr hrZ
            (thm7GenMap dX dY dZ hr hrZ ρ τ (scaleGen ξ)))) (eIdx u) =
          thm7RotFlatEquiv dX dY dZ hr hrZ
            (thm7GenMap dX dY dZ hr hrZ ρ τ (scaleGen ξ)) u := by
      simpa using MeasurableEquiv.piCongrLeft_apply_apply eIdx (β := fun _ ↦ ℝ)
        (thm7RotFlatEquiv dX dY dZ hr hrZ
          (thm7GenMap dX dY dZ hr hrZ ρ τ (scaleGen ξ))) u
    rw [hpi_left]
    rcases u with ⟨i, c⟩ | rem
    · simp only [Lτ_rot, Matrix.submatrix_apply, id_eq, eIdx.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      have hrem0 : ∑ x : Thm7RemIdx dX dY dZ hr hrZ,
          Lτ_rot (Sum.inl (i, c)) (Sum.inr x) * ξ (Sum.inr x) = 0 := by
        simp [Lτ_rot]
      rw [hrem0, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rcases c with a | j
        · fin_cases a
          · have h0 : Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 0)) +
                Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 1)) +
                (∑ j : Fin d, (Real.sqrt (ρ i / (d : ℝ)) * if τ i j then (1 : ℝ) else -1) *
                  ξ (Sum.inl (i, Sum.inr j))) =
                (Real.sqrt 2 * (Real.sqrt (ρ i / (d : ℝ)) *
                    ∑ j : Fin d, (if τ i j then (1 : ℝ) else -1) * ξ (Sum.inl (i, Sum.inr j))) +
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 0)) +
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1))) / Real.sqrt 2 := by
              rw [Real.sqrt_div (by linarith [hρ1 i])]
              simp only [mul_assoc, ← Finset.mul_sum]
              field_simp [h2ne]; ring
            simpa [Lτ_blk, blockNullRotFactor_eq, thm7GenMap, vτ, scaleGen,
              Fin.sum_univ_two, d] using h0
          · have h1 : Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 0)) +
                -Real.sqrt ((1 - ρ i) / 2) * ξ (Sum.inl (i, Sum.inl 1)) +
                (∑ j : Fin d, (Real.sqrt (ρ i / (d : ℝ)) * if τ i j then (1 : ℝ) else -1) *
                  ξ (Sum.inl (i, Sum.inr j))) =
                (Real.sqrt 2 * (Real.sqrt (ρ i / (d : ℝ)) *
                    ∑ j : Fin d, (if τ i j then (1 : ℝ) else -1) * ξ (Sum.inl (i, Sum.inr j))) +
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 0)) -
                  Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1))) / Real.sqrt 2 := by
              rw [Real.sqrt_div (by linarith [hρ1 i])]
              simp only [mul_assoc, ← Finset.mul_sum]
              field_simp [h2ne]; ring
            simpa [Lτ_blk, blockNullRotFactor_eq, thm7GenMap, vτ, scaleGen,
              Fin.sum_univ_two, d] using h1
        · simp [Lτ_blk, blockNullRotFactor_eq, thm7GenMap, scaleGen, Matrix.one_apply, d]
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Lτ_rot, Matrix.submatrix_apply, id_eq, eIdx.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      have hblk0 : ∑ x : Fin (min dX dY) × (Fin 2 ⊕ Fin d),
          Lτ_rot (Sum.inr rem) (Sum.inl x) * ξ (Sum.inl x) = 0 := by
        simp [Lτ_rot]
      rw [hblk0, zero_add]
      simp [Matrix.one_apply, thm7GenMap, scaleGen]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (apply WithLp.ofLp_injective; ext idx;
      simpa [thm7ObsEquiv, equivMVObs_apply] using (hvec _).symm)

private theorem thm7_nullLaw_isCondIndepLaw (dX dY dZ : ℕ) (hr : 0 < min dX dY)
    (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    IsCondIndepLaw (thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ) := by
  let eIdx := thm7IdxEquiv dX dY dZ hr hrZ
  let L'τ := thm7NullDecoupledFactor dX dY dZ hr hrZ ρ τ
  let L'τ_rot := thm7NullDecoupledRotFactor dX dY dZ hr hrZ ρ τ
  let vτ : Fin (min dX dY) → Fin (dZ / min dX dY) → ℝ :=
    fun i j ↦ Real.sqrt (ρ i / ((dZ / min dX dY : ℕ) : ℝ)) * (if τ i j then (1 : ℝ) else -1)
  have h1_psd :
      (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ).PosSemidef :=
    Matrix.PosDef.one.posSemidef
  have hPnull_mv := (thm7_nullCovMatrix_posDef_and_law dX dY dZ hr hrZ hρ0 hρ1 τ).2
  have hmv' : multivariateGaussian 0 (thm7NullCovMatrix dX dY dZ hr hrZ ρ τ) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ))
        (1 : Matrix (Thm7RotIdx dX dY dZ hr hrZ) (Thm7RotIdx dX dY dZ hr hrZ) ℝ)).map
        (fun x ↦ L'τ.toEuclideanLin x + 0) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 h1_psd L'τ 0,
      map_zero, add_zero, Matrix.mul_one, thm7NullCovMatrix]
  have hL'τ_meas : Measurable fun x : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ) ↦
      L'τ.toEuclideanLin x + 0 :=
    L'τ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have htoLp_meas : Measurable (WithLp.toLp 2 :
      (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ)) :=
    (PiLp.continuous_toLp 2 _).measurable
  let μPiRot : Measure (Thm7RotIdx dX dY dZ hr hrZ → ℝ) :=
    Measure.pi fun _ : Thm7RotIdx dX dY dZ hr hrZ ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let IX : Finset (Thm7RotIdx dX dY dZ hr hrZ) := Finset.univ.filter fun u ↦
    ((match u with
      | Sum.inl (_, Sum.inl a) => a == 1
      | Sum.inr ⟨Sum.inl (Sum.inl _), _⟩ => true
      | _ => false) : Bool) = true
  let IY : Finset (Thm7RotIdx dX dY dZ hr hrZ) := Finset.univ.filter fun u ↦
    ((match u with
      | Sum.inl (_, Sum.inl a) => a == 0
      | Sum.inr ⟨Sum.inl (Sum.inr _), _⟩ => true
      | _ => false) : Bool) = true
  let IZ : Finset (Thm7RotIdx dX dY dZ hr hrZ) := Finset.univ.filter fun u ↦
    ((match u with
      | Sum.inl (_, Sum.inr _) => true
      | Sum.inr ⟨Sum.inr _, _⟩ => true
      | _ => false) : Bool) = true
  have hdisj_YZ : Disjoint IY IZ := by
    rw [Finset.disjoint_left]
    intro u huY huZ
    rcases u with ⟨_, a | _⟩ | ⟨(_ | _) | _, _⟩
    · fin_cases a <;> simp [IY, IZ] at huY huZ
    all_goals simp [IY, IZ] at huY huZ
  have hdisj_X_YZ : Disjoint IX (IY ∪ IZ) := by
    rw [Finset.disjoint_left]
    intro u huX huYZ
    rw [Finset.mem_union] at huYZ
    rcases u with ⟨_, a | _⟩ | ⟨(_ | _) | _, _⟩
    · fin_cases a <;> simp [IX, IY, IZ] at huX huYZ
    all_goals simp [IX, IY, IZ] at huX huYZ
  let EX : (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Fin dX) := fun ξ ↦
    WithLp.toLp 2 fun a : Fin dX ↦
      match eIdx.symm (Sum.inl (Sum.inl a)) with
      | Sum.inl (i, _) => Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 1))
      | Sum.inr rem => ξ (Sum.inr rem)
  let EY : (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Fin dY) := fun ξ ↦
    WithLp.toLp 2 fun b : Fin dY ↦
      match eIdx.symm (Sum.inl (Sum.inr b)) with
      | Sum.inl (i, _) => Real.sqrt (1 - ρ i) * ξ (Sum.inl (i, Sum.inl 0))
      | Sum.inr rem => ξ (Sum.inr rem)
  let EZ : (Thm7RotIdx dX dY dZ hr hrZ → ℝ) → EuclideanSpace ℝ (Fin dZ) := fun ξ ↦
    WithLp.toLp 2 fun k : Fin dZ ↦ ξ (eIdx.symm (Sum.inr k))
  have hEX_meas : Measurable EX := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun a ↦ ?_)
    cases eIdx.symm (Sum.inl (Sum.inl a)) with
    | inl p => exact measurable_const.mul (measurable_pi_apply _)
    | inr rem => exact measurable_pi_apply _
  have hEY_meas : Measurable EY := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun b ↦ ?_)
    cases eIdx.symm (Sum.inl (Sum.inr b)) with
    | inl p => exact measurable_const.mul (measurable_pi_apply _)
    | inr rem => exact measurable_pi_apply _
  have hEZ_meas : Measurable EZ :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun k ↦ measurable_pi_apply _)
  have heIdx_symm_X : ∀ a : Fin dX,
      (∃ i : Fin (min dX dY),
          eIdx.symm (Sum.inl (Sum.inl a)) = Sum.inl (i, Sum.inl 0) ∧ i.1 = a.1) ∨
        (∃ hrem : Sum.inl (Sum.inl a) ∈ thm7RemSet dX dY dZ hr hrZ,
          eIdx.symm (Sum.inl (Sum.inl a)) = Sum.inr ⟨Sum.inl (Sum.inl a), hrem⟩) := by
    intro a; have ha := eIdx.apply_symm_apply (Sum.inl (Sum.inl a))
    rcases h : eIdx.symm (Sum.inl (Sum.inl a)) with ⟨i, c | j⟩ | ⟨s, hs⟩
    · rw [h] at ha; fin_cases c
      · exact Or.inl ⟨i, rfl, by simpa [eIdx, Fin.ext_iff] using ha⟩
      · simp [eIdx] at ha
    · rw [h] at ha; simp [eIdx] at ha
    · rw [h] at ha; simp only [eIdx, thm7IdxEquiv_inr] at ha; subst ha; exact Or.inr ⟨hs, rfl⟩
  have heIdx_symm_Y : ∀ b : Fin dY,
      (∃ i : Fin (min dX dY),
          eIdx.symm (Sum.inl (Sum.inr b)) = Sum.inl (i, Sum.inl 1) ∧ i.1 = b.1) ∨
        (∃ hrem : Sum.inl (Sum.inr b) ∈ thm7RemSet dX dY dZ hr hrZ,
          eIdx.symm (Sum.inl (Sum.inr b)) = Sum.inr ⟨Sum.inl (Sum.inr b), hrem⟩) := by
    intro b; have hb := eIdx.apply_symm_apply (Sum.inl (Sum.inr b))
    rcases h : eIdx.symm (Sum.inl (Sum.inr b)) with ⟨i, c | j⟩ | ⟨s, hs⟩
    · rw [h] at hb; fin_cases c
      · simp [eIdx] at hb
      · exact Or.inl ⟨i, rfl, by simpa [eIdx, Fin.ext_iff] using hb⟩
    · rw [h] at hb; simp [eIdx] at hb
    · rw [h] at hb; simp only [eIdx, thm7IdxEquiv_inr] at hb; subst hb; exact Or.inr ⟨hs, rfl⟩
  have heIdx_symm_Z : ∀ k : Fin dZ, eIdx.symm (Sum.inr k) ∈ IZ := by
    intro k; have hk := eIdx.apply_symm_apply (Sum.inr k)
    rcases h : eIdx.symm (Sum.inr k) with ⟨i, c | j⟩ | ⟨s, hs⟩
    · rw [h] at hk; fin_cases c <;> simp [eIdx] at hk
    · simp [IZ]
    · rw [h] at hk; simp only [eIdx, thm7IdxEquiv_inr] at hk; subst hk; simp [IZ]
  have hiid : iIndepFun (fun u (ξ : Thm7RotIdx dX dY dZ hr hrZ → ℝ) ↦ ξ u) μPiRot :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_YZ : IndepFun EY EZ μPiRot := by
    let φY : (IY → ℝ) → EuclideanSpace ℝ (Fin dY) := fun g ↦
      WithLp.toLp 2 fun b : Fin dY ↦
        match eIdx.symm (Sum.inl (Sum.inr b)) with
        | Sum.inl (i, _) =>
            Real.sqrt (1 - ρ i) * g ⟨Sum.inl (i, Sum.inl 0), by simp [IY]⟩
        | Sum.inr rem =>
            if hY : ∃ hrem : Sum.inl (Sum.inr b) ∈ thm7RemSet dX dY dZ hr hrZ,
                rem = ⟨Sum.inl (Sum.inr b), hrem⟩ then
              g ⟨Sum.inr ⟨Sum.inl (Sum.inr b), hY.choose⟩, by simp [IY]⟩
            else 0
    let φZ : (IZ → ℝ) → EuclideanSpace ℝ (Fin dZ) := fun g ↦
      WithLp.toLp 2 fun k : Fin dZ ↦ g ⟨eIdx.symm (Sum.inr k), heIdx_symm_Z k⟩
    have hφY_meas : Measurable φY := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun b ↦ ?_)
      dsimp only [φY]
      cases h : eIdx.symm (Sum.inl (Sum.inr b)) with
      | inl p => exact measurable_const.mul (measurable_pi_apply _)
      | inr rem =>
          by_cases hY : ∃ hrem : Sum.inl (Sum.inr b) ∈ thm7RemSet dX dY dZ hr hrZ,
              rem = ⟨Sum.inl (Sum.inr b), hrem⟩
          · simp only [hY, ↓reduceDIte]; exact measurable_pi_apply _
          · simp only [hY, ↓reduceDIte]; exact measurable_const
    have hφZ_meas : Measurable φZ :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    have hEY_eq : EY = φY ∘ (fun (ξ : Thm7RotIdx dX dY dZ hr hrZ → ℝ) (u : IY) ↦ ξ u) := by
      funext ξ; apply WithLp.ofLp_injective; ext b
      rcases heIdx_symm_Y b with ⟨i, hi, _⟩ | ⟨hrem, hr_eq⟩
      · simp [EY, φY, hi]
      · simp [EY, φY, hr_eq]
    have hEZ_eq : EZ = φZ ∘ (fun (ξ : Thm7RotIdx dX dY dZ hr hrZ → ℝ) (u : IZ) ↦ ξ u) := by
      funext ξ; rfl
    rw [hEY_eq, hEZ_eq]
    exact (hiid.indepFun_finset IY IZ hdisj_YZ fun u ↦ measurable_pi_apply u).comp
      hφY_meas hφZ_meas
  have hind_X_YZ : IndepFun EX (fun ξ ↦ (EY ξ, EZ ξ)) μPiRot := by
    let φX : (IX → ℝ) → EuclideanSpace ℝ (Fin dX) := fun f ↦
      WithLp.toLp 2 fun a : Fin dX ↦
        match eIdx.symm (Sum.inl (Sum.inl a)) with
        | Sum.inl (i, _) =>
            Real.sqrt (1 - ρ i) * f ⟨Sum.inl (i, Sum.inl 1), by simp [IX]⟩
        | Sum.inr rem =>
            if hX : ∃ hrem : Sum.inl (Sum.inl a) ∈ thm7RemSet dX dY dZ hr hrZ,
                rem = ⟨Sum.inl (Sum.inl a), hrem⟩ then
              f ⟨Sum.inr ⟨Sum.inl (Sum.inl a), hX.choose⟩, by simp [IX]⟩
            else 0
    let φYZ : (↥(IY ∪ IZ) → ℝ) → EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ) :=
      fun g ↦
        (WithLp.toLp 2 fun b : Fin dY ↦
          match eIdx.symm (Sum.inl (Sum.inr b)) with
          | Sum.inl (i, _) =>
              Real.sqrt (1 - ρ i) * g ⟨Sum.inl (i, Sum.inl 0),
                Finset.mem_union_left _ (by simp [IY])⟩
          | Sum.inr rem =>
              if hY : ∃ hrem : Sum.inl (Sum.inr b) ∈ thm7RemSet dX dY dZ hr hrZ,
                  rem = ⟨Sum.inl (Sum.inr b), hrem⟩ then
                g ⟨Sum.inr ⟨Sum.inl (Sum.inr b), hY.choose⟩,
                  Finset.mem_union_left _ (by simp [IY])⟩
              else 0,
          WithLp.toLp 2 fun k : Fin dZ ↦
            g ⟨eIdx.symm (Sum.inr k), Finset.mem_union_right _ (heIdx_symm_Z k)⟩)
    have hφX_meas : Measurable φX := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun a ↦ ?_)
      dsimp only [φX]
      cases h : eIdx.symm (Sum.inl (Sum.inl a)) with
      | inl p => exact measurable_const.mul (measurable_pi_apply _)
      | inr rem =>
          by_cases hX : ∃ hrem : Sum.inl (Sum.inl a) ∈ thm7RemSet dX dY dZ hr hrZ,
              rem = ⟨Sum.inl (Sum.inl a), hrem⟩
          · simp only [hX, ↓reduceDIte]; exact measurable_pi_apply _
          · simp only [hX, ↓reduceDIte]; exact measurable_const
    have hφYZ_meas : Measurable φYZ := by
      refine Measurable.prodMk ?_ ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun b ↦ ?_)
      dsimp only [φYZ]
      cases h : eIdx.symm (Sum.inl (Sum.inr b)) with
      | inl p => exact measurable_const.mul (measurable_pi_apply _)
      | inr rem =>
          by_cases hY : ∃ hrem : Sum.inl (Sum.inr b) ∈ thm7RemSet dX dY dZ hr hrZ,
              rem = ⟨Sum.inl (Sum.inr b), hrem⟩
          · simp only [hY, ↓reduceDIte]; exact measurable_pi_apply _
          · simp only [hY, ↓reduceDIte]; exact measurable_const
    have hEX_eq : EX = φX ∘ (fun (ξ : Thm7RotIdx dX dY dZ hr hrZ → ℝ) (u : IX) ↦ ξ u) := by
      funext ξ; apply WithLp.ofLp_injective; ext a
      rcases heIdx_symm_X a with ⟨i, hi, _⟩ | ⟨hrem, hr_eq⟩
      · simp [EX, φX, hi]
      · simp [EX, φX, hr_eq]
    have hYZ_eq : (fun ξ ↦ (EY ξ, EZ ξ)) =
        φYZ ∘ (fun (ξ : Thm7RotIdx dX dY dZ hr hrZ → ℝ) (u : ↥(IY ∪ IZ)) ↦ ξ u) := by
      funext ξ; refine Prod.ext ?_ rfl
      apply WithLp.ofLp_injective; ext b
      rcases heIdx_symm_Y b with ⟨i, hi, _⟩ | ⟨hrem, hr_eq⟩
      · simp [EY, φYZ, hi]
      · simp [EY, φYZ, hr_eq]
    rw [hEX_eq, hYZ_eq]
    exact (hiid.indepFun_finset IX (IY ∪ IZ) hdisj_X_YZ fun u ↦ measurable_pi_apply u).comp
      hφX_meas hφYZ_meas
  have hprod_E :
      μPiRot.map (fun ξ ↦ (EX ξ, EY ξ, EZ ξ)) =
        (μPiRot.map EX).prod ((μPiRot.map EY).prod (μPiRot.map EZ)) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map
      hEY_meas.aemeasurable hEZ_meas.aemeasurable).1 hind_YZ
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map
      hEX_meas.aemeasurable (hEY_meas.aemeasurable.prodMk hEZ_meas.aemeasurable)).1 hind_X_YZ
    rwa [h1] at h2
  have : IsProbabilityMeasure (μPiRot.map EX) :=
    (Measure.isProbabilityMeasure_map_iff hEX_meas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μPiRot.map EY) :=
    (Measure.isProbabilityMeasure_map_iff hEY_meas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μPiRot.map EZ) :=
    (Measure.isProbabilityMeasure_map_iff hEZ_meas.aemeasurable).2 inferInstance
  have hCI_E : IsCondIndepLaw (μPiRot.map (fun ξ ↦ (EX ξ, EY ξ, EZ ξ))) := by
    rw [hprod_E]; exact isCondIndepLaw_of_indep_prod _ _ _
  let zCoord := thm7ZCoord dX dY dZ
  let φX_τ : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dZ) →
      EuclideanSpace ℝ (Fin dX) := fun p ↦
    WithLp.toLp 2 fun a : Fin dX ↦
      p.1 a +
        if ha : a.1 < min dX dY then
          ∑ j : Fin (dZ / min dX dY), vτ ⟨a.1, ha⟩ j * p.2 (zCoord ⟨a.1, ha⟩ j)
        else 0
  let φY_τ : EuclideanSpace ℝ (Fin dY) × EuclideanSpace ℝ (Fin dZ) →
      EuclideanSpace ℝ (Fin dY) := fun p ↦
    WithLp.toLp 2 fun b : Fin dY ↦
      p.1 b +
        if hb : b.1 < min dX dY then
          ∑ j : Fin (dZ / min dX dY), vτ ⟨b.1, hb⟩ j * p.2 (zCoord ⟨b.1, hb⟩ j)
        else 0
  have hφX_τ_meas : Measurable φX_τ := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun a ↦ ?_)
    refine Measurable.add
      ((PiLp.continuous_apply 2 (fun _ : Fin dX ↦ ℝ) a).measurable.comp measurable_fst) ?_
    split_ifs
    · exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin dZ ↦ ℝ) _).measurable.comp measurable_snd)
    · exact measurable_const
  have hφY_τ_meas : Measurable φY_τ := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun b ↦ ?_)
    refine Measurable.add
      ((PiLp.continuous_apply 2 (fun _ : Fin dY ↦ ℝ) b).measurable.comp measurable_fst) ?_
    split_ifs
    · exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin dZ ↦ ℝ) _).measurable.comp measurable_snd)
    · exact measurable_const
  have hPnull_from_E :
      thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
        (μPiRot.map (fun ξ ↦ (EX ξ, EY ξ, EZ ξ))).map
          (fun p ↦ (φX_τ (p.1, p.2.2), φY_τ (p.2.1, p.2.2), p.2.2)) := by
    have hF_meas : Measurable (fun p : MVObs dX dY dZ ↦
        (φX_τ (p.1, p.2.2), φY_τ (p.2.1, p.2.2), p.2.2)) :=
      (hφX_τ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        ((hφY_τ_meas.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
    rw [hPnull_mv, hmv',
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Thm7RotIdx dX dY dZ hr hrZ)),
      Measure.map_map (equivMVObs dX dY dZ).continuous.measurable hL'τ_meas,
      Measure.map_map ((equivMVObs dX dY dZ).continuous.measurable.comp hL'τ_meas) htoLp_meas,
      Measure.map_map hF_meas (hEX_meas.prodMk (hEY_meas.prodMk hEZ_meas))]
    congr 1; funext ξ
    have heIdx_zCoord : ∀ (i : Fin (min dX dY)) (j : Fin (dZ / min dX dY)),
        eIdx.symm (Sum.inr (zCoord i j)) = Sum.inl (i, Sum.inr j) := fun i j ↦ by
      have h1 : eIdx (Sum.inl (i, Sum.inr j)) = Sum.inr (zCoord i j) := rfl
      rw [← h1, eIdx.symm_apply_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply WithLp.ofLp_injective; ext a
      rcases heIdx_symm_X a with ⟨i, hi, hia⟩ | ⟨hrem, hr_eq⟩
      · have ha_lt : a.1 < min dX dY := hia ▸ i.2
        have hi_eq : (⟨a.1, ha_lt⟩ : Fin (min dX dY)) = i := Fin.ext hia.symm
        simp only [Function.comp_apply, equivMVObs_apply, add_zero, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, L'τ, thm7NullDecoupledFactor, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, φX_τ, EX, hi, ha_lt, ↓reduceDIte, hi_eq, EZ, eIdx]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hr0 : ∑ rem : Thm7RemIdx dX dY dZ hr hrZ,
            L'τ_rot (Sum.inl (i, Sum.inl 0)) (Sum.inr rem) * ξ (Sum.inr rem) = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hr0, add_zero, Finset.sum_eq_single i]
        · simp [thm7NullDecoupledRotFactor, blockNullDecoupledFactor_eq,
            Fintype.sum_sum_type, Fin.sum_univ_two, heIdx_zCoord, eIdx, vτ]
        · intro k _ hk; simp [thm7NullDecoupledRotFactor, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have ha_nlt : ¬ a.1 < min dX dY := by
          intro hlt
          have hnot := (Finset.mem_sdiff.1 hrem).2
          exact hnot (Finset.mem_map.2 ⟨(⟨a.1, hlt⟩, Sum.inl 0), Finset.mem_univ _,
            by simp⟩)
        simp only [Function.comp_apply, equivMVObs_apply, add_zero, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, L'τ, thm7NullDecoupledFactor, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, φX_τ, EX, hr_eq, ha_nlt, ↓reduceDIte, add_zero, eIdx]
        rw [Fintype.sum_sum_type]
        have hb0 : ∑ p : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)),
            L'τ_rot (Sum.inr ⟨Sum.inl (Sum.inl a), hrem⟩) (Sum.inl p) * ξ (Sum.inl p) = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hb0, zero_add]; simp [thm7NullDecoupledRotFactor, Matrix.one_apply]
    · apply WithLp.ofLp_injective; ext b
      rcases heIdx_symm_Y b with ⟨i, hi, hib⟩ | ⟨hrem, hr_eq⟩
      · have hb_lt : b.1 < min dX dY := hib ▸ i.2
        have hi_eq : (⟨b.1, hb_lt⟩ : Fin (min dX dY)) = i := Fin.ext hib.symm
        simp only [Function.comp_apply, equivMVObs_apply, add_zero, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, L'τ, thm7NullDecoupledFactor, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, φY_τ, EY, hi, hb_lt, ↓reduceDIte, hi_eq, EZ, eIdx]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hr0 : ∑ rem : Thm7RemIdx dX dY dZ hr hrZ,
            L'τ_rot (Sum.inl (i, Sum.inl 1)) (Sum.inr rem) * ξ (Sum.inr rem) = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hr0, add_zero, Finset.sum_eq_single i]
        · simp [thm7NullDecoupledRotFactor, blockNullDecoupledFactor_eq,
            Fintype.sum_sum_type, Fin.sum_univ_two, heIdx_zCoord, eIdx, vτ]
        · intro k _ hk; simp [thm7NullDecoupledRotFactor, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hb_nlt : ¬ b.1 < min dX dY := by
          intro hlt
          have hnot := (Finset.mem_sdiff.1 hrem).2
          exact hnot (Finset.mem_map.2 ⟨(⟨b.1, hlt⟩, Sum.inl 1), Finset.mem_univ _,
            by simp⟩)
        simp only [Function.comp_apply, equivMVObs_apply, add_zero, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, L'τ, thm7NullDecoupledFactor, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, φY_τ, EY, hr_eq, hb_nlt, ↓reduceDIte, add_zero, eIdx]
        rw [Fintype.sum_sum_type]
        have hb0 : ∑ p : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)),
            L'τ_rot (Sum.inr ⟨Sum.inl (Sum.inr b), hrem⟩) (Sum.inl p) * ξ (Sum.inl p) = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hb0, zero_add]; simp [thm7NullDecoupledRotFactor, Matrix.one_apply]
    · apply WithLp.ofLp_injective; ext k
      have hk_iz := heIdx_symm_Z k
      simp only [Function.comp_apply, equivMVObs_apply, add_zero, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, L'τ, thm7NullDecoupledFactor, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq, EZ, eIdx]
      rcases h : (thm7IdxEquiv dX dY dZ hr hrZ).symm (Sum.inr k) with ⟨i, c | j⟩ | rem
      · change eIdx.symm (Sum.inr k) = _ at h; rw [h] at hk_iz; simp [IZ] at hk_iz
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hr0 : ∑ rem' : Thm7RemIdx dX dY dZ hr hrZ,
            L'τ_rot (Sum.inl (i, Sum.inr j)) (Sum.inr rem') * ξ (Sum.inr rem') = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hr0, add_zero, Finset.sum_eq_single i]
        · simp [thm7NullDecoupledRotFactor, blockNullDecoupledFactor_eq,
            Fintype.sum_sum_type, Matrix.one_apply]
        · intro i' _ hi'; simp [thm7NullDecoupledRotFactor, Ne.symm hi']
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [Fintype.sum_sum_type]
        have hb0 : ∑ p : Fin (min dX dY) × (Fin 2 ⊕ Fin (dZ / min dX dY)),
            L'τ_rot (Sum.inr rem) (Sum.inl p) * ξ (Sum.inl p) = 0 := by
          simp [L'τ_rot, thm7NullDecoupledRotFactor]
        rw [hb0, zero_add]; simp [thm7NullDecoupledRotFactor, Matrix.one_apply]
  rw [hPnull_from_E]
  have : IsProbabilityMeasure (μPiRot.map (fun ξ ↦ (EX ξ, EY ξ, EZ ξ))) :=
    (Measure.isProbabilityMeasure_map_iff
      (hEX_meas.prodMk (hEY_meas.prodMk hEZ_meas)).aemeasurable).2 inferInstance
  simpa using isCondIndepLaw_map_triangular hCI_E hφX_τ_meas hφY_τ_meas
    (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin dZ)))

theorem thm7_nullLaw_mem_marginalMatchedNullClass (dX dY dZ : ℕ)
    (hr : 0 < min dX dY) (hrZ : min dX dY ≤ dZ) {ρ : Fin (min dX dY) → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1)
    (τ : Fin (min dX dY) → Fin (dZ / min dX dY) → Bool) :
    thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ ∈
      marginalMatchedNullClass (mvNonsingularGaussianClass dX dY dZ)
        (mvSimpleAltLaw dX dY dZ ρ) := by
  let r := min dX dY; let d := dZ / r
  let eIdx := thm7IdxEquiv dX dY dZ hr hrZ; let Φ_mv := thm7ObsEquiv dX dY dZ hr hrZ
  rw [mem_marginalMatchedNullClass]
  have hcov := thm7_nullCovMatrix_posDef_and_law dX dY dZ hr hrZ hρ0 hρ1 τ
  refine ⟨⟨(mem_mvNonsingularGaussianClass dX dY dZ).2
    ⟨0, thm7NullCovMatrix dX dY dZ hr hrZ ρ τ, hcov.1, hcov.2⟩,
    thm7_nullLaw_isCondIndepLaw dX dY dZ hr hrZ hρ0 hρ1 τ⟩, ?_⟩
  have hPnull_gen : thm7NullLaw dX dY dZ hr hrZ hρ0 hρ1 τ =
      (thm7GenBaseLaw dX dY dZ hr hrZ hρ1).map (Φ_mv ∘ thm7GenMap dX dY dZ hr hrZ ρ τ) := by
    rw [thm7NullLaw, thm7_rotNullLaw_eq_map_gen dX dY dZ hr hrZ hρ0 hρ1 τ,
      Measure.map_map Φ_mv.measurable (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ)]
  have hpZ : Measurable (fun p : MVObs dX dY dZ ↦ p.2.2) := measurable_snd.comp measurable_snd
  rw [hPnull_gen, ← thm7_rotAltLaw_map_eq dX dY dZ hr hrZ hρ0 hρ1,
    Measure.map_map hpZ (Φ_mv.measurable.comp (measurable_thm7GenMap dX dY dZ hr hrZ ρ τ)),
    Measure.map_map hpZ Φ_mv.measurable]
  let zProj : (Fin r → Fin d → ℝ) × (Thm7RemIdx dX dY dZ hr hrZ → ℝ) →
      EuclideanSpace ℝ (Fin dZ) := fun q ↦ WithLp.toLp 2 fun k : Fin dZ ↦
    match eIdx.symm (Sum.inr k) with
    | Sum.inl (i, Sum.inr j) => q.1 i j | Sum.inl (_, Sum.inl _) => 0 | Sum.inr rem => q.2 rem
  have hzProj_meas : Measurable zProj := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun k ↦ ?_)
    dsimp only [zProj]
    rcases eIdx.symm (Sum.inr k) with ⟨i, _ | j⟩ | rem
    · exact measurable_const
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply rem).comp measurable_snd
  let extractZ : Thm7RotSpace dX dY dZ hr hrZ →
      (Fin r → Fin d → ℝ) × (Thm7RemIdx dX dY dZ hr hrZ → ℝ) := fun w ↦ (fun i ↦ (w.1 i).2.2, w.2)
  have hextractZ_meas : Measurable extractZ := Measurable.prodMk
    (measurable_pi_iff.2 fun i ↦
      (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_fst))
    measurable_snd
  have hZ_eq_rot : ((fun p : MVObs dX dY dZ ↦ p.2.2) ∘ Φ_mv) = zProj ∘ extractZ := by
    funext w; apply WithLp.ofLp_injective; ext k
    have hk := eIdx.apply_symm_apply (Sum.inr k)
    simp only [Function.comp_apply, Φ_mv, thm7ObsEquiv, MeasurableEquiv.trans_apply,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      equivEuclideanPi_symm_apply, equivMVObs_apply, WithLp.ofLp_toLp, zProj, extractZ]
    have hpi : ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
        (thm7RotFlatEquiv dX dY dZ hr hrZ w)) (Sum.inr k) =
        thm7RotFlatEquiv dX dY dZ hr hrZ w (eIdx.symm (Sum.inr k)) := by
      conv_lhs => rw [← hk]
      simpa using MeasurableEquiv.piCongrLeft_apply_apply eIdx (β := fun _ ↦ ℝ)
        (thm7RotFlatEquiv dX dY dZ hr hrZ w) (eIdx.symm (Sum.inr k))
    change ((MeasurableEquiv.piCongrLeft (fun _ : MVJointIdx dX dY dZ ↦ ℝ) eIdx)
      (thm7RotFlatEquiv dX dY dZ hr hrZ w)) (Sum.inr k) = _
    rw [hpi]; rcases h : eIdx.symm (Sum.inr k) with ⟨i, c | j⟩ | rem
    · rw [h] at hk; fin_cases c <;> simp [eIdx] at hk
    · simp
    · simp
  have hcomp1 : ((fun p : MVObs dX dY dZ ↦ p.2.2) ∘ (Φ_mv ∘ thm7GenMap dX dY dZ hr hrZ ρ τ)) =
      zProj ∘ extractZ := by
    change (((fun p : MVObs dX dY dZ ↦ p.2.2) ∘ Φ_mv) ∘ thm7GenMap dX dY dZ hr hrZ ρ τ) =
      zProj ∘ extractZ
    rw [hZ_eq_rot, Function.comp_assoc]; funext w; simp [extractZ, thm7GenMap]
  rw [hcomp1, hZ_eq_rot, ← Measure.map_map hzProj_meas hextractZ_meas,
    ← Measure.map_map hzProj_meas hextractZ_meas]; congr 1
  have hGen_Z : (thm7GenBlocksLaw dX dY dZ hρ1).map
      (fun b : Fin r → ℝ × ℝ × (Fin d → ℝ) ↦ fun i ↦ (b i).2.2) =
      Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
    refine (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      ⟨measurable_snd.comp measurable_snd, ?_⟩).map_eq
    rw [blockGenLaw_eq, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hQrot_Z : (thm7RotBlocksLaw dX dY dZ hρ0 hρ1).map
      (fun b : Fin r → ℝ × ℝ × (Fin d → ℝ) ↦ fun i ↦ (b i).2.2) =
      Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
    refine (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      ⟨measurable_snd.comp measurable_snd, ?_⟩).map_eq
    rw [blockRotLaw_eq, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hprod_map : ∀ (ν : Measure (Fin r → ℝ × ℝ × (Fin d → ℝ))) [IsProbabilityMeasure ν],
      (ν.prod (thm7RemLaw dX dY dZ hr hrZ)).map extractZ =
        (ν.map (fun b i ↦ (b i).2.2)).prod (thm7RemLaw dX dY dZ hr hrZ) := fun _ _ ↦
    ((MeasurePreserving.mk (measurable_pi_iff.2 fun i ↦
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)) rfl).prod
      (MeasurePreserving.id _)).map_eq
  dsimp only [thm7GenBaseLaw, thm7RotAltLaw]
  rw [hprod_map (thm7GenBlocksLaw dX dY dZ hρ1),
    hprod_map (thm7RotBlocksLaw dX dY dZ hρ0 hρ1), hGen_Z, hQrot_Z]

end Papers.arxiv_2101_07108
