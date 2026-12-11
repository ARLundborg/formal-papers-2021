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

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2101_07108.ConditionalAndHilbertGaussian

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Minimax Testing–Total-Variation Duality and Chi-Square Bound

Formalization of **Appendix A.1 (`sec:power-finite-dimensional-gaussian-ci-testing`, Lemmas 1–2)**
of Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces
with Applications to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Total variation distance (`dTV`) and closed convex hulls (`measureConvexHull`,
  `tvClosedConvexHull`)**: $d_{\mathrm{TV}}(P, Q) = \sup_{A \in \mathcal{A}} |P(A) - Q(A)| =
  \frac{1}{2}\,\mathrm{tvDist}(P, Q)$ and invariance under measurable equivalences
  (`dTV_map_measurableEquiv`).
- **Lemma 1 (`lemma1_size_power_tv_distance`, `lemma1_power_le_size_add_tv`,
  `article.tex:1573–1582`)**: Kraft's (1955) minimax testing–TV identity
  $\inf_{\psi : S_0 \to [0,1]} \sup_{P \in \mathcal{P}, Q \in \mathcal{Q}}
  (\int \psi\,dP + \int (1 - \psi)\,dQ) =
  1 - \inf_{P \in \widetilde{\mathcal{P}}, Q \in \widetilde{\mathcal{Q}}} d_{\mathrm{TV}}(P, Q)$
  for families of probability measures dominated by a $\sigma$-finite measure, proved via
  Hahn–Banach separation in $L^1(\nu)$ and Radon–Nikodym representation of $L^1(\nu)^*$.
- **Lemma 2 (`lemma2_tv_sq_le_chiSq`, `article.tex:1589–1600`)**: Chi-square bound
  $4\,d_{\mathrm{TV}}(P, Q)^2 \le \int f^2\,dQ - 1$ for $dP = f\,dQ$.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_07108

/-! ## Total Variation Distance, Convex Hulls of Measures, and Lemmas 1 & 2 -/

/-- **Total variation distance** $d_{\mathrm{TV}}(P, Q) := \sup_{A \in \mathcal{A}} |P(A) - Q(A)|$
(`article.tex:1573–1577`). -/
noncomputable def dTV {S₀ : Type*} [MeasurableSpace S₀] (P Q : Measure S₀) : ℝ :=
  ⨆ A : {A : Set S₀ // MeasurableSet A}, |P.real A.1 - Q.real A.1|

/-- Predicate that $\psi : S_0 \to \mathbb{R}$ is a measurable randomized test function taking
values in $[0, 1]$ (`article.tex:1576`). -/
def IsTestFunction {S₀ : Type*} [MeasurableSpace S₀] (ψ : S₀ → ℝ) : Prop :=
  Measurable ψ ∧ ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1

theorem isTestFunction_iff {S₀ : Type*} [MeasurableSpace S₀] (ψ : S₀ → ℝ) :
    IsTestFunction ψ ↔ Measurable ψ ∧ ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
  rfl

/-- Finite convex hull of a set of measures `Pset`: all finite convex combinations
$\sum_{i < k} w_i P_i$ with $k > 0$, $w_i \ge 0$, $\sum_i w_i = 1$, and $P_i \in \mathcal{P}$. -/
def measureConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    (Pset : Set (Measure S₀)) : Set (Measure S₀) :=
  {μ | ∃ (k : ℕ) (_ : 0 < k) (w : Fin k → ℝ) (P : Fin k → Measure S₀),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, P i ∈ Pset) ∧
    μ = ∑ i, ENNReal.ofReal (w i) • P i}

theorem mem_measureConvexHull_iff {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} {μ : Measure S₀} :
    μ ∈ measureConvexHull Pset ↔
      ∃ (k : ℕ) (_ : 0 < k) (w : Fin k → ℝ) (P : Fin k → Measure S₀),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, P i ∈ Pset) ∧
        μ = ∑ i, ENNReal.ofReal (w i) • P i := by
  rfl

/-- Closed convex hull $\widetilde{\mathcal{P}}$ of a family of probability measures in total
variation distance (`article.tex:1574–1575`). -/
def tvClosedConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    (Pset : Set (Measure S₀)) : Set (Measure S₀) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ ε : ℝ, 0 < ε → ∃ μ' ∈ measureConvexHull Pset, dTV μ μ' < ε}

theorem mem_tvClosedConvexHull_iff {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} {μ : Measure S₀} :
    μ ∈ tvClosedConvexHull Pset ↔
      IsProbabilityMeasure μ ∧ ∀ ε : ℝ, 0 < ε → ∃ μ' ∈ measureConvexHull Pset, dTV μ μ' < ε := by
  rfl

theorem subset_measureConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    (Pset : Set (Measure S₀)) : Pset ⊆ measureConvexHull Pset := by
  intro P hP
  refine ⟨1, Nat.zero_lt_one, fun _ ↦ 1, fun _ ↦ P, fun _ ↦ zero_le_one, by simp, fun _ ↦ hP, ?_⟩
  simp

theorem isProbabilityMeasure_of_mem_measureConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} (hP : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {μ : Measure S₀} (hμ : μ ∈ measureConvexHull Pset) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨k, _, w, P, hw0, hw1, hPmem, rfl⟩
  refine ⟨?_⟩
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hp : ∀ i, P i Set.univ = 1 := fun i ↦ by
    have := hP (P i) (hPmem i)
    exact measure_univ
  simp_rw [hp, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, hw1, ENNReal.ofReal_one]

/-- For probability measures $P$ and $Q$, $d_{\mathrm{TV}}(P, Q) = \frac{1}{2}\,\mathrm{tvDist}(P,
Q)$, and is attained at any Hahn decomposition set $s$ of $(P, Q)$. -/
theorem dTV_eq_half_tvDist {S₀ : Type*} [MeasurableSpace S₀]
    (P Q : Measure S₀) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    dTV P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := by
  rcases exists_isHahnDecomposition P Q with ⟨s, hs⟩
  have htv : MeasureTheory.tvDist P Q = 2 * (Q.real s - P.real s) := by
    rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet,
      probReal_univ, probReal_univ]
    ring
  have hQP_nonneg : 0 ≤ Q.real s - P.real s := by
    have := MeasureTheory.tvDist_nonneg (μ := P) (ν := Q)
    linarith
  have hbdd : BddAbove (Set.range fun A : {A : Set S₀ // MeasurableSet A} ↦
      |P.real A.1 - Q.real A.1|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨A, _⟩, rfl⟩
    rw [abs_le]
    have hP0 : 0 ≤ P.real A := measureReal_nonneg
    have hP1 : P.real A ≤ 1 := measureReal_le_one
    have hQ0 : 0 ≤ Q.real A := measureReal_nonneg
    have hQ1 : Q.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith
  have hne : Nonempty {A : Set S₀ // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply le_antisymm
  · unfold dTV
    refine ciSup_le fun ⟨A, hA⟩ ↦ ?_
    rw [htv]
    have hsplitP : P.real A = P.real (A ∩ s) + P.real (A ∩ sᶜ) := by
      have hd : Disjoint (A ∩ s) (A ∩ sᶜ) :=
        Set.disjoint_iff.2 fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have h := measureReal_union hd (hA.inter hs.measurableSet.compl)
        (measure_ne_top P _) (measure_ne_top P _)
      rwa [Set.inter_union_compl] at h
    have hsplitQ : Q.real A = Q.real (A ∩ s) + Q.real (A ∩ sᶜ) := by
      have hd : Disjoint (A ∩ s) (A ∩ sᶜ) :=
        Set.disjoint_iff.2 fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have h := measureReal_union hd (hA.inter hs.measurableSet.compl)
        (measure_ne_top Q _) (measure_ne_top Q _)
      rwa [Set.inter_union_compl] at h
    have h1 : P.real (A ∩ s) ≤ Q.real (A ∩ s) := by
      have hle : P.restrict s A ≤ Q.restrict s A := hs.le_on A
      simp only [Measure.restrict_apply hA] at hle
      exact ENNReal.toReal_mono (measure_ne_top Q _) hle
    have h2 : Q.real (A ∩ sᶜ) ≤ P.real (A ∩ sᶜ) := by
      have hle : Q.restrict sᶜ A ≤ P.restrict sᶜ A := hs.ge_on_compl A
      simp only [Measure.restrict_apply hA] at hle
      exact ENNReal.toReal_mono (measure_ne_top P _) hle
    have h3 : Q.real (A ∩ s) - P.real (A ∩ s) ≤ Q.real s - P.real s := by
      have hd : Disjoint (A ∩ s) (Aᶜ ∩ s) :=
        Set.disjoint_iff.2 fun _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ h2 h1
      have hsP : P.real s = P.real (A ∩ s) + P.real (Aᶜ ∩ s) := by
        have h := measureReal_union hd (hA.compl.inter hs.measurableSet)
          (measure_ne_top P _) (measure_ne_top P _)
        rwa [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at h
      have hsQ : Q.real s = Q.real (A ∩ s) + Q.real (Aᶜ ∩ s) := by
        have h := measureReal_union hd (hA.compl.inter hs.measurableSet)
          (measure_ne_top Q _) (measure_ne_top Q _)
        rwa [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at h
      have h1' : P.real (Aᶜ ∩ s) ≤ Q.real (Aᶜ ∩ s) := by
        have hle : P.restrict s Aᶜ ≤ Q.restrict s Aᶜ := hs.le_on Aᶜ
        simp only [Measure.restrict_apply hA.compl] at hle
        exact ENNReal.toReal_mono (measure_ne_top Q _) hle
      linarith
    have h4 : P.real (A ∩ sᶜ) - Q.real (A ∩ sᶜ) ≤ Q.real s - P.real s := by
      have hsc : P.real sᶜ - Q.real sᶜ = Q.real s - P.real s := by
        rw [measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet,
          probReal_univ, probReal_univ]
        ring
      rw [← hsc]
      have hd : Disjoint (A ∩ sᶜ) (Aᶜ ∩ sᶜ) :=
        Set.disjoint_iff.2 fun _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ h2 h1
      have hsP : P.real sᶜ = P.real (A ∩ sᶜ) + P.real (Aᶜ ∩ sᶜ) := by
        have h := measureReal_union hd (hA.compl.inter hs.measurableSet.compl)
          (measure_ne_top P _) (measure_ne_top P _)
        rwa [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at h
      have hsQ : Q.real sᶜ = Q.real (A ∩ sᶜ) + Q.real (Aᶜ ∩ sᶜ) := by
        have h := measureReal_union hd (hA.compl.inter hs.measurableSet.compl)
          (measure_ne_top Q _) (measure_ne_top Q _)
        rwa [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at h
      have h2' : Q.real (Aᶜ ∩ sᶜ) ≤ P.real (Aᶜ ∩ sᶜ) := by
        have hle : Q.restrict sᶜ Aᶜ ≤ P.restrict sᶜ Aᶜ := hs.ge_on_compl Aᶜ
        simp only [Measure.restrict_apply hA.compl] at hle
        exact ENNReal.toReal_mono (measure_ne_top P _) hle
      linarith
    rw [abs_le]
    constructor <;> linarith
  · unfold dTV
    refine le_ciSup_of_le hbdd ⟨s, hs.measurableSet⟩ ?_
    dsimp only
    rw [htv, abs_sub_comm, abs_of_nonneg hQP_nonneg]
    linarith

theorem dTV_nonneg {S₀ : Type*} [MeasurableSpace S₀]
    (P Q : Measure S₀) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ dTV P Q := by
  rw [dTV_eq_half_tvDist]
  exact mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

private lemma dTV_map_le_of_measurable {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂]
    (P Q : Measure S₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : S₁ → S₂} (hf : Measurable f) :
    dTV (P.map f) (Q.map f) ≤ dTV P Q := by
  have : Nonempty {A : Set S₂ // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hb : BddAbove (Set.range fun B : {B : Set S₁ // MeasurableSet B} ↦
      |P.real B.1 - Q.real B.1|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨B, _⟩, rfl⟩
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := P) (s := B),
      measureReal_le_one (μ := P) (s := B),
      measureReal_nonneg (μ := Q) (s := B),
      measureReal_le_one (μ := Q) (s := B)]
  unfold dTV
  refine ciSup_le fun ⟨A, hA⟩ ↦ ?_
  refine le_ciSup_of_le hb ⟨f ⁻¹' A, hf hA⟩ ?_
  simp [Measure.real, Measure.map_apply hf hA]

/-- Invariance of total variation distance under a measurable equivalence. -/
theorem dTV_map_measurableEquiv {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (P Q : Measure S₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (e : S₁ ≃ᵐ S₂) :
    dTV (P.map e) (Q.map e) = dTV P Q := by
  have : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  apply le_antisymm (dTV_map_le_of_measurable P Q e.measurable)
  have hsymm := dTV_map_le_of_measurable (P.map e) (Q.map e) e.symm.measurable
  have hP : (P.map e).map e.symm = P := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hQ : (Q.map e).map e.symm = Q := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  rwa [hP, hQ] at hsymm

theorem measureConvexHull_subset_tvClosedConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} (hP : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    measureConvexHull Pset ⊆ tvClosedConvexHull Pset := by
  intro μ hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_measureConvexHull hP hμ
  refine ⟨this, fun ε hε ↦ ⟨μ, hμ, ?_⟩⟩
  rw [dTV_eq_half_tvDist, MeasureTheory.tvDist_self, mul_zero]
  exact hε

theorem subset_tvClosedConvexHull {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} (hP : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    Pset ⊆ tvClosedConvexHull Pset :=
  (subset_measureConvexHull Pset).trans (measureConvexHull_subset_tvClosedConvexHull hP)

/-- Weak testing–TV inequality for any two probability measures $P, Q$ and test $\psi \in [0, 1]$:
$\int \psi\,dQ - \int \psi\,dP \le d_{\mathrm{TV}}(P, Q)$. -/
theorem integral_sub_le_dTV {S₀ : Type*} [MeasurableSpace S₀]
    (P Q : Measure S₀) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : S₀ → ℝ} (hψ : IsTestFunction ψ) :
    (∫ x, ψ x ∂Q) - (∫ x, ψ x ∂P) ≤ dTV P Q := by
  rcases exists_isHahnDecomposition P Q with ⟨s, hs⟩
  have hP_int : Integrable ψ P :=
    Integrable.of_bound hψ.1.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ.2 x).1]; exact (hψ.2 x).2)
  have hQ_int : Integrable ψ Q :=
    Integrable.of_bound hψ.1.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ.2 x).1]; exact (hψ.2 x).2)
  have hsplitP := (integral_add_compl hs.measurableSet hP_int).symm
  have hsplitQ := (integral_add_compl hs.measurableSet hQ_int).symm
  have h1 : (∫ x in s, ψ x ∂Q) - (∫ x in s, ψ x ∂P) ≤ Q.real s - P.real s := by
    have hle : ∫ x, (1 - ψ x) ∂(P.restrict s) ≤ ∫ x, (1 - ψ x) ∂(Q.restrict s) :=
      integral_mono_measure hs.le_on (Eventually.of_forall fun x ↦ sub_nonneg.2 (hψ.2 x).2)
        ((integrable_const 1).sub hQ_int).integrableOn
    rw [integral_sub (integrable_const 1) hP_int.integrableOn,
      integral_sub (integrable_const 1) hQ_int.integrableOn] at hle
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hle
    linarith
  have h2 : (∫ x in sᶜ, ψ x ∂Q) ≤ ∫ x in sᶜ, ψ x ∂P :=
    integral_mono_measure hs.ge_on_compl (Eventually.of_forall fun x ↦ (hψ.2 x).1)
      hP_int.integrableOn
  have htv : dTV P Q = Q.real s - P.real s := by
    rw [dTV_eq_half_tvDist, hs.tvDist_eq, measureReal_compl hs.measurableSet,
      measureReal_compl hs.measurableSet, probReal_univ, probReal_univ]
    ring
  linarith

/-- Integral against a finite convex combination of probability measures. -/
private lemma integral_measureConvexHull_sum {S₀ : Type*} [MeasurableSpace S₀]
    {k : ℕ} {w : Fin k → ℝ} {P : Fin k → Measure S₀}
    (hw0 : ∀ i, 0 ≤ w i) (hP : ∀ i, IsProbabilityMeasure (P i))
    {φ : S₀ → ℝ} (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ x, φ x ∂(∑ i, ENNReal.ofReal (w i) • P i) = ∑ i, w i * ∫ x, φ x ∂(P i) := by
  rcases hφb with ⟨C, hC⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    let μ₁ : Measure S₀ := ∑ i : Fin m, ENNReal.ofReal (w i.castSucc) • P i.castSucc
    let μ₂ : Measure S₀ := ENNReal.ofReal (w (Fin.last m)) • P (Fin.last m)
    have hfin₁ : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      simp only [μ₁, sum_apply, smul_apply, smul_eq_mul]
      refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
      have := hP i.castSucc
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hfin₂ : IsFiniteMeasure μ₂ := by
      have := hP (Fin.last m)
      refine ⟨?_⟩
      simp only [μ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hint₁ : Integrable φ μ₁ :=
      Integrable.of_bound hφm.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
    have hint₂ : Integrable φ μ₂ :=
      Integrable.of_bound hφm.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
    rw [show (∑ i : Fin m, ENNReal.ofReal (w i.castSucc) • P i.castSucc) +
        ENNReal.ofReal (w (Fin.last m)) • P (Fin.last m) = μ₁ + μ₂ from rfl,
      integral_add_measure hint₁ hint₂,
      ih (fun i ↦ hw0 i.castSucc) (fun i ↦ hP i.castSucc)]
    congr 1
    simp only [μ₂, integral_smul_measure, ENNReal.toReal_ofReal (hw0 (Fin.last m)), smul_eq_mul]

/-- Riesz–Radon–Nikodym representation of a norm-$\le 1$ continuous linear functional on $L^1(\nu)$
over a finite measure space $(S_0, \nu)$: for every $\ell : L^1(\nu) \toL[\mathbb{R}] \mathbb{R}$
with $\|\ell\| \le 1$, there exists a measurable test function $\psi : S_0 \to [0, 1]$ such that
$\ell(f) = \int (2\psi - 1) f\,d\nu$ for all $f \in L^1(\nu)$. -/
private lemma exists_testFunction_of_dual_L1 {S₀ : Type*} [MeasurableSpace S₀]
    (ν : Measure S₀) [IsFiniteMeasure ν]
    (ℓ : StrongDual ℝ (Lp ℝ 1 ν)) (hℓ : ‖ℓ‖ ≤ 1) :
    ∃ ψ : S₀ → ℝ, IsTestFunction ψ ∧
      ∀ f : Lp ℝ 1 ν, ∫ x, (2 * ψ x - 1) * f x ∂ν = ℓ f := by
  let eSet : ∀ (s : Set S₀), MeasurableSet s → Lp ℝ 1 ν :=
    fun s hs ↦ indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ)
  have heSet_bound : ∀ (s : Set S₀) (hs : MeasurableSet s), |ℓ (eSet s hs)| ≤ ν.real s := by
    intro s hs
    calc |ℓ (eSet s hs)|
        = ‖ℓ (eSet s hs)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖eSet s hs‖ := ℓ.le_opNorm _
      _ ≤ 1 * (‖(1 : ℝ)‖ * ν.real s ^ (1 / (1 : ℝ≥0∞).toReal)) :=
          mul_le_mul hℓ norm_indicatorConstLp_le (norm_nonneg _) zero_le_one
      _ = ν.real s := by simp
  let mFun : ∀ s : Set S₀, MeasurableSet s → ℝ≥0∞ :=
    fun s hs ↦ ENNReal.ofReal ((ν.real s + ℓ (eSet s hs)) / 2)
  have hmFun_nonneg : ∀ (s : Set S₀) (hs : MeasurableSet s),
      0 ≤ (ν.real s + ℓ (eSet s hs)) / 2 := by
    intro s hs
    have := (abs_le.1 (heSet_bound s hs)).1
    linarith
  have hmFun_le : ∀ (s : Set S₀) (hs : MeasurableSet s), mFun s hs ≤ ν s := by
    intro s hs
    have h1 := (abs_le.1 (heSet_bound s hs)).2
    have h2 : (ν.real s + ℓ (eSet s hs)) / 2 ≤ ν.real s := by linarith
    calc mFun s hs
        ≤ ENNReal.ofReal (ν.real s) := ENNReal.ofReal_le_ofReal h2
      _ = ν s := ENNReal.ofReal_toReal (measure_ne_top ν s)
  have hm0 : mFun ∅ MeasurableSet.empty = 0 := by
    have he0 : eSet ∅ MeasurableSet.empty = 0 := indicatorConstLp_empty
    simp [mFun, he0]
  have hmU : ∀ ⦃A : ℕ → Set S₀⦄ (hA : ∀ i, MeasurableSet (A i)),
      Pairwise (Disjoint on A) →
      mFun (⋃ i, A i) (MeasurableSet.iUnion hA) = ∑' i, mFun (A i) (hA i) := by
    intro A hA hdisj
    let U := ⋃ i, A i
    have hU : MeasurableSet U := MeasurableSet.iUnion hA
    let B : ℕ → Set S₀ := fun N ↦ ⋃ i ∈ Finset.range N, A i
    have hB : ∀ N, MeasurableSet (B N) := fun N ↦ by
      classical
      exact Finset.measurableSet_biUnion _ fun i _ ↦ hA i
    have hmono : Monotone B := fun M N hMN ↦
      Set.biUnion_mono (Finset.range_mono hMN) fun _ _ ↦ subset_rfl
    have hBU : ⋃ N, B N = U := by
      ext x; simp only [U, B, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨N, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
    have hBN_all : ∀ N, B (N + 1) = B N ∪ A N := fun N ↦ by
      ext x
      simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hlt, hx⟩ | hx)
        · exact ⟨i, Nat.lt_succ_of_lt hlt, hx⟩
        · exact ⟨N, Nat.lt_succ_self N, hx⟩
    have hsum_eSet : ∀ N, eSet (B N) (hB N) = ∑ i ∈ Finset.range N, eSet (A i) (hA i) := by
      intro N
      induction N with
      | zero =>
        have hB0 : B 0 = ∅ := by simp [B]
        dsimp only [eSet]
        rw [Finset.sum_range_zero,
          ← indicatorConstLp_empty (p := 1) (μ := ν) (c := (1 : ℝ)),
          indicatorConstLp_inj (hB 0) _ MeasurableSet.empty _ one_ne_zero, hB0]
      | succ N ih =>
        have hdisjN : Disjoint (B N) (A N) := by
          simp only [B, Set.disjoint_iUnion_left, Finset.mem_range]
          intro i hi
          exact hdisj (ne_of_lt hi)
        have hunion : eSet (B (N + 1)) (hB (N + 1)) =
            eSet (B N) (hB N) + eSet (A N) (hA N) := by
          have h1 := indicatorConstLp_disjoint_union (μ := ν) (p := 1)
            (hB N) (hA N) (measure_ne_top ν _) (measure_ne_top ν _) hdisjN (1 : ℝ)
          have h2 : eSet (B (N + 1)) (hB (N + 1)) =
              indicatorConstLp 1 ((hB N).union (hA N)) (by finiteness) (1 : ℝ) := by
            rw [indicatorConstLp_inj (hB (N + 1)) _ ((hB N).union (hA N)) _ one_ne_zero,
              hBN_all N]
          exact h2.trans h1
        rw [hunion, ih, Finset.sum_range_succ]
    have htend_eSet : Tendsto (fun N ↦ eSet (B N) (hB N)) atTop (𝓝 (eSet U hU)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdiff_norm : ∀ N, ‖eSet (B N) (hB N) - eSet U hU‖ ≤ ν.real (U \ B N) := by
        intro N
        have hsub : B N ⊆ U := by rw [← hBU]; exact Set.subset_iUnion B N
        have hUeq : B N ∪ (U \ B N) = U := Set.union_sdiff_cancel hsub
        have hunion := indicatorConstLp_disjoint_union (μ := ν) (p := 1)
          (hB N) (hU.diff (hB N)) (measure_ne_top ν _) (measure_ne_top ν _)
          disjoint_sdiff_self_right (1 : ℝ)
        have hU_lp : eSet U hU =
            eSet (B N) (hB N) + eSet (U \ B N) (hU.diff (hB N)) := by
          have h2 : eSet U hU =
              indicatorConstLp 1 ((hB N).union (hU.diff (hB N))) (by finiteness) (1 : ℝ) := by
            rw [indicatorConstLp_inj hU _ ((hB N).union (hU.diff (hB N))) _ one_ne_zero, hUeq]
          exact h2.trans hunion
        rw [hU_lp, sub_add_cancel_left, norm_neg]
        calc ‖eSet (U \ B N) (hU.diff (hB N))‖
            ≤ ‖(1 : ℝ)‖ * ν.real (U \ B N) ^ (1 / (1 : ℝ≥0∞).toReal) := norm_indicatorConstLp_le
          _ = ν.real (U \ B N) := by simp
      have htend_meas : Tendsto (fun N ↦ ν (U \ B N)) atTop (𝓝 0) := by
        have hanti : Antitone (fun N ↦ U \ B N) :=
          fun _ _ hMN ↦ Set.sdiff_subset_sdiff_right (hmono hMN)
        have hinter : (⋂ N, U \ B N) = ∅ := by
          rw [← Set.sdiff_iUnion, hBU, Set.sdiff_self]
        have h0 : ν (⋂ N, U \ B N) = 0 := by simp [hinter]
        rw [← h0]
        exact tendsto_measure_iInter_atTop (fun N ↦ (hU.diff (hB N)).nullMeasurableSet)
          hanti ⟨0, measure_ne_top ν _⟩
      have htend_real : Tendsto (fun N ↦ ν.real (U \ B N)) atTop (𝓝 0) := by
        have hc : Tendsto (fun N ↦ (ν (U \ B N)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
        rw [ENNReal.toReal_zero] at hc
        exact hc
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_norm htend_real
    have htend_ℓ : Tendsto (fun N ↦ ℓ (eSet (B N) (hB N))) atTop (𝓝 (ℓ (eSet U hU))) :=
      (ℓ.continuous.tendsto _).comp htend_eSet
    have htend_ν : Tendsto (fun N ↦ ν.real (B N)) atTop (𝓝 (ν.real U)) := by
      have hm : Tendsto (fun N ↦ ν (B N)) atTop (𝓝 (ν U)) := by
        rw [← hBU]; exact tendsto_measure_iUnion_atTop hmono
      exact (ENNReal.tendsto_toReal (measure_ne_top ν U)).comp hm
    have hB_ν : ∀ N, ν.real (B N) = ∑ i ∈ Finset.range N, ν.real (A i) := by
      intro N
      induction N with
      | zero => simp [B]
      | succ N ih =>
        have hdisjN : Disjoint (B N) (A N) := by
          simp only [B, Set.disjoint_iUnion_left, Finset.mem_range]
          exact fun i hi ↦ hdisj (ne_of_lt hi)
        rw [hBN_all N,
          measureReal_union hdisjN (hA N) (measure_ne_top ν _) (measure_ne_top ν _),
          ih, Finset.sum_range_succ]
    have hpart : ∀ N,
        ∑ i ∈ Finset.range N, (ν.real (A i) + ℓ (eSet (A i) (hA i))) / 2 =
          (ν.real (B N) + ℓ (eSet (B N) (hB N))) / 2 := by
      intro N
      rw [hB_ν N, hsum_eSet N, map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    have hhasSum_real :
        HasSum (fun i ↦ (ν.real (A i) + ℓ (eSet (A i) (hA i))) / 2)
          ((ν.real U + ℓ (eSet U hU)) / 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ hmFun_nonneg (A i) (hA i)]
      simp_rw [hpart]
      exact (htend_ν.add htend_ℓ).div_const 2
    have hhasSum_enn :
        HasSum (fun i ↦ mFun (A i) (hA i)) (mFun U hU) := by
      rw [ENNReal.hasSum_iff_tendsto_nat]
      simp_rw [mFun, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hmFun_nonneg (A i) (hA i)]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hhasSum_real.tendsto_sum_nat
    exact hhasSum_enn.tsum_eq.symm
  let Λ : Measure S₀ := Measure.ofMeasurable mFun hm0 hmU
  have hΛ_le : Λ ≤ ν := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.ofMeasurable_apply s hs]
    exact hmFun_le s hs
  have hΛ_fin : IsFiniteMeasure Λ := isFiniteMeasure_of_le ν hΛ_le
  have hΛ_ac : Λ ≪ ν := Measure.absolutelyContinuous_of_le hΛ_le
  let ψ : S₀ → ℝ := fun x ↦ min 1 (Λ.rnDeriv ν x).toReal
  have hψ_meas : Measurable ψ :=
    measurable_const.min (Measure.measurable_rnDeriv Λ ν).ennreal_toReal
  have hψ_bounds : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left 1 _⟩
  have hψ_ae : ψ =ᵐ[ν] fun x ↦ (Λ.rnDeriv ν x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hΛ_le,
      Measure.rnDeriv_lt_top Λ ν] with x hle _
    have hle' : (Λ.rnDeriv ν x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    exact min_eq_right hle'
  refine ⟨ψ, ⟨hψ_meas, hψ_bounds⟩, ?_⟩
  have hφ_bdd : ∀ x, |2 * ψ x - 1| ≤ 1 := fun x ↦ by
    rw [abs_le]; constructor <;> linarith [(hψ_bounds x).1, (hψ_bounds x).2]
  have hset : ∀ (s : Set S₀) (hs : MeasurableSet s),
      ∫ x in s, (2 * ψ x - 1) ∂ν = ℓ (eSet s hs) := by
    intro s hs
    have hψ_set : ∫ x in s, ψ x ∂ν = Λ.real s := by
      rw [setIntegral_congr_ae hs (hψ_ae.mono fun x hx _ ↦ hx)]
      exact Measure.setIntegral_toReal_rnDeriv hΛ_ac s
    have hψ_int : IntegrableOn ψ s ν :=
      (Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bounds x).1]; exact (hψ_bounds x).2)).integrableOn
    have h2 : ∫ x in s, (2 * ψ x - 1) ∂ν = 2 * (∫ x in s, ψ x ∂ν) - ν.real s := by
      rw [integral_sub (hψ_int.const_mul 2) (integrable_const 1), integral_const_mul,
        setIntegral_const, smul_eq_mul, mul_one]
    have hΛs : Λ.real s = (ν.real s + ℓ (eSet s hs)) / 2 := by
      simp only [Λ, Measure.real, Measure.ofMeasurable_apply s hs, mFun]
      exact ENNReal.toReal_ofReal (hmFun_nonneg s hs)
    rw [h2, hψ_set, hΛs]
    ring
  let Lψ : Lp ℝ 1 ν →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x, (2 * ψ x - 1) * f x ∂ν
        map_add' := fun f g ↦ by
          have hf : Integrable (fun x ↦ (2 * ψ x - 1) * f x) ν :=
            ((Lp.memLp f).integrable le_rfl).bdd_mul
              (hψ_meas.const_mul 2 |>.sub measurable_const).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd x)
          have hg : Integrable (fun x ↦ (2 * ψ x - 1) * g x) ν :=
            ((Lp.memLp g).integrable le_rfl).bdd_mul
              (hψ_meas.const_mul 2 |>.sub measurable_const).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd x)
          have hae : (fun x ↦ (2 * ψ x - 1) * ((f + g : Lp ℝ 1 ν) x)) =ᵐ[ν]
              fun x ↦ (2 * ψ x - 1) * f x + (2 * ψ x - 1) * g x := by
            filter_upwards [Lp.coeFn_add f g] with x hx
            rw [hx, Pi.add_apply, mul_add]
          rw [integral_congr_ae hae, integral_add hf hg]
        map_smul' := fun c f ↦ by
          have hae : (fun x ↦ (2 * ψ x - 1) * ((c • f : Lp ℝ 1 ν) x)) =ᵐ[ν]
              fun x ↦ c * ((2 * ψ x - 1) * f x) := by
            filter_upwards [Lp.coeFn_smul c f] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]
            ring
          rw [integral_congr_ae hae, integral_const_mul]; simp }
      1
      (fun f ↦ by
        calc ‖∫ x, (2 * ψ x - 1) * f x ∂ν‖
            ≤ ∫ x, ‖(2 * ψ x - 1) * f x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖f x‖ ∂ν := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((Lp.memLp f).integrable le_rfl).norm (Eventually.of_forall fun x ↦ ?_)
              change ‖(2 * ψ x - 1) * f x‖ ≤ ‖f x‖
              rw [norm_mul, Real.norm_eq_abs (2 * ψ x - 1)]
              exact mul_le_of_le_one_left (norm_nonneg _) (hφ_bdd x)
          _ = 1 * ‖f‖ := by
              rw [one_mul, Lp.norm_def,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
                  (Lp.aestronglyMeasurable f)]
              simp only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
              rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Lp.aestronglyMeasurable f).norm]
              congr 1
              refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs])
  intro f
  change Lψ f = ℓ f
  refine Lp.induction (E := ℝ) (p := 1) (μ := ν) ENNReal.one_ne_top
    (motive := fun g ↦ Lψ g = ℓ g) ?_ ?_ (isClosed_eq Lψ.continuous ℓ.continuous) f
  · intro c s hs hνs
    have hsmul : (Lp.simpleFunc.indicatorConst 1 hs hνs.ne c : Lp ℝ 1 ν) =
        c • eSet s hs := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      ext1
      filter_upwards [
          indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hνs.ne) (c := c),
          Lp.coeFn_smul c (eSet s hs),
          indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top ν s) (c := (1 : ℝ))]
        with x hx1 hx2 hx3
      change indicatorConstLp 1 hs hνs.ne c x = (c • eSet s hs : Lp ℝ 1 ν) x
      rw [hx1, hx2, Pi.smul_apply]
      dsimp only [eSet]
      rw [hx3]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [hsmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    change ∫ x, (2 * ψ x - 1) * (eSet s hs x) ∂ν = ℓ (eSet s hs)
    have hae : (fun x ↦ (2 * ψ x - 1) * (eSet s hs x)) =ᵐ[ν]
        s.indicator (fun x ↦ 2 * ψ x - 1) := by
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs)
        (hμs := measure_ne_top ν s) (c := (1 : ℝ))] with x hx
      change (2 * ψ x - 1) * (indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ) x) =
        s.indicator (fun x ↦ 2 * ψ x - 1) x
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [integral_congr_ae hae, integral_indicator hs, hset s hs]
  · intro u v _ _ _ hLu hLv
    rw [map_add, map_add, hLu, hLv]

/-- **Lemma 1 (`lemma:size-power-TV-distance`, `article.tex:1573–1577`, Kraft 1955)**:
Let $\mathcal{P}$ and $\mathcal{Q}$ be two nonempty families of probability measures on a
measurable space $(S_0, \mathcal{A})$, both dominated by a $\sigma$-finite measure $\mu$, and let
$\widetilde{\mathcal{P}}$ and $\widetilde{\mathcal{Q}}$ denote their closed convex hulls in total
variation distance. Then
\[
  \inf_{\psi : S_0 \to [0, 1]} \sup_{P \in \mathcal{P},\, Q \in \mathcal{Q}}
    \left(\int \psi\,dP + \int (1 - \psi)\,dQ\right)
  = 1 - \inf_{P \in \widetilde{\mathcal{P}},\, Q \in \widetilde{\mathcal{Q}}} d_{\mathrm{TV}}(P, Q).
\] -/
theorem lemma1_size_power_tv_distance {S₀ : Type*} [MeasurableSpace S₀]
    {Pset Qset : Set (Measure S₀)} (hPne : Pset.Nonempty) (hQne : Qset.Nonempty)
    (hPprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hQprob : ∀ Q ∈ Qset, IsProbabilityMeasure Q)
    (μ : Measure S₀) [SigmaFinite μ]
    (hPac : ∀ P ∈ Pset, P ≪ μ) (hQac : ∀ Q ∈ Qset, Q ≪ μ) :
    (⨅ ψ : {ψ : S₀ → ℝ // IsTestFunction ψ},
      ⨆ (P : Pset) (Q : Qset), ((∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1)) =
      1 - ⨅ (P : tvClosedConvexHull Pset) (Q : tvClosedConvexHull Qset), dTV P.1 Q.1 := by
  let risk : {ψ : S₀ → ℝ // IsTestFunction ψ} → ℝ := fun ψ ↦
    ⨆ (P : Pset) (Q : Qset), ((∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1)
  let δ : ℝ := ⨅ (P : tvClosedConvexHull Pset) (Q : tvClosedConvexHull Qset), dTV P.1 Q.1
  change (⨅ ψ : {ψ : S₀ → ℝ // IsTestFunction ψ}, risk ψ) = 1 - δ
  let ψ0 : {ψ : S₀ → ℝ // IsTestFunction ψ} :=
    ⟨fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hne_test : Nonempty {ψ : S₀ → ℝ // IsTestFunction ψ} := ⟨ψ0⟩
  have hne_P : Nonempty Pset := hPne.to_subtype
  have hne_Q : Nonempty Qset := hQne.to_subtype
  have hne_hullP : Nonempty (tvClosedConvexHull Pset) := by
    rcases hPne with ⟨P₀, hP₀⟩
    exact ⟨⟨P₀, subset_tvClosedConvexHull hPprob hP₀⟩⟩
  have hne_hullQ : Nonempty (tvClosedConvexHull Qset) := by
    rcases hQne with ⟨Q₀, hQ₀⟩
    exact ⟨⟨Q₀, subset_tvClosedConvexHull hQprob hQ₀⟩⟩
  have hrisk_bounds : ∀ (ψ : {ψ : S₀ → ℝ // IsTestFunction ψ}) (P : Pset) (Q : Qset),
      0 ≤ (∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1 ∧
        (∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1 ≤ 2 := by
    intro ψ P Q
    have := hPprob P.1 P.2; have := hQprob Q.1 Q.2
    have h0P : 0 ≤ ∫ x, ψ.1 x ∂P.1 := integral_nonneg fun x ↦ (ψ.2.2 x).1
    have h0Q : 0 ≤ ∫ x, (1 - ψ.1 x) ∂Q.1 := integral_nonneg fun x ↦ sub_nonneg.2 (ψ.2.2 x).2
    have h1P : ∫ x, ψ.1 x ∂P.1 ≤ 1 := by
      calc ∫ x, ψ.1 x ∂P.1 ≤ ∫ _, (1 : ℝ) ∂P.1 :=
            integral_mono_of_nonneg (Eventually.of_forall fun x ↦ (ψ.2.2 x).1)
              (integrable_const 1) (Eventually.of_forall fun x ↦ (ψ.2.2 x).2)
        _ = 1 := by simp
    have h1Q : ∫ x, (1 - ψ.1 x) ∂Q.1 ≤ 1 := by
      calc ∫ x, (1 - ψ.1 x) ∂Q.1 ≤ ∫ _, (1 : ℝ) ∂Q.1 :=
            integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sub_nonneg.2 (ψ.2.2 x).2)
              (integrable_const 1) (Eventually.of_forall fun x ↦ by linarith [(ψ.2.2 x).1])
        _ = 1 := by simp
    exact ⟨by linarith, by linarith⟩
  have hbdd_Q : ∀ (ψ : {ψ : S₀ → ℝ // IsTestFunction ψ}) (P : Pset),
      BddAbove (Set.range fun Q : Qset ↦ ((∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1)) := by
    intro ψ P
    refine ⟨2, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact (hrisk_bounds ψ P Q).2
  have hbdd_P : ∀ (ψ : {ψ : S₀ → ℝ // IsTestFunction ψ}),
      BddAbove (Set.range fun P : Pset ↦
        ⨆ Q : Qset, ((∫ x, ψ.1 x ∂P.1) + ∫ x, (1 - ψ.1 x) ∂Q.1)) := by
    intro ψ
    refine ⟨2, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact ciSup_le fun Q ↦ (hrisk_bounds ψ P Q).2
  have hrisk_nonneg : ∀ ψ : {ψ : S₀ → ℝ // IsTestFunction ψ}, 0 ≤ risk ψ := by
    intro ψ
    obtain ⟨P₀⟩ := hne_P; obtain ⟨Q₀⟩ := hne_Q
    refine le_trans (hrisk_bounds ψ P₀ Q₀).1 ?_
    exact le_ciSup_of_le (hbdd_P ψ) P₀ (le_ciSup_of_le (hbdd_Q ψ P₀) Q₀ le_rfl)
  have hbdd_test : BddBelow (Set.range risk) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hrisk_nonneg ψ
  have hbdd_tvQ : ∀ P : tvClosedConvexHull Pset,
      BddBelow (Set.range fun Q : tvClosedConvexHull Qset ↦ dTV P.1 Q.1) := by
    intro P
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have := P.2.1; have := Q.2.1
    exact dTV_nonneg P.1 Q.1
  have hbdd_tvP : BddBelow (Set.range fun P : tvClosedConvexHull Pset ↦
      ⨅ Q : tvClosedConvexHull Qset, dTV P.1 Q.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, rfl⟩
    refine le_ciInf fun Q ↦ ?_
    have := P.2.1; have := Q.2.1
    exact dTV_nonneg P.1 Q.1
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    by_cases hδε : δ ≤ ε / 2
    · have hrisk0 : risk ψ0 ≤ 1 := by
        refine ciSup_le fun P ↦ ciSup_le fun Q ↦ ?_
        have := hPprob P.1 P.2; have := hQprob Q.1 Q.2
        simp [ψ0]
      have hinf_le : (⨅ ψ, risk ψ) ≤ risk ψ0 := ciInf_le hbdd_test ψ0
      linarith
    · push Not at hδε
      let r : ℝ := δ - ε / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith
      rcases exists_isFiniteMeasure_absolutelyContinuous (μ := μ) with ⟨ν, hνfin, hμν, _⟩
      let _ : IsFiniteMeasure ν := hνfin
      have hmemLp_rn : ∀ (M : Measure S₀), IsProbabilityMeasure M →
          MemLp (fun x ↦ (M.rnDeriv ν x).toReal) 1 ν := fun M hM ↦ by
        let _ : IsProbabilityMeasure M := hM
        exact memLp_one_iff_integrable.2 (Measure.integrable_toReal_rnDeriv (μ := M) (ν := ν))
      let densLp : ∀ (M : Measure S₀), IsProbabilityMeasure M → Lp ℝ 1 ν := fun M hM ↦
        (hmemLp_rn M hM).toLp (fun x ↦ (M.rnDeriv ν x).toReal)
      let D : Set (Lp ℝ 1 ν) :=
        {g | ∃ (P : Pset) (Q : Qset),
          g = densLp Q.1 (hQprob Q.1 Q.2) - densLp P.1 (hPprob P.1 P.2)}
      let K : Set (Lp ℝ 1 ν) := convexHull ℝ D
      have hDne : D.Nonempty := by
        obtain ⟨P₀⟩ := hne_P; obtain ⟨Q₀⟩ := hne_Q
        exact ⟨_, P₀, Q₀, rfl⟩
      have hK_norm : ∀ g ∈ K, 2 * δ ≤ ‖g‖ := by
        intro g hg
        dsimp only [K] at hg
        rw [_root_.convexHull_eq] at hg
        rcases hg with ⟨ι, t, w, z, hw0, hw1, hzD, rfl⟩
        classical
        have hne_t : t.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem, Finset.sum_empty] at hw1
          exact zero_ne_one hw1
        let e := t.equivFin
        let k := t.card
        have hk : 0 < k := Finset.card_pos.2 hne_t
        have hPQ : ∀ i : Fin k, ∃ (P : Pset) (Q : Qset),
            z (e.symm i) = densLp Q.1 (hQprob Q.1 Q.2) - densLp P.1 (hPprob P.1 P.2) :=
          fun i ↦ hzD (e.symm i) (e.symm i).2
        choose Pf Qf hz_eq using hPQ
        let wf : Fin k → ℝ := fun i ↦ w (e.symm i)
        have hwf0 : ∀ i, 0 ≤ wf i := fun i ↦ hw0 _ (e.symm i).2
        have hwf1 : ∑ i, wf i = 1 := by
          rw [← e.sum_comp]
          dsimp only [wf]
          simp only [Equiv.symm_apply_apply]
          rw [Finset.univ_eq_attach, Finset.sum_attach t w]
          exact hw1
        let Pmix : Measure S₀ := ∑ i, ENNReal.ofReal (wf i) • (Pf i).1
        let Qmix : Measure S₀ := ∑ i, ENNReal.ofReal (wf i) • (Qf i).1
        have hPmix_mem : Pmix ∈ tvClosedConvexHull Pset :=
          measureConvexHull_subset_tvClosedConvexHull hPprob
            ⟨k, hk, wf, fun i ↦ (Pf i).1, hwf0, hwf1, fun i ↦ (Pf i).2, rfl⟩
        have hQmix_mem : Qmix ∈ tvClosedConvexHull Qset :=
          measureConvexHull_subset_tvClosedConvexHull hQprob
            ⟨k, hk, wf, fun i ↦ (Qf i).1, hwf0, hwf1, fun i ↦ (Qf i).2, rfl⟩
        have hPmix_prob : IsProbabilityMeasure Pmix := hPmix_mem.1
        have hQmix_prob : IsProbabilityMeasure Qmix := hQmix_mem.1
        have hδ_le : δ ≤ dTV Pmix Qmix :=
          ciInf_le_of_le hbdd_tvP ⟨Pmix, hPmix_mem⟩
            (ciInf_le (hbdd_tvQ ⟨Pmix, hPmix_mem⟩) ⟨Qmix, hQmix_mem⟩)
        have hsum_eq : t.centerMass w z = ∑ i : Fin k, wf i •
            (densLp (Qf i).1 (hQprob (Qf i).1 (Qf i).2) -
              densLp (Pf i).1 (hPprob (Pf i).1 (Pf i).2)) := by
          rw [Finset.centerMass, hw1, inv_one, one_smul, ← e.sum_comp, Finset.univ_eq_attach,
            ← Finset.sum_attach t (fun i ↦ w i • z i)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [wf]
          rw [e.symm_apply_apply, ← hz_eq (e x), e.symm_apply_apply]
        rcases exists_isHahnDecomposition Pmix Qmix with ⟨s, hs⟩
        have htv_eq : 2 * dTV Pmix Qmix =
            (Qmix.real s - Pmix.real s) + (Pmix.real sᶜ - Qmix.real sᶜ) := by
          rw [dTV_eq_half_tvDist, hs.tvDist_eq]; ring
        let h_fn : Fin k → S₀ → ℝ := fun i x ↦
          (((Qf i).1).rnDeriv ν x).toReal - (((Pf i).1).rnDeriv ν x).toReal
        have hg_ae : ⇑(t.centerMass w z) =ᵐ[ν] fun x ↦ ∑ i : Fin k, wf i * h_fn i x := by
          rw [hsum_eq]
          have hcoe : ∀ (m : ℕ) (f : Fin m → Lp ℝ 1 ν),
              ⇑(∑ j : Fin m, f j) =ᵐ[ν] fun x ↦ ∑ j : Fin m, f j x := by
            intro m
            induction m with
            | zero =>
              intro _
              exact (Lp.coeFn_zero ℝ 1 ν).mono fun _ hx ↦ hx
            | succ m ih =>
              intro f
              rw [Fin.sum_univ_castSucc]
              filter_upwards [Lp.coeFn_add (∑ j : Fin m, f j.castSucc) (f (Fin.last m)),
                ih (fun j ↦ f j.castSucc)] with x hx1 hx2
              rw [hx1, Pi.add_apply, hx2, Fin.sum_univ_castSucc]
          filter_upwards [hcoe k (fun i ↦ wf i •
              (densLp (Qf i).1 (hQprob (Qf i).1 (Qf i).2) -
                densLp (Pf i).1 (hPprob (Pf i).1 (Pf i).2))),
            eventually_all.2 fun i : Fin k ↦
              Lp.coeFn_smul (wf i)
                (densLp (Qf i).1 (hQprob (Qf i).1 (Qf i).2) -
                  densLp (Pf i).1 (hPprob (Pf i).1 (Pf i).2)),
            eventually_all.2 fun i : Fin k ↦
              Lp.coeFn_sub (densLp (Qf i).1 (hQprob (Qf i).1 (Qf i).2))
                (densLp (Pf i).1 (hPprob (Pf i).1 (Pf i).2)),
            eventually_all.2 fun i : Fin k ↦
              MemLp.coeFn_toLp (hmemLp_rn (Qf i).1 (hQprob (Qf i).1 (Qf i).2)),
            eventually_all.2 fun i : Fin k ↦
              MemLp.coeFn_toLp (hmemLp_rn (Pf i).1 (hPprob (Pf i).1 (Pf i).2))]
            with x h1 h2 h3 h4 h5
          rw [h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h2 i, Pi.smul_apply, smul_eq_mul, h3 i, Pi.sub_apply, h4 i, h5 i]
        have hset_mix : ∀ (A : Set S₀), MeasurableSet A →
            ∫ x in A, (∑ i : Fin k, wf i * h_fn i x) ∂ν = Qmix.real A - Pmix.real A := by
          intro A hA
          have hint_i : ∀ i : Fin k, IntegrableOn (fun x ↦ wf i * h_fn i x) A ν := fun i ↦ by
            have := hQprob (Qf i).1 (Qf i).2; have := hPprob (Pf i).1 (Pf i).2
            exact (((Measure.integrable_toReal_rnDeriv (μ := (Qf i).1) (ν := ν)).sub
              (Measure.integrable_toReal_rnDeriv (μ := (Pf i).1) (ν := ν))).const_mul
              (wf i)).integrableOn
          rw [integral_finsetSum _ fun i _ ↦ hint_i i]
          have hQi : ∀ i : Fin k, ∫ x in A, wf i * h_fn i x ∂ν =
              wf i * (((Qf i).1).real A - ((Pf i).1).real A) := by
            intro i
            have := hQprob (Qf i).1 (Qf i).2; have := hPprob (Pf i).1 (Pf i).2
            rw [integral_const_mul, integral_sub
              (Measure.integrable_toReal_rnDeriv (μ := (Qf i).1) (ν := ν)).integrableOn
              (Measure.integrable_toReal_rnDeriv (μ := (Pf i).1) (ν := ν)).integrableOn,
              Measure.setIntegral_toReal_rnDeriv ((hQac (Qf i).1 (Qf i).2).trans hμν) A,
              Measure.setIntegral_toReal_rnDeriv ((hPac (Pf i).1 (Pf i).2).trans hμν) A]
          simp_rw [hQi, mul_sub, Finset.sum_sub_distrib]
          have hP_eval : Pmix.real A = ∑ i : Fin k, wf i * ((Pf i).1).real A := by
            have := integral_measureConvexHull_sum hwf0
              (fun i ↦ hPprob (Pf i).1 (Pf i).2)
              (φ := A.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hA)
              ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
            simpa [Pmix, integral_indicator_const, hA, Measure.real] using this
          have hQ_eval : Qmix.real A = ∑ i : Fin k, wf i * ((Qf i).1).real A := by
            have := integral_measureConvexHull_sum hwf0
              (fun i ↦ hQprob (Qf i).1 (Qf i).2)
              (φ := A.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hA)
              ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
            simpa [Qmix, integral_indicator_const, hA, Measure.real] using this
          rw [hP_eval, hQ_eval]
        have hnorm_eq : ‖t.centerMass w z‖ = ∫ x, |∑ i : Fin k, wf i * h_fn i x| ∂ν := by
          rw [Lp.norm_def,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
              (Lp.aestronglyMeasurable _)]
          simp only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
          have hint_abs : Integrable (fun x ↦ |∑ i : Fin k, wf i * h_fn i x|) ν :=
            ((Lp.memLp (t.centerMass w z)).integrable le_rfl).norm.congr
              (hg_ae.mono fun x hx ↦ by simp [hx])
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
            hint_abs.aestronglyMeasurable]
          congr 1
          refine lintegral_congr_ae (hg_ae.mono fun x hx ↦ ?_)
          simp only [hx, Real.eNorm_eq_ofReal_abs]
        have hint_sum : Integrable (fun x ↦ ∑ i : Fin k, wf i * h_fn i x) ν :=
          ((Lp.memLp (t.centerMass w z)).integrable le_rfl).congr hg_ae
        calc 2 * δ
            ≤ 2 * dTV Pmix Qmix := by linarith
          _ = (Qmix.real s - Pmix.real s) + (Pmix.real sᶜ - Qmix.real sᶜ) := htv_eq
          _ = (∫ x in s, (∑ i : Fin k, wf i * h_fn i x) ∂ν) +
              (-∫ x in sᶜ, (∑ i : Fin k, wf i * h_fn i x) ∂ν) := by
              rw [hset_mix s hs.measurableSet, hset_mix sᶜ hs.measurableSet.compl]; ring
          _ ≤ (∫ x in s, |∑ i : Fin k, wf i * h_fn i x| ∂ν) +
              (∫ x in sᶜ, |∑ i : Fin k, wf i * h_fn i x| ∂ν) := by
              refine add_le_add ?_ ?_
              · exact le_trans (le_abs_self _) abs_integral_le_integral_abs
              · exact le_trans (neg_le_abs _) abs_integral_le_integral_abs
          _ = ∫ x, |∑ i : Fin k, wf i * h_fn i x| ∂ν :=
              integral_add_compl hs.measurableSet hint_sum.abs
          _ = ‖t.centerMass w z‖ := hnorm_eq.symm
      have hdisj : Disjoint (Metric.ball (0 : Lp ℝ 1 ν) (2 * r)) K := by
        rw [Set.disjoint_left]
        intro g hgB hgK
        rw [Metric.mem_ball, dist_zero_right] at hgB
        have := hK_norm g hgK
        dsimp only [r] at hgB
        linarith
      rcases geometric_hahn_banach_open (convex_ball (0 : Lp ℝ 1 ν) (2 * r))
        Metric.isOpen_ball (convex_convexHull ℝ D) hdisj with ⟨ℓ, u, hℓB, hℓK⟩
      have hu_pos : 0 < u := by
        have h0B : (0 : Lp ℝ 1 ν) ∈ Metric.ball (0 : Lp ℝ 1 ν) (2 * r) :=
          Metric.mem_ball_self (by positivity)
        simpa using hℓB 0 h0B
      have hℓ_ne : ‖ℓ‖ ≠ 0 := by
        intro h0
        rw [norm_eq_zero] at h0
        rcases hDne with ⟨g₀, hg₀⟩
        have := hℓK g₀ (subset_convexHull ℝ D hg₀)
        simp [h0] at this
        linarith
      have hℓ_pos : 0 < ‖ℓ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hℓ_ne)
      have h2r_le : 2 * r * ‖ℓ‖ ≤ u := by
        rw [mul_comm (2 * r), ← le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
        by_cases hg0 : ‖g‖ = 0
        · simp [norm_eq_zero.1 hg0]
        · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
          rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
          by_cases hℓg0 : |ℓ g| = 0
          · rw [hℓg0, zero_mul]; positivity
          · have hℓg_pos : 0 < |ℓ g| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hℓg0)
            refine le_of_forall_pos_lt_add fun η hη ↦ ?_
            let ξ : ℝ := min r (η / (2 * |ℓ g|))
            have hξ_pos : 0 < ξ := lt_min hr_pos (by positivity)
            have hξ_le_r : ξ ≤ r := min_le_left _ _
            have hξ_le_η : ξ ≤ η / (2 * |ℓ g|) := min_le_right _ _
            let t : ℝ := 2 * r - ξ
            have ht_pos : 0 < t := by dsimp [t]; linarith
            have ht_lt : t < 2 * r := by dsimp [t]; linarith
            let s : ℝ := if 0 ≤ ℓ g then 1 else -1
            have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
            have hs_mul : s * ℓ g = |ℓ g| := by
              dsimp [s]
              split_ifs with hpos
              · rw [one_mul, abs_of_nonneg hpos]
              · push Not at hpos; rw [neg_one_mul, abs_of_neg hpos]
            let a : Lp ℝ 1 ν := (s * (t / ‖g‖)) • g
            have haB : a ∈ Metric.ball (0 : Lp ℝ 1 ν) (2 * r) := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
                hs_abs, one_mul, abs_of_pos (div_pos ht_pos hg_pos), div_mul_cancel₀ _ hg0]
              exact ht_lt
            have hlt_u : ℓ a < u := hℓB a haB
            have hℓa_eq : ℓ a = (t * |ℓ g|) / ‖g‖ := by
              dsimp [a]
              rw [map_smul, smul_eq_mul, ← hs_mul]
              ring
            rw [hℓa_eq, div_lt_iff₀ hg_pos] at hlt_u
            have hξ_mul : ξ * |ℓ g| ≤ η / 2 := by
              calc ξ * |ℓ g| ≤ (η / (2 * |ℓ g|)) * |ℓ g| :=
                    mul_le_mul_of_nonneg_right hξ_le_η (le_of_lt hℓg_pos)
                _ = η / 2 := by field_simp [ne_of_gt hℓg_pos]
            have hsplit : |ℓ g| * (2 * r) = t * |ℓ g| + ξ * |ℓ g| := by dsimp [t]; ring
            linarith
      let ℓ_tilde : StrongDual ℝ (Lp ℝ 1 ν) := (‖ℓ‖⁻¹) • ℓ
      have hℓ_tilde_norm : ‖ℓ_tilde‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hℓ_pos), inv_mul_cancel₀ hℓ_ne]
      rcases exists_testFunction_of_dual_L1 ν ℓ_tilde hℓ_tilde_norm with ⟨ψ, hψ_test, hψ_rep⟩
      have hrisk_ψ : risk ⟨ψ, hψ_test⟩ ≤ 1 - r := by
        refine ciSup_le fun P ↦ ciSup_le fun Q ↦ ?_
        have hPp := hPprob P.1 P.2; have hQp := hQprob Q.1 Q.2
        have hPac' : P.1 ≪ ν := (hPac P.1 P.2).trans hμν
        have hQac' : Q.1 ≪ ν := (hQac Q.1 Q.2).trans hμν
        let diffLp : Lp ℝ 1 ν := densLp Q.1 hQp - densLp P.1 hPp
        have hgD : diffLp ∈ K := subset_convexHull ℝ D ⟨P, Q, rfl⟩
        have hℓ_ge : 2 * r ≤ ℓ_tilde diffLp := by
          dsimp [ℓ_tilde]
          calc 2 * r
              = (2 * r * ‖ℓ‖) / ‖ℓ‖ := by rw [mul_div_cancel_right₀ _ hℓ_ne]
            _ ≤ u / ‖ℓ‖ := div_le_div_of_nonneg_right h2r_le (le_of_lt hℓ_pos)
            _ ≤ ℓ diffLp / ‖ℓ‖ :=
                div_le_div_of_nonneg_right (hℓK _ hgD) (le_of_lt hℓ_pos)
            _ = ‖ℓ‖⁻¹ * ℓ diffLp := by ring
        have hrep := hψ_rep diffLp
        have hφ_meas : Measurable fun x ↦ 2 * ψ x - 1 :=
          (hψ_test.1.const_mul 2).sub measurable_const
        have hφ_bdd : ∀ x, |2 * ψ x - 1| ≤ 1 := fun x ↦ by
          rw [abs_le]; constructor <;> linarith [(hψ_test.2 x).1, (hψ_test.2 x).2]
        have hae_sub : (fun x ↦ (2 * ψ x - 1) * (diffLp x)) =ᵐ[ν]
            fun x ↦ (Q.1.rnDeriv ν x).toReal * (2 * ψ x - 1) -
              (P.1.rnDeriv ν x).toReal * (2 * ψ x - 1) := by
          filter_upwards [Lp.coeFn_sub (densLp Q.1 hQp) (densLp P.1 hPp),
            MemLp.coeFn_toLp (hmemLp_rn Q.1 hQp),
            MemLp.coeFn_toLp (hmemLp_rn P.1 hPp)] with x h1 h2 h3
          change (2 * ψ x - 1) * ((densLp Q.1 hQp - densLp P.1 hPp : Lp ℝ 1 ν) x) = _
          rw [h1, Pi.sub_apply, h2, h3]; ring
        have hintQ : Integrable (fun x ↦ (Q.1.rnDeriv ν x).toReal * (2 * ψ x - 1)) ν := by
          have h := (Measure.integrable_toReal_rnDeriv (μ := Q.1) (ν := ν)).bdd_mul
            hφ_meas.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd x)
          exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
        have hintP : Integrable (fun x ↦ (P.1.rnDeriv ν x).toReal * (2 * ψ x - 1)) ν := by
          have h := (Measure.integrable_toReal_rnDeriv (μ := P.1) (ν := ν)).bdd_mul
            hφ_meas.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd x)
          exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
        have hψQ_int : Integrable ψ Q.1 :=
          Integrable.of_bound hψ_test.1.aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hψ_test.2 x).1]
              exact (hψ_test.2 x).2)
        have hψP_int : Integrable ψ P.1 :=
          Integrable.of_bound hψ_test.1.aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hψ_test.2 x).1]
              exact (hψ_test.2 x).2)
        have hint_diff : ∫ x, (2 * ψ x - 1) * (diffLp x) ∂ν =
            2 * ((∫ x, ψ x ∂Q.1) - ∫ x, ψ x ∂P.1) := by
          rw [integral_congr_ae hae_sub, integral_sub hintQ hintP,
            integral_toReal_rnDeriv_mul hQac', integral_toReal_rnDeriv_mul hPac',
            integral_sub (hψQ_int.const_mul 2) (integrable_const 1),
            integral_sub (hψP_int.const_mul 2) (integrable_const 1),
            integral_const_mul, integral_const_mul]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          ring
        have h1sub : ∫ x, (1 - ψ x) ∂Q.1 = 1 - ∫ x, ψ x ∂Q.1 := by
          rw [integral_sub (integrable_const 1) hψQ_int]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        dsimp only
        rw [h1sub]
        linarith
      have hinf_le : (⨅ ψ', risk ψ') ≤ risk ⟨ψ, hψ_test⟩ := ciInf_le hbdd_test ⟨ψ, hψ_test⟩
      dsimp [r] at hrisk_ψ
      linarith
  · refine le_ciInf fun ψ ↦ ?_
    suffices h : 1 - risk ψ ≤ δ by linarith
    refine le_ciInf fun P ↦ le_ciInf fun Q ↦ ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rcases P.2.2 (ε / 3) (by positivity) with ⟨P', hP'c, hPP'⟩
    rcases Q.2.2 (ε / 3) (by positivity) with ⟨Q', hQ'c, hQQ'⟩
    have hP'prob : IsProbabilityMeasure P' :=
      isProbabilityMeasure_of_mem_measureConvexHull hPprob hP'c
    have hQ'prob : IsProbabilityMeasure Q' :=
      isProbabilityMeasure_of_mem_measureConvexHull hQprob hQ'c
    have := P.2.1; have := Q.2.1
    have hconv_le : (∫ x, ψ.1 x ∂P') + (∫ x, (1 - ψ.1 x) ∂Q') ≤ risk ψ := by
      rcases hP'c with ⟨k₁, _, w₁, Pf, hw₁0, hw₁1, hPf, rfl⟩
      rcases hQ'c with ⟨k₂, _, w₂, Qf, hw₂0, hw₂1, hQf, rfl⟩
      rw [integral_measureConvexHull_sum hw₁0 (fun i ↦ hPprob _ (hPf i)) ψ.2.1
          ⟨1, fun x ↦ by rw [abs_of_nonneg (ψ.2.2 x).1]; exact (ψ.2.2 x).2⟩,
        integral_measureConvexHull_sum (φ := fun x ↦ (1 : ℝ) - ψ.1 x) hw₂0
          (fun j ↦ hQprob _ (hQf j)) (measurable_const.sub ψ.2.1)
          ⟨1, fun x ↦ by
            rw [abs_of_nonneg (sub_nonneg.2 (ψ.2.2 x).2)]; linarith [(ψ.2.2 x).1]⟩]
      have hcell : ∀ i j,
          (∫ x, ψ.1 x ∂(Pf i)) + (∫ x, (1 - ψ.1 x) ∂(Qf j)) ≤ risk ψ := fun i j ↦
        le_ciSup_of_le (hbdd_P ψ) ⟨Pf i, hPf i⟩
          (le_ciSup_of_le (hbdd_Q ψ ⟨Pf i, hPf i⟩) ⟨Qf j, hQf j⟩ le_rfl)
      calc (∑ i, w₁ i * ∫ x, ψ.1 x ∂(Pf i)) + ∑ j, w₂ j * ∫ x, (1 - ψ.1 x) ∂(Qf j)
          = (∑ i, w₁ i * ∫ x, ψ.1 x ∂(Pf i)) * (∑ j, w₂ j) +
              (∑ i, w₁ i) * ∑ j, w₂ j * ∫ x, (1 - ψ.1 x) ∂(Qf j) := by
              rw [hw₁1, hw₂1, mul_one, one_mul]
        _ = ∑ i, ∑ j, w₁ i * w₂ j *
              ((∫ x, ψ.1 x ∂(Pf i)) + ∫ x, (1 - ψ.1 x) ∂(Qf j)) := by
              have hL : (∑ i, w₁ i * ∫ x, ψ.1 x ∂(Pf i)) * (∑ j, w₂ j) =
                  ∑ i, ∑ j, w₁ i * w₂ j * ∫ x, ψ.1 x ∂(Pf i) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              have hR : (∑ i, w₁ i) * ∑ j, w₂ j * ∫ x, (1 - ψ.1 x) ∂(Qf j) =
                  ∑ i, ∑ j, w₁ i * w₂ j * ∫ x, (1 - ψ.1 x) ∂(Qf j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hL, hR, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i, ∑ j, w₁ i * w₂ j * risk ψ :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hcell i j) (mul_nonneg (hw₁0 i) (hw₂0 j))
        _ = (∑ i, w₁ i) * (∑ j, w₂ j) * risk ψ := by
              calc ∑ i, ∑ j, w₁ i * w₂ j * risk ψ
                  = ∑ i, w₁ i * ((∑ j, w₂ j) * risk ψ) :=
                    Finset.sum_congr rfl fun i _ ↦ by
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ by ring
                _ = (∑ i, w₁ i) * ((∑ j, w₂ j) * risk ψ) := (Finset.sum_mul _ _ _).symm
                _ = (∑ i, w₁ i) * (∑ j, w₂ j) * risk ψ := (mul_assoc _ _ _).symm
        _ = risk ψ := by rw [hw₁1, hw₂1, one_mul, one_mul]
    have hψQ'_int : Integrable ψ.1 Q' :=
      Integrable.of_bound ψ.2.1.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (ψ.2.2 x).1]; exact (ψ.2.2 x).2)
    have h1sub : ∫ x, (1 - ψ.1 x) ∂Q' = 1 - ∫ x, ψ.1 x ∂Q' := by
      rw [integral_sub (integrable_const 1) hψQ'_int]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hd_le : (∫ x, ψ.1 x ∂Q') - (∫ x, ψ.1 x ∂P') ≤ dTV P' Q' :=
      integral_sub_le_dTV P' Q' ψ.2
    have htri : dTV P' Q' ≤ dTV P.1 P' + dTV P.1 Q.1 + dTV Q.1 Q' := by
      simp only [dTV_eq_half_tvDist]
      have h1 := MeasureTheory.tvDist_triangle P' P.1 Q.1
      have h2 := MeasureTheory.tvDist_triangle P' Q.1 Q'
      rw [MeasureTheory.tvDist_comm P' P.1] at h1
      linarith
    linarith

/-- **Lemma 1, Power–Size Inequality (`article.tex:1578–1581`)**: For any measurable test
$\psi : S_0 \to [0, 1]$ of size $\le \alpha$ over $\mathcal{P}$, any $P' \in
\widetilde{\mathcal{P}}$, and any alternative probability measure $Q$,
$\mathrm{rejectionProb}\;Q\;\psi \le \alpha + d_{\mathrm{TV}}(P', Q)$ (and against a family
$\mathcal{Q}$, $\inf_{Q \in \mathcal{Q}} \beta(Q) \le \alpha +
\inf_{P' \in \widetilde{\mathcal{P}}, Q' \in \widetilde{\mathcal{Q}}} d_{\mathrm{TV}}(P', Q')$). -/
theorem lemma1_power_le_size_add_tv {S₀ : Type*} [MeasurableSpace S₀]
    {Pset : Set (Measure S₀)} (hPprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {ψ : S₀ → ℝ} (hψ : IsTestFunction ψ)
    {α : ℝ} (hsize : ∀ P ∈ Pset, rejectionProb P ψ ≤ α)
    {P' : Measure S₀} (hP' : P' ∈ tvClosedConvexHull Pset)
    (Q : Measure S₀) [IsProbabilityMeasure Q] :
    rejectionProb Q ψ ≤ α + dTV P' Q := by
  have := hP'.1
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rcases hP'.2 (ε / 2) (by positivity) with ⟨P'', hP''c, hP'P''⟩
  have hP''prob : IsProbabilityMeasure P'' :=
    isProbabilityMeasure_of_mem_measureConvexHull hPprob hP''c
  have hP''_le : rejectionProb P'' ψ ≤ α := by
    rcases hP''c with ⟨k, _, w, Pf, hw0, hw1, hPf, rfl⟩
    rw [rejectionProb_eq_integral,
      integral_measureConvexHull_sum hw0 (fun i ↦ hPprob _ (hPf i)) hψ.1
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hψ.2 x).1]; exact (hψ.2 x).2⟩]
    calc ∑ i, w i * ∫ x, ψ x ∂(Pf i)
        ≤ ∑ i, w i * α := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (by rw [← rejectionProb_eq_integral]; exact hsize (Pf i) (hPf i)) (hw0 i)
      _ = (∑ i, w i) * α := (Finset.sum_mul _ _ _).symm
      _ = α := by rw [hw1, one_mul]
  have hdiff2 : rejectionProb Q ψ - rejectionProb P' ψ ≤ dTV P' Q := by
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral]
    exact integral_sub_le_dTV P' Q hψ
  have hdiff1' : rejectionProb P' ψ - rejectionProb P'' ψ ≤ dTV P' P'' := by
    rw [rejectionProb_eq_integral, rejectionProb_eq_integral]
    have := integral_sub_le_dTV P'' P' hψ
    rwa [dTV_eq_half_tvDist P'' P', MeasureTheory.tvDist_comm, ← dTV_eq_half_tvDist] at this
  linarith

/-- **Lemma 2 (`lem:TV-bound`, `article.tex:1589–1600`)**: Let $P$ and $Q$ be probability measures
where $P$ has nonnegative measurable density $f$ with respect to $Q$
($P = Q.\mathrm{withDensity}\;(\mathrm{ENNReal.ofReal} \circ f)$) and $f \in L^2(Q)$. Then
\[
  4\,d_{\mathrm{TV}}(P, Q)^2 \le \int f^2\,dQ - 1.
\] -/
theorem lemma2_tv_sq_le_chiSq {S₀ : Type*} [MeasurableSpace S₀]
    (P Q : Measure S₀) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : S₀ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hPQ : P = Q.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf2 : Integrable (fun x ↦ f x ^ 2) Q) :
    4 * dTV P Q ^ 2 ≤ (∫ x, f x ^ 2 ∂Q) - 1 := by
  have hf_memLp2 : MemLp f 2 Q := by
    refine (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 ?_
    simpa using hf2
  have hf_int : Integrable f Q := hf_memLp2.integrable one_le_two
  have hf_mean : ∫ x, f x ∂Q = 1 := by
    have hl : ∫⁻ x, ENNReal.ofReal (f x) ∂Q = 1 := by
      have h1 := withDensity_apply (μ := Q) (fun x ↦ ENNReal.ofReal (f x)) MeasurableSet.univ
      rw [Measure.restrict_univ, ← hPQ, measure_univ] at h1
      exact h1.symm
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable, hl, ENNReal.toReal_one]
  have htv : 2 * dTV P Q = ∫ x, |1 - f x| ∂Q := by
    rw [dTV_eq_half_tvDist]
    ring_nf
    have hwd : Integrable (fun x ↦ ENNReal.ofReal (f x)) Q := by
      refine ⟨hf_meas.ennreal_ofReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hl : ∫⁻ x, ENNReal.ofReal (f x) ∂Q = 1 := by
        have h1 := withDensity_apply (μ := Q) (fun x ↦ ENNReal.ofReal (f x)) MeasurableSet.univ
        rw [Measure.restrict_univ, ← hPQ, measure_univ] at h1
        exact h1.symm
      simp_rw [eNorm_eq_self]
      rw [hl]
      exact ENNReal.one_lt_top
    rw [hPQ, tvDist_withDensity_self_eq_integral hwd]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf_nonneg x)]
  have hdiff_mem : MemLp (fun x ↦ |1 - f x|) 2 Q :=
    ((memLp_const (1 : ℝ)).sub hf_memLp2).abs
  have hcs : (∫ x, |1 - f x| ∂Q) ^ 2 ≤ ∫ x, (1 - f x) ^ 2 ∂Q := by
    let c : ℝ := ∫ x, |1 - f x| ∂Q
    have hnonneg : 0 ≤ ∫ x, (|1 - f x| - c) ^ 2 ∂Q :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (|1 - f x| - c) ^ 2) =
        fun x ↦ ((1 - f x) ^ 2 - 2 * c * |1 - f x|) + c ^ 2 := by
      ext x; rw [sub_sq, sq_abs]; ring
    have h1f_sq : Integrable (fun x ↦ (1 - f x) ^ 2) Q :=
      ((memLp_const (1 : ℝ)).sub hf_memLp2).integrable_sq
    have habs_int : Integrable (fun x ↦ 2 * c * |1 - f x|) Q :=
      (hdiff_mem.integrable one_le_two).const_mul (2 * c)
    have hsub_int : Integrable (fun x ↦ (1 - f x) ^ 2 - 2 * c * |1 - f x|) Q :=
      h1f_sq.sub habs_int
    rw [hexp, integral_add (f := fun x ↦ (1 - f x) ^ 2 - 2 * c * |1 - f x|)
        (g := fun _ ↦ c ^ 2) hsub_int (integrable_const _),
      integral_sub (f := fun x ↦ (1 - f x) ^ 2) (g := fun x ↦ 2 * c * |1 - f x|)
        h1f_sq habs_int,
      integral_const_mul] at hnonneg
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
    dsimp [c] at hnonneg
    linarith
  have hexp2 : ∫ x, (1 - f x) ^ 2 ∂Q = (∫ x, f x ^ 2 ∂Q) - 1 := by
    have hrew : (fun x ↦ (1 - f x) ^ 2) = fun x ↦ (f x ^ 2 - 2 * f x) + 1 := by ext x; ring
    have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * f x) Q :=
      hf2.sub (hf_int.const_mul 2)
    rw [hrew, integral_add (f := fun x ↦ f x ^ 2 - 2 * f x) (g := fun _ ↦ (1 : ℝ))
        hsub_int (integrable_const 1),
      integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * f x) hf2 (hf_int.const_mul 2),
      integral_const_mul, hf_mean]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  calc 4 * dTV P Q ^ 2
      = (2 * dTV P Q) ^ 2 := by ring
    _ = (∫ x, |1 - f x| ∂Q) ^ 2 := by rw [htv]
    _ ≤ ∫ x, (1 - f x) ^ 2 ∂Q := hcs
    _ = (∫ x, f x ^ 2 ∂Q) - 1 := hexp2

end Papers.arxiv_2101_07108
