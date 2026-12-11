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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Probability.Distributions.HilbertGaussian

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Preliminaries, Conditional Distributions, and Gaussian Measures on Hilbert Spaces

Formalization of **§1.2 (`sec:prelim`)** and **Appendix A.3
(`sec:conditional-distributions-on-hilbert-spaces`)** of Lundborg, Shah, and Peters (2021/2022),
*Conditional Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`):
- **§1.2**: `CondIndepRV`, `IsCondIndepLaw`, `condIndepRV_iff_condIndepFun`, `nullClass`,
  `altClass`, `marginalMatchedNullClass`, `testSize`, `crossCovOp`, and `covOp`.
- **Appendix A.3**: Definitions 1 & 2 (`IsCondDistribSigma`, `IsMarkovKernelMap`,
  `IsRegularCondDistrib`), Lemmas 6 & 7, Propositions 2–7, and Remark 1.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Complex ContinuousLinearMap
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## §1.2 Conditional Independence, Testing Setup, and Cross-Covariance Operators -/

/-- **Conditional independence (§1.2, `article.tex:366–370`)**: $X$ is conditionally independent of
$Y$ given $Z$ under $P$ (`X ⟂ Y | Z`) when
$\mathbb{E}_P[f(X)g(Y) \mid \sigma(Z)] =^{\mathrm{a.s.}}
\mathbb{E}_P[f(X) \mid \sigma(Z)]\,\mathbb{E}_P[g(Y) \mid \sigma(Z)]$ for all bounded measurable
functions $f : X_0 \to \mathbb{R}$ and $g : Y_0 \to \mathbb{R}$. -/
@[expose] def CondIndepRV {Ω X₀ Y₀ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    (P : Measure Ω) (X : Ω → X₀) (Y : Ω → Y₀) (Z : Ω → Z₀) : Prop :=
  ∀ (f : X₀ → ℝ) (g : Y₀ → ℝ),
    Measurable f → Measurable g →
    (∃ Cf : ℝ, ∀ x, |f x| ≤ Cf) →
    (∃ Cg : ℝ, ∀ y, |g y| ≤ Cg) →
    P[(fun ω ↦ f (X ω) * g (Y ω)) | mZ.comap Z] =ᵐ[P]
      (fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω *
        P[(fun ω' ↦ g (Y ω')) | mZ.comap Z] ω)

/-- Conditional independence of a joint probability law $P$ on $X_0 \times Y_0 \times Z_0$
(§1.2, `article.tex:373`). -/
def IsCondIndepLaw {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (P : Measure (X₀ × Y₀ × Z₀)) : Prop :=
  CondIndepRV P (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)

theorem isCondIndepLaw_iff {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (P : Measure (X₀ × Y₀ × Z₀)) :
    IsCondIndepLaw P ↔ CondIndepRV P (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  rfl

/-- Conditional independence is symmetric in $X$ and $Y$. -/
theorem CondIndepRV.symm {Ω X₀ Y₀ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (h : CondIndepRV P X Y Z) : CondIndepRV P Y X Z := by
  intro g f hg hf hCg hCf
  have h1 := h f g hf hg hCf hCg
  have hswap : (fun ω ↦ g (Y ω) * f (X ω)) = (fun ω ↦ f (X ω) * g (Y ω)) := by
    ext ω; ring
  rw [hswap]
  filter_upwards [h1] with ω hω
  rw [hω, mul_comm]

/-- Indicator-event specialization of `CondIndepRV`: for measurable $A \subseteq X_0$ and
$G \subseteq Y_0$, $\mathbb{P}(X \in A, Y \in G \mid Z) =^{\mathrm{a.s.}}
\mathbb{P}(X \in A \mid Z)\,\mathbb{P}(Y \in G \mid Z)$. -/
theorem CondIndepRV.condExp_indicator_inter {Ω X₀ Y₀ Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (h : CondIndepRV P X Y Z) {A : Set X₀} {G : Set Y₀}
    (hA : MeasurableSet A) (hG : MeasurableSet G) :
    P[(X ⁻¹' A ∩ Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] =ᵐ[P]
      (fun ω ↦ P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω *
        P[(Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) | mZ.comap Z] ω) := by
  let f : X₀ → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let g : Y₀ → ℝ := G.indicator (fun _ ↦ (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hG
  have hCf : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨1, fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]⟩
  have hCg : ∃ C : ℝ, ∀ y, |g y| ≤ C := ⟨1, fun y ↦ by
    by_cases hy : y ∈ G <;> simp [g, hy]⟩
  have hprod : (fun ω ↦ f (X ω) * g (Y ω)) =
      (X ⁻¹' A ∩ Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hX : X ω ∈ A <;> by_cases hY : Y ω ∈ G <;> simp [f, g, hX, hY]
  have hfX : (fun ω ↦ f (X ω)) = (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hX : X ω ∈ A <;> simp [f, hX]
  have hgY : (fun ω ↦ g (Y ω)) = (Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hY : Y ω ∈ G <;> simp [g, hY]
  have hfg := h f g hf hg hCf hCg
  rwa [hprod, hfX, hgY] at hfg

/-- Equivalence between the paper's bounded-measurable product definition `CondIndepRV P X Y Z`
(§1.2, `article.tex:366–370`) and Mathlib's `ProbabilityTheory.CondIndepFun` (`X ⟂ᵢ[Z, hZ; P] Y`)
on any standard Borel probability space $\Omega$. -/
theorem condIndepRV_iff_condIndepFun {Ω X₀ Y₀ Z₀ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    CondIndepRV P X Y Z ↔ X ⟂ᵢ[Z, hZ; P] Y := by
  constructor
  · intro h
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]
    exact fun s t hs ht ↦ h.condExp_indicator_inter hs ht
  · intro hCI f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hCf (X (Classical.arbitrary Ω)))
    have hfX_int : Integrable (fun ω ↦ f (X ω)) P :=
      Integrable.of_bound (hf.comp hX).aestronglyMeasurable Cf
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hCf (X ω))
    have hgY_int : Integrable (fun ω ↦ g (Y ω)) P :=
      Integrable.of_bound (hg.comp hY).aestronglyMeasurable Cg
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hCg (Y ω))
    have hfg_int : Integrable (fun ω ↦ f (X ω) * g (Y ω)) P :=
      Integrable.of_bound ((hf.comp hX).mul (hg.comp hY)).aestronglyMeasurable (Cf * Cg)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCf (X ω)) (hCg (Y ω)) (abs_nonneg _) hCf0)
    have hcomp : (f ∘ X) ⟂ᵢ[Z, hZ; P] (g ∘ Y) := hCI.comp hf hg
    have hker_trim :=
      (condIndepFun_iff_map_prod_eq_prod_map_map (hf.comp hX) (hg.comp hY)).1 hcomp
    have hker_ae : ∀ᵐ ω ∂P,
        (condExpKernel P (MeasurableSpace.comap Z inferInstance) ω).map
          (fun ω' ↦ ((f ∘ X) ω', (g ∘ Y) ω')) =
          ((condExpKernel P (MeasurableSpace.comap Z inferInstance) ω).map (f ∘ X)).prod
            ((condExpKernel P (MeasurableSpace.comap Z inferInstance) ω).map (g ∘ Y)) := by
      filter_upwards [ae_of_ae_trim hZ.comap_le hker_trim] with ω hω
      rw [Kernel.map_apply _ ((hf.comp hX).prodMk (hg.comp hY)),
        Kernel.prod_apply, Kernel.map_apply _ (hf.comp hX), Kernel.map_apply _ (hg.comp hY)] at hω
      exact hω
    filter_upwards [hker_ae,
      condExp_ae_eq_integral_condExpKernel hZ.comap_le hfg_int,
      condExp_ae_eq_integral_condExpKernel hZ.comap_le hfX_int,
      condExp_ae_eq_integral_condExpKernel hZ.comap_le hgY_int] with ω hprod h1 h2 h3
    have hind :
        IndepFun (f ∘ X) (g ∘ Y) (condExpKernel P (MeasurableSpace.comap Z inferInstance) ω) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hX).aemeasurable
        (hg.comp hY).aemeasurable).2 hprod
    rw [h1, h2, h3]
    exact hind.integral_fun_mul_eq_mul_integral
      (hf.comp hX).aestronglyMeasurable (hg.comp hY).aestronglyMeasurable

/-- The null hypothesis class $\mathcal{P}_0 \subseteq \mathcal{P}$ of conditional-independence
laws (§1.2, `article.tex:373`). -/
def nullClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (Pset : Set (Measure (X₀ × Y₀ × Z₀))) : Set (Measure (X₀ × Y₀ × Z₀)) :=
  {P ∈ Pset | IsCondIndepLaw P}

@[simp]
theorem mem_nullClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {Pset : Set (Measure (X₀ × Y₀ × Z₀))} {P : Measure (X₀ × Y₀ × Z₀)} :
    P ∈ nullClass Pset ↔ P ∈ Pset ∧ IsCondIndepLaw P := by
  rfl

/-- The alternative hypothesis class $\mathcal{Q} := \mathcal{P} \setminus \mathcal{P}_0$
(§1.2, `article.tex:373`). -/
def altClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (Pset : Set (Measure (X₀ × Y₀ × Z₀))) : Set (Measure (X₀ × Y₀ × Z₀)) :=
  Pset \ nullClass Pset

@[simp]
theorem mem_altClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {Pset : Set (Measure (X₀ × Y₀ × Z₀))} {P : Measure (X₀ × Y₀ × Z₀)} :
    P ∈ altClass Pset ↔ P ∈ Pset ∧ ¬ IsCondIndepLaw P := by
  simp [altClass, nullClass]

/-- The $Z$-marginal-matched null subclass $\mathcal{P}_0^Q$ (§2, `article.tex:412`): all
$P \in \mathcal{P}_0$ under which the marginal distribution of $Z$ matches that under $Q$. -/
def marginalMatchedNullClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (Pset : Set (Measure (X₀ × Y₀ × Z₀))) (Q : Measure (X₀ × Y₀ × Z₀)) :
    Set (Measure (X₀ × Y₀ × Z₀)) :=
  {P ∈ nullClass Pset | P.map (fun p ↦ p.2.2) = Q.map (fun p ↦ p.2.2)}

@[simp]
theorem mem_marginalMatchedNullClass {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {Pset : Set (Measure (X₀ × Y₀ × Z₀))} {Q P : Measure (X₀ × Y₀ × Z₀)} :
    P ∈ marginalMatchedNullClass Pset Q ↔
      (P ∈ Pset ∧ IsCondIndepLaw P) ∧ P.map (fun p ↦ p.2.2) = Q.map (fun p ↦ p.2.2) := by
  rfl

/-- The $n$-sample i.i.d. product law $P^{\otimes n}$ on $(S_0)^n = (\mathrm{Fin}\;n \to S_0)$. -/
noncomputable def iidSampleLaw {S₀ : Type*} [MeasurableSpace S₀]
    (n : ℕ) (P : Measure S₀) : Measure (Fin n → S₀) :=
  Measure.pi fun _ : Fin n ↦ P

theorem iidSampleLaw_eq_pi {S₀ : Type*} [MeasurableSpace S₀]
    (n : ℕ) (P : Measure S₀) :
    iidSampleLaw n P = Measure.pi fun _ : Fin n ↦ P := by
  rfl

instance instIsProbabilityMeasureIidSampleLaw {S₀ : Type*} [MeasurableSpace S₀]
    (n : ℕ) (P : Measure S₀) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (iidSampleLaw n P) := by
  unfold iidSampleLaw
  infer_instance

/-- Rejection probability (power / type-I error) $\mathbb{E}_P[\psi]$ of a randomized or binary
test $\psi : S_0 \to \mathbb{R}$ under law $P$. -/
noncomputable def rejectionProb {S₀ : Type*} [MeasurableSpace S₀]
    (P : Measure S₀) (ψ : S₀ → ℝ) : ℝ :=
  ∫ x, ψ x ∂P

theorem rejectionProb_eq_integral {S₀ : Type*} [MeasurableSpace S₀]
    (P : Measure S₀) (ψ : S₀ → ℝ) :
    rejectionProb P ψ = ∫ x, ψ x ∂P := by
  rfl

/-- For a $\{0, 1\}$-indicator test $\psi = \mathbf{1}_R$, `rejectionProb` coincides with
$\mathbb{P}_P(\psi = 1) = P.\mathrm{real}\;R$ (§1.2, `article.tex:374`). -/
theorem rejectionProb_indicator {S₀ : Type*} [MeasurableSpace S₀]
    (P : Measure S₀) {R : Set S₀} (hR : MeasurableSet R) :
    rejectionProb P (R.indicator fun _ ↦ (1 : ℝ)) = P.real R := by
  simp [rejectionProb, integral_indicator_const, hR, Measure.real]

/-- Size $\sup_{P \in \mathcal{P}_0} \mathbb{E}_P[\psi]$ of a test $\psi$ over a null family
$\mathcal{P}_0$ (§1.2, `article.tex:374`). -/
@[expose] noncomputable def testSize {S₀ : Type*} [MeasurableSpace S₀]
    (P₀ : Set (Measure S₀)) (ψ : S₀ → ℝ) : ℝ :=
  ⨆ P : P₀, rejectionProb P.1 ψ

/-- Restricting from $\mathcal{P}_0$ to $\mathcal{P}_0^Q$ can only decrease test size
(§2, `article.tex:429`). -/
theorem testSize_marginalMatched_le {X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    (Pset : Set (Measure (X₀ × Y₀ × Z₀))) (Q : Measure (X₀ × Y₀ × Z₀))
    (n : ℕ) {ψ : (Fin n → X₀ × Y₀ × Z₀) → ℝ}
    (hψ0 : ∀ s, 0 ≤ ψ s) (hψ1 : ∀ s, ψ s ≤ 1)
    (hP : ∀ P ∈ nullClass Pset, IsProbabilityMeasure P) :
    testSize (iidSampleLaw n '' marginalMatchedNullClass Pset Q) ψ ≤
      testSize (iidSampleLaw n '' nullClass Pset) ψ := by
  unfold testSize
  have hbdd : BddAbove (Set.range fun ν : ↥(iidSampleLaw n '' nullClass Pset) ↦
      rejectionProb ν.1 ψ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨_, P, hP₀, rfl⟩, rfl⟩
    have : IsProbabilityMeasure P := hP P hP₀
    calc ∫ x, ψ x ∂iidSampleLaw n P
        ≤ ∫ _, (1 : ℝ) ∂iidSampleLaw n P :=
          integral_mono_of_nonneg (Eventually.of_forall hψ0) (integrable_const 1)
            (Eventually.of_forall hψ1)
      _ = 1 := by simp
  by_cases hne : Nonempty ↥(iidSampleLaw n '' marginalMatchedNullClass Pset Q)
  · refine ciSup_le fun ⟨_, P, hPQ, rfl⟩ ↦ ?_
    exact le_ciSup_of_le hbdd ⟨iidSampleLaw n P, P, hPQ.1, rfl⟩ le_rfl
  · have : IsEmpty ↥(iidSampleLaw n '' marginalMatchedNullClass Pset Q) := not_nonempty_iff.mp hne
    rw [Real.iSup_of_isEmpty]
    by_cases hne₀ : Nonempty ↥(iidSampleLaw n '' nullClass Pset)
    · obtain ⟨⟨_, P', hP'₀, rfl⟩⟩ := hne₀
      exact le_trans (integral_nonneg hψ0)
        (le_ciSup_of_le hbdd ⟨iidSampleLaw n P', P', hP'₀, rfl⟩ le_rfl)
    · have : IsEmpty ↥(iidSampleLaw n '' nullClass Pset) := not_nonempty_iff.mp hne₀
      rw [Real.iSup_of_isEmpty]

/-! ### Cross-Covariance and Covariance Operators on Hilbert Spaces (§1.2, `article.tex:391–401`) -/

section CrossCovariance

variable {Ω H₁ H₂ H₃ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

private lemma memLp_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {Z : Ω → H} (hZ : MemLp Z 2 P) (u : H) :
    MemLp (fun ω ↦ ⟪Z ω, u⟫_ℝ) 2 P :=
  (innerSLFlip ℝ u).comp_memLp' hZ

private lemma integrable_fun_mul {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  hf.integrable_mul hg

/-- The bounded cross-covariance bilinear form $(u, v) \mapsto
\mathbb{E}_P[\langle X - \mathbb{E}X, u \rangle \langle Y - \mathbb{E}Y, v \rangle]$ for $L^2$
Hilbertian random variables $X, Y$ (returning $0$ if either fails `MemLp · 2 P`). -/
noncomputable def crossCovBilin (P : Measure Ω) (X : Ω → H₁) (Y : Ω → H₂) :
    H₁ →L[ℝ] H₂ →L[ℝ] ℝ := by
  classical
  exact if h : MemLp X 2 P ∧ MemLp Y 2 P ∧ IsFiniteMeasure P then
    let _ : IsFiniteMeasure P := h.2.2
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ ∫ ω, ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ ∂P
            map_add' := fun v₁ v₂ ↦ by
              have hXc : MemLp (fun ω ↦ X ω - P[X]) 2 P := h.1.sub (memLp_const (P[X]))
              have hYc : MemLp (fun ω ↦ Y ω - P[Y]) 2 P := h.2.1.sub (memLp_const (P[Y]))
              have hu := memLp_inner_right hXc u
              have hv₁ := memLp_inner_right hYc v₁
              have hv₂ := memLp_inner_right hYc v₂
              have heq : (fun ω ↦ ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v₁ + v₂⟫_ℝ) =
                  fun ω ↦ ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v₁⟫_ℝ +
                    ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v₂⟫_ℝ := by
                ext ω; simp [inner_add_right, mul_add]
              rw [heq, integral_add (integrable_fun_mul hu hv₁) (integrable_fun_mul hu hv₂)]
            map_smul' := fun c v ↦ by
              have heq : (fun ω ↦ ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], c • v⟫_ℝ) =
                  fun ω ↦ c * (⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ) := by
                ext ω; simp [inner_smul_right]; ring
              rw [heq, integral_const_mul]; simp }
        map_add' := fun u₁ u₂ ↦ by
          ext v; dsimp
          have hXc : MemLp (fun ω ↦ X ω - P[X]) 2 P := h.1.sub (memLp_const (P[X]))
          have hYc : MemLp (fun ω ↦ Y ω - P[Y]) 2 P := h.2.1.sub (memLp_const (P[Y]))
          have hu₁ := memLp_inner_right hXc u₁
          have hu₂ := memLp_inner_right hXc u₂
          have hv := memLp_inner_right hYc v
          have heq : (fun ω ↦ ⟪X ω - P[X], u₁ + u₂⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ) =
              fun ω ↦ ⟪X ω - P[X], u₁⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ +
                ⟪X ω - P[X], u₂⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ := by
            ext ω; simp [inner_add_right, add_mul]
          rw [heq, integral_add (integrable_fun_mul hu₁ hv) (integrable_fun_mul hu₂ hv)]
        map_smul' := fun c u ↦ by
          ext v; dsimp
          have heq : (fun ω ↦ ⟪X ω - P[X], c • u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ) =
              fun ω ↦ c * (⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ) := by
            ext ω; simp [inner_smul_right]; ring
          rw [heq, integral_const_mul] }
      (∫ ω, ‖X ω - P[X]‖ * ‖Y ω - P[Y]‖ ∂P)
      (fun u v ↦ by
        change ‖∫ ω, ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ ∂P‖ ≤ _
        have hXc : MemLp (fun ω ↦ X ω - P[X]) 2 P := h.1.sub (memLp_const (P[X]))
        have hYc : MemLp (fun ω ↦ Y ω - P[Y]) 2 P := h.2.1.sub (memLp_const (P[Y]))
        have hint : Integrable (fun ω ↦ ‖X ω - P[X]‖ * ‖Y ω - P[Y]‖) P :=
          hXc.norm.integrable_mul hYc.norm
        calc ‖∫ ω, ⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ ∂P‖
            ≤ ∫ ω, ‖⟪X ω - P[X], u⟫_ℝ * ⟪Y ω - P[Y], v⟫_ℝ‖ ∂P :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω, (‖X ω - P[X]‖ * ‖u‖) * (‖Y ω - P[Y]‖ * ‖v‖) ∂P := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((hint.mul_const (‖u‖ * ‖v‖)).congr (Eventually.of_forall fun ω ↦ by simp; ring))
                (Eventually.of_forall fun ω ↦ ?_)
              dsimp only
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (∫ ω, ‖X ω - P[X]‖ * ‖Y ω - P[Y]‖ ∂P) * ‖u‖ * ‖v‖ := by
              have hrw : (fun ω ↦ (‖X ω - P[X]‖ * ‖u‖) * (‖Y ω - P[Y]‖ * ‖v‖)) =
                  fun ω ↦ (‖u‖ * ‖v‖) * (‖X ω - P[X]‖ * ‖Y ω - P[Y]‖) := by ext ω; ring
              rw [hrw, integral_const_mul]; ring)
  else 0

/-- **Cross-covariance operator $\mathrm{Cov}_P(X, Y) : H_2 \toL[\mathbb{R}] H_1$** (§1.2,
`article.tex:399–401`): the unique bounded linear operator satisfying
$\langle \mathrm{Cov}_P(X, Y) h_2, h_1 \rangle =
\mathbb{E}_P[\langle X - \mathbb{E}X, h_1 \rangle \langle Y - \mathbb{E}Y, h_2 \rangle]$. -/
noncomputable def crossCovOp (P : Measure Ω) (X : Ω → H₁) (Y : Ω → H₂) :
    H₂ →L[ℝ] H₁ :=
  (InnerProductSpace.toDual ℝ H₁).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (crossCovBilin P X Y).flip

/-- **Covariance operator $\mathrm{Cov}_P(X) : H_1 \toL[\mathbb{R}] H_1$** (§1.2,
`article.tex:391–397`). -/
@[expose] noncomputable def covOp (P : Measure Ω) (X : Ω → H₁) : H₁ →L[ℝ] H₁ :=
  crossCovOp P X X

omit [CompleteSpace H₂] in
/-- Inner-product characterization of `crossCovOp`:
$\langle \mathrm{Cov}_P(X, Y) h_2, h_1 \rangle =
\mathbb{E}_P[\langle X - \mathbb{E}X, h_1 \rangle \langle Y - \mathbb{E}Y, h_2 \rangle]$. -/
theorem inner_crossCovOp {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H₁} {Y : Ω → H₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (h₁ : H₁) (h₂ : H₂) :
    ⟪crossCovOp P X Y h₂, h₁⟫_ℝ =
      ∫ ω, ⟪X ω - P[X], h₁⟫_ℝ * ⟪Y ω - P[Y], h₂⟫_ℝ ∂P := by
  have hcond : MemLp X 2 P ∧ MemLp Y 2 P ∧ IsFiniteMeasure P := ⟨hX, hY, inferInstance⟩
  simp only [crossCovOp, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_symm_apply]
  simp [crossCovBilin, hcond]

/-- Quadratic-form variance identity for `covOp` (§1.2, `article.tex:395–397`):
$\langle \mathrm{Cov}_P(X) h, h \rangle = \mathbb{E}_P[\langle X, h \rangle^2] -
(\mathbb{E}_P[\langle X, h \rangle])^2$ on a probability space. -/
theorem inner_covOp_self {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H₁}
    (hX : MemLp X 2 P) (h : H₁) :
    ⟪covOp P X h, h⟫_ℝ =
      (∫ ω, ⟪X ω, h⟫_ℝ ^ 2 ∂P) - (∫ ω, ⟪X ω, h⟫_ℝ ∂P) ^ 2 := by
  rw [covOp, inner_crossCovOp hX hX h h]
  have hL : MemLp (fun ω ↦ ⟪X ω, h⟫_ℝ) 2 P := memLp_inner_right hX h
  have hmean : ∫ ω, ⟪X ω, h⟫_ℝ ∂P = ⟪P[X], h⟫_ℝ := by
    have hc := ContinuousLinearMap.integral_comp_comm (innerSLFlip ℝ h) (hX.integrable one_le_two)
    have happ : ∀ y : H₁, (innerSLFlip ℝ h) y = ⟪y, h⟫_ℝ := fun _ ↦ rfl
    simp_rw [happ] at hc
    exact hc
  have hexp : (fun ω ↦ ⟪X ω - P[X], h⟫_ℝ * ⟪X ω - P[X], h⟫_ℝ) =
      fun ω ↦ (⟪X ω, h⟫_ℝ ^ 2 - 2 * ⟪P[X], h⟫_ℝ * ⟪X ω, h⟫_ℝ) + ⟪P[X], h⟫_ℝ ^ 2 := by
    ext ω; simp [inner_sub_left]; ring
  rw [hexp]
  have h1 : Integrable (fun ω ↦ ⟪X ω, h⟫_ℝ ^ 2) P := hL.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * ⟪P[X], h⟫_ℝ * ⟪X ω, h⟫_ℝ) P :=
    (hL.integrable one_le_two).const_mul _
  have h12 : Integrable (fun ω ↦ ⟪X ω, h⟫_ℝ ^ 2 - 2 * ⟪P[X], h⟫_ℝ * ⟪X ω, h⟫_ℝ) P :=
    h1.sub h2
  rw [integral_add h12 (integrable_const _), integral_sub h1 h2,
    integral_const_mul, integral_const, probReal_univ, one_smul, hmean]
  ring

omit [CompleteSpace H₂] in
/-- Bochner-integral action $\mathrm{Cov}_P(X, Y) h_2 =
\mathbb{E}_P[\langle Y - \mathbb{E}Y, h_2 \rangle (X - \mathbb{E}X)]$ (§1.2,
`article.tex:399–401`). -/
theorem crossCovOp_apply {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H₁} {Y : Ω → H₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (h₂ : H₂) :
    crossCovOp P X Y h₂ = ∫ ω, ⟪Y ω - P[Y], h₂⟫_ℝ • (X ω - P[X]) ∂P := by
  apply ext_inner_right ℝ
  intro h₁
  rw [inner_crossCovOp hX hY h₁ h₂]
  have hXc : MemLp (fun ω ↦ X ω - P[X]) 2 P := hX.sub (memLp_const _)
  have hYc : MemLp (fun ω ↦ Y ω - P[Y]) 2 P := hY.sub (memLp_const _)
  have hv : MemLp (fun ω ↦ ⟪Y ω - P[Y], h₂⟫_ℝ) 2 P := memLp_inner_right hYc h₂
  have hint : Integrable (fun ω ↦ ⟪Y ω - P[Y], h₂⟫_ℝ • (X ω - P[X])) P :=
    (hv.norm.integrable_mul hXc.norm).mono' (hv.aestronglyMeasurable.smul hXc.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ le_of_eq (norm_smul _ _))
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSLFlip ℝ h₁) hint
  have happ : ∀ y : H₁, (innerSLFlip ℝ h₁) y = ⟪y, h₁⟫_ℝ := fun _ ↦ rfl
  simp_rw [happ] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [real_inner_smul_left]
  ring

/-- Adjoint symmetry of cross-covariance: $\mathrm{Cov}_P(Y, X)^* = \mathrm{Cov}_P(X, Y)$
(Remark 1, `article.tex:2227`). -/
theorem adjoint_crossCovOp {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H₁} {Y : Ω → H₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    adjoint (crossCovOp P Y X) = crossCovOp P X Y := by
  ext h₂
  apply ext_inner_right ℝ
  intro h₁
  rw [adjoint_inner_left, real_inner_comm, inner_crossCovOp hY hX h₂ h₁,
    inner_crossCovOp hX hY h₁ h₂]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- `covOp` coincides with `PaperLib`'s `ProbabilityTheory.centeredCovarianceOperator` of the
pushforward measure $P.\mathrm{map}\;X$. -/
theorem covOp_eq_centeredCovarianceOperator
    [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H₁} (hX : MemLp X 2 P) :
    covOp P X = centeredCovarianceOperator (P.map X) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX
  have hmean : (∫ x : H₁, x ∂P.map X) = P[X] := integral_map hXm aestronglyMeasurable_id
  ext u
  apply ext_inner_right ℝ
  intro v
  rw [covOp, inner_crossCovOp hX hX v u, inner_centeredCovarianceOperator_eq_integral hmap u v,
    integral_map hXm]
  · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [id_eq]
    rw [hmean, mul_comm]
  · have huc : Continuous fun z : H₁ ↦ ⟪z - (P.map X)[id], u⟫_ℝ * ⟪z - (P.map X)[id], v⟫_ℝ := by
      fun_prop
    exact huc.aestronglyMeasurable

/-- Action of bounded affine maps on `crossCovOp`:
$\mathrm{Cov}_P(\mathscr{A} X + z_1, \mathscr{B} Y + z_2) =
\mathscr{A} \circ \mathrm{Cov}_P(X, Y) \circ \mathscr{B}^*$. -/
theorem crossCovOp_affine {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H₁} {Y : Ω → H₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (A : H₁ →L[ℝ] H₃) {H₄ : Type*} [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
    [CompleteSpace H₄] (B : H₂ →L[ℝ] H₄) (z₁ : H₃) (z₂ : H₄) :
    crossCovOp P (fun ω ↦ A (X ω) + z₁) (fun ω ↦ B (Y ω) + z₂) =
      A ∘L crossCovOp P X Y ∘L adjoint B := by
  have hAX₀ : MemLp (fun ω ↦ A (X ω)) 2 P := A.comp_memLp' hX
  have hBY₀ : MemLp (fun ω ↦ B (Y ω)) 2 P := B.comp_memLp' hY
  have hAX : MemLp (fun ω ↦ A (X ω) + z₁) 2 P := hAX₀.add (memLp_const z₁)
  have hBY : MemLp (fun ω ↦ B (Y ω) + z₂) 2 P := hBY₀.add (memLp_const z₂)
  have hmA : P[fun ω ↦ A (X ω) + z₁] = A (P[X]) + z₁ := by
    rw [integral_add (hAX₀.integrable one_le_two) (integrable_const z₁),
      A.integral_comp_comm (hX.integrable one_le_two), integral_const, probReal_univ, one_smul]
  have hmB : P[fun ω ↦ B (Y ω) + z₂] = B (P[Y]) + z₂ := by
    rw [integral_add (hBY₀.integrable one_le_two) (integrable_const z₂),
      B.integral_comp_comm (hY.integrable one_le_two), integral_const, probReal_univ, one_smul]
  ext h₄
  apply ext_inner_right ℝ
  intro h₃
  rw [inner_crossCovOp hAX hBY h₃ h₄]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [← adjoint_inner_right A, inner_crossCovOp hX hY (adjoint A h₃) (adjoint B h₄)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hmA, hmB, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    ← map_sub A, ← map_sub B, adjoint_inner_right, adjoint_inner_right]

end CrossCovariance

/-! ## Appendix A.3 Regular Conditional Distributions and Markov Kernels -/

/-- **Definition 1 (`article.tex:2060–2066`)**: A family of measures
$\omega \mapsto P_{X \mid \mathcal{D}}(\cdot, \omega)$ is a *conditional distribution for $X$
given a sub-$\sigma$-algebra $\mathcal{D} \le \mathcal{F}$* if (i) for every measurable
$A \subseteq X_0$, $\omega \mapsto P_{X \mid \mathcal{D}}(A, \omega)$ is
$\mathcal{D}$-measurable and equals $\mathbb{P}(X \in A \mid \mathcal{D})$ a.s., and (ii) for
$P|_{\mathcal{D}}$-a.e. $\omega$, $P_{X \mid \mathcal{D}}(\cdot, \omega)$ is a probability measure
on $X_0$. -/
def IsCondDistribSigma {Ω X₀ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X₀]
    (P : Measure Ω) (mD : MeasurableSpace Ω) (hmD : mD ≤ mΩ)
    (X : Ω → X₀) (P_XD : Ω → Measure X₀) : Prop :=
  (∀ A : Set X₀, MeasurableSet A →
    Measurable[mD] (fun ω ↦ (P_XD ω).real A) ∧
      (fun ω ↦ (P_XD ω).real A) =ᵐ[P.trim hmD]
        P[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | mD]) ∧
  ∀ᵐ ω ∂(P.trim hmD), IsProbabilityMeasure (P_XD ω)

/-- **Definition 2, Markov kernel (`article.tex:2079–2080`)**: $Q : X_0 \to
\mathrm{Measure}\;Y_0$ is a $(X_0, \mathcal{A})$-Markov kernel on $(Y_0, \mathcal{G})$ when
(i) $Q(x)$ is a probability measure for every $x \in X_0$, and (ii) $x \mapsto Q(x)(G) \in
\mathbb{R}$ is $\mathcal{A}$-Borel measurable for every $G \in \mathcal{G}$. -/
def IsMarkovKernelMap {X₀ Y₀ : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (Q : X₀ → Measure Y₀) : Prop :=
  (∀ x : X₀, IsProbabilityMeasure (Q x)) ∧
    ∀ G : Set Y₀, MeasurableSet G → Measurable (fun x ↦ (Q x).real G)

theorem isMarkovKernelMap_iff {X₀ Y₀ : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (Q : X₀ → Measure Y₀) :
    IsMarkovKernelMap Q ↔
      (∀ x : X₀, IsProbabilityMeasure (Q x)) ∧
        ∀ G : Set Y₀, MeasurableSet G → Measurable (fun x ↦ (Q x).real G) := by
  rfl

/-- **Definition 2, Conditional distribution (`article.tex:2068–2078`)**: $Q : X_0 \to
\mathrm{Measure}\;Y_0$ is a *conditional distribution for $Y$ given $X$* under $P$ if $Q$ is a
Markov kernel and for all measurable $A \subseteq X_0$ and $G \subseteq Y_0$,
$\mathbb{P}(X \in A, Y \in G) = \int_A Q(x)(G)\,d(X_* \mathbb{P})(x)$. -/
def IsRegularCondDistrib {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (P : Measure Ω) (X : Ω → X₀) (Y : Ω → Y₀) (Q : X₀ → Measure Y₀) : Prop :=
  IsMarkovKernelMap Q ∧
    ∀ (A : Set X₀) (G : Set Y₀), MeasurableSet A → MeasurableSet G →
      P.real (X ⁻¹' A ∩ Y ⁻¹' G) = ∫ x in A, (Q x).real G ∂(P.map X)

theorem isRegularCondDistrib_iff {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (P : Measure Ω) (X : Ω → X₀) (Y : Ω → Y₀) (Q : X₀ → Measure Y₀) :
    IsRegularCondDistrib P X Y Q ↔
      IsMarkovKernelMap Q ∧
        ∀ (A : Set X₀) (G : Set Y₀), MeasurableSet A → MeasurableSet G →
          P.real (X ⁻¹' A ∩ Y ⁻¹' G) = ∫ x in A, (Q x).real G ∂(P.map X) := by
  rfl

/-- Projection extracting the `IsMarkovKernelMap` property from `IsRegularCondDistrib`. -/
theorem IsRegularCondDistrib.isMarkovKernelMap {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    {P : Measure Ω} {X : Ω → X₀} {Y : Ω → Y₀} {Q : X₀ → Measure Y₀}
    (hQ : IsRegularCondDistrib P X Y Q) : IsMarkovKernelMap Q :=
  hQ.1

/-- Every `IsMarkovKernelMap` induces a Mathlib `ProbabilityTheory.Kernel` that is an
`IsMarkovKernel`. -/
noncomputable def IsMarkovKernelMap.toKernel {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] {Q : X₀ → Measure Y₀}
    (hQ : IsMarkovKernelMap Q) : Kernel X₀ Y₀ where
  toFun := Q
  measurable' := Measure.measurable_of_measurable_coe Q fun G hG ↦ by
    have : ∀ x, IsProbabilityMeasure (Q x) := hQ.1
    have hreal : (fun x ↦ Q x G) = fun x ↦ ENNReal.ofReal ((Q x).real G) := by
      ext x; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (Q x) G)]
    rw [hreal]
    exact ENNReal.measurable_ofReal.comp (hQ.2 G hG)

@[simp]
theorem IsMarkovKernelMap.toKernel_apply {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] {Q : X₀ → Measure Y₀}
    (hQ : IsMarkovKernelMap Q) (x : X₀) :
    hQ.toKernel x = Q x := by
  rfl

instance instIsMarkovKernelToKernel {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀] {Q : X₀ → Measure Y₀}
    (hQ : IsMarkovKernelMap Q) : IsMarkovKernel hQ.toKernel :=
  ⟨fun x ↦ hQ.1 x⟩

/-- Conversely, every Mathlib `IsMarkovKernel` satisfies `IsMarkovKernelMap`. -/
theorem isMarkovKernelMap_of_kernel {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (κ : Kernel X₀ Y₀) [IsMarkovKernel κ] :
    IsMarkovKernelMap (fun x ↦ κ x) := by
  refine ⟨fun x ↦ IsMarkovKernel.isProbabilityMeasure x, fun G hG ↦ ?_⟩
  simpa [Measure.real] using (κ.measurable_coe hG).ennreal_toReal

/-- Bridge between Definition 2 and Definition 1 (`article.tex:2081–2082`): if $Q$ is a conditional
distribution for $Y$ given $X$ and $X, Y$ are measurable, then $\omega \mapsto Q(X(\omega))$ is a
conditional distribution for $Y$ given $\mathcal{D} = \sigma(X)$. -/
theorem IsRegularCondDistrib.toIsCondDistribSigma {Ω X₀ Y₀ : Type*}
    [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X₀] [MeasurableSpace Y₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Q : X₀ → Measure Y₀}
    (hX : Measurable X) (hY : Measurable Y)
    (hQ : IsRegularCondDistrib P X Y Q) :
    IsCondDistribSigma P (mX.comap X) hX.comap_le Y (fun ω ↦ Q (X ω)) := by
  refine ⟨fun G hG ↦ ?_, Eventually.of_forall fun ω ↦ hQ.1.1 (X ω)⟩
  have hm : Measurable[mX.comap X] (fun ω ↦ (Q (X ω)).real G) :=
    (hQ.1.2 G hG).comp (Measurable.of_comap_le le_rfl)
  refine ⟨hm, ?_⟩
  have hbound : ∀ ω, ‖(Q (X ω)).real G‖ ≤ 1 := fun ω ↦ by
    have := hQ.1.1 (X ω)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hint : Integrable (fun ω ↦ (Q (X ω)).real G) P :=
    Integrable.of_bound (hm.mono hX.comap_le le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall hbound)
  have hind_int : Integrable ((Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator (hY hG)
  have hae : (fun ω ↦ (Q (X ω)).real G) =ᵐ[P]
      P[(Y ⁻¹' G).indicator (fun _ ↦ (1 : ℝ)) | mX.comap X] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hind_int
      (fun s _ _ ↦ hint.integrableOn) (fun s hs _ ↦ ?_)
      hm.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    have hmap : ∫ x in A, (Q x).real G ∂(P.map X) = ∫ ω in X ⁻¹' A, (Q (X ω)).real G ∂P :=
      setIntegral_map hA (hQ.1.2 G hG).aestronglyMeasurable hX.aemeasurable
    rw [← hmap, ← hQ.2 A G hA hG]
    rw [setIntegral_indicator (hY hG), setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  exact ae_eq_trim_of_measurable hX.comap_le hm stronglyMeasurable_condExp.measurable hae

/-- **Lemma 6 (`article.tex:2083–2085`)**: On a probability space $(\Omega, \mathcal{F}, P)$, if
$X : \Omega \to X_0$ and $Y : \Omega \to Y_0$ are measurable random variables into Polish spaces
equipped with their Borel $\sigma$-algebras, then a regular conditional distribution for $Y$ given
$X$ exists. -/
theorem lemma6_exists_condDistrib_polish {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀]
    [TopologicalSpace Y₀] [PolishSpace Y₀] [MeasurableSpace Y₀] [BorelSpace Y₀]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} (hX : Measurable X) (hY : Measurable Y) :
    ∃ Q : X₀ → Measure Y₀, IsRegularCondDistrib P X Y Q := by
  have hneΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y₀ := ⟨Y (Classical.arbitrary Ω)⟩
  let κ : Kernel X₀ Y₀ := condDistrib Y X P
  refine ⟨fun x ↦ κ x, ⟨isMarkovKernelMap_of_kernel κ, ?_⟩⟩
  intro A G hA hG
  have hdis : P.map X ⊗ₘ κ = P.map (fun ω ↦ (X ω, Y ω)) :=
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable
  have hprod : (P.map (fun ω ↦ (X ω, Y ω))) (A ×ˢ G) = P (X ⁻¹' A ∩ Y ⁻¹' G) := by
    rw [Measure.map_apply (hX.prodMk hY) (hA.prod hG)]; rfl
  have heq : P (X ⁻¹' A ∩ Y ⁻¹' G) = ∫⁻ x in A, κ x G ∂(P.map X) := by
    rw [← hprod, ← hdis, Measure.compProd_apply_prod hA hG]
  rw [Measure.real, heq,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((κ.measurable_coe hG).ennreal_toReal.aestronglyMeasurable)]
  congr 2
  ext x
  simp only [Measure.real]
  exact (ENNReal.ofReal_toReal (measure_ne_top (κ x) G)).symm

/-- **Lemma 7 (`lem:measurability-of-image-measure-of-kernel-under-inclusion-mapping`,
`article.tex:2088–2095`)**: If $Q$ is a $(X_0, \mathcal{A})$-Markov kernel on $(Y_0, \mathcal{G})$,
then for every $C \in \mathcal{A} \otimes \mathcal{G}$, the map $x \mapsto Q(i_x^{-1}(C), x)$
(where $i_x(y) = (x, y)$) is $\mathcal{A}$-Borel measurable. -/
theorem lemma7_measurable_kernel_section {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    {Q : X₀ → Measure Y₀} (hQ : IsMarkovKernelMap Q)
    {C : Set (X₀ × Y₀)} (hC : MeasurableSet C) :
    Measurable (fun x ↦ (Q x).real (Prod.mk x ⁻¹' C)) := by
  let κ := hQ.toKernel
  have hm : Measurable (fun x ↦ κ x (Prod.mk x ⁻¹' C)) :=
    Kernel.measurable_kernel_prodMk_left hC
  simpa [κ, Measure.real] using hm.ennreal_toReal

/-- **Proposition 2 (`prop:existence-of-integration-measure`, `article.tex:2132–2142`)**: Given a
probability measure $\mu$ on $(X_0, \mathcal{A})$ and a $(X_0, \mathcal{A})$-Markov kernel $Q$ on
$(Y_0, \mathcal{G})$, there exists a unique probability measure $\nu$ on
$(X_0 \times Y_0, \mathcal{A} \otimes \mathcal{G})$ satisfying
$\nu(A \times G) = \int_A Q(G, x)\,d\mu(x)$ for all $A \in \mathcal{A}$ and $G \in \mathcal{G}$;
furthermore, $\nu(C) = \int Q(i_x^{-1}(C), x)\,d\mu(x)$ for all
$C \in \mathcal{A} \otimes \mathcal{G}$. -/
theorem prop2_existence_integration_measure {X₀ Y₀ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace Y₀]
    (μ : Measure X₀) [IsProbabilityMeasure μ]
    {Q : X₀ → Measure Y₀} (hQ : IsMarkovKernelMap Q) :
    ∃! ν : Measure (X₀ × Y₀),
      IsProbabilityMeasure ν ∧
      (∀ (A : Set X₀) (G : Set Y₀), MeasurableSet A → MeasurableSet G →
        ν.real (A ×ˢ G) = ∫ x in A, (Q x).real G ∂μ) ∧
      (∀ C : Set (X₀ × Y₀), MeasurableSet C →
        ν.real C = ∫ x, (Q x).real (Prod.mk x ⁻¹' C) ∂μ) := by
  let κ := hQ.toKernel
  have hprod_eq : ∀ (A : Set X₀) (G : Set Y₀), MeasurableSet A → MeasurableSet G →
      (μ ⊗ₘ κ).real (A ×ˢ G) = ∫ x in A, (Q x).real G ∂μ := by
    intro A G hA hG
    rw [Measure.real, Measure.compProd_apply_prod hA hG,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hQ.2 G hG).aestronglyMeasurable]
    congr 2; ext x
    have := hQ.1 x
    simp only [κ, IsMarkovKernelMap.toKernel_apply, Measure.real]
    exact (ENNReal.ofReal_toReal (measure_ne_top (Q x) G)).symm
  refine ⟨μ ⊗ₘ κ, ⟨inferInstance, hprod_eq, ?_⟩, ?_⟩
  · intro C hC
    rw [Measure.real, Measure.compProd_apply hC,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (lemma7_measurable_kernel_section hQ hC).aestronglyMeasurable]
    congr 2; ext x
    have := hQ.1 x
    simp only [κ, IsMarkovKernelMap.toKernel_apply, Measure.real]
    exact (ENNReal.ofReal_toReal (measure_ne_top (Q x) _)).symm
  · rintro ν ⟨hνprob, hνprod, _⟩
    have : IsProbabilityMeasure ν := hνprob
    apply Measure.ext_prod
    intro A G hA hG
    have h1 : ν.real (A ×ˢ G) = (μ ⊗ₘ κ).real (A ×ˢ G) := by
      rw [hνprod A G hA hG, hprod_eq A G hA hG]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
      ← ENNReal.ofReal_toReal (measure_ne_top (μ ⊗ₘ κ) _)]
    exact congrArg ENNReal.ofReal h1

/-- If $Q$ is a regular conditional distribution of $Y$ given $X$ under $P$, then the joint law
$P.\mathrm{map}\;(X, Y)$ equals $(P.\mathrm{map}\;X) \otimes_{\mathrm{m}} Q$. -/
theorem IsRegularCondDistrib.map_prodMk_eq_compProd {Ω X₀ Y₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₀] [MeasurableSpace Y₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Q : X₀ → Measure Y₀}
    (hX : Measurable X) (hY : Measurable Y)
    (hQ : IsRegularCondDistrib P X Y Q) :
    P.map (fun ω ↦ (X ω, Y ω)) = P.map X ⊗ₘ hQ.isMarkovKernelMap.toKernel := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, Y ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro A G hA hG
  have h1 : (P.map (fun ω ↦ (X ω, Y ω))).real (A ×ˢ G) = P.real (X ⁻¹' A ∩ Y ⁻¹' G) := by
    rw [Measure.real, Measure.real, Measure.map_apply (hX.prodMk hY) (hA.prod hG)]; rfl
  have h2 : (P.map X ⊗ₘ hQ.isMarkovKernelMap.toKernel).real (A ×ˢ G) =
      ∫ x in A, (Q x).real G ∂(P.map X) := by
    rw [Measure.real, Measure.compProd_apply_prod hA hG,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hQ.1.2 G hG).aestronglyMeasurable]
    congr 2; ext x
    have := hQ.1.1 x
    simp only [IsMarkovKernelMap.toKernel_apply, Measure.real]
    exact (ENNReal.ofReal_toReal (measure_ne_top (Q x) G)).symm
  have hreal : (P.map (fun ω ↦ (X ω, Y ω))).real (A ×ˢ G) =
      (P.map X ⊗ₘ hQ.isMarkovKernelMap.toKernel).real (A ×ˢ G) := by
    rw [h1, h2, hQ.2 A G hA hG]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (measure_ne_top (P.map X ⊗ₘ hQ.isMarkovKernelMap.toKernel) _)]
  exact congrArg ENNReal.ofReal hreal

/-- **Proposition 3 (`prop:substitution-theorem-for-conditional-distributions`,
`article.tex:2163–2169`)**: If $P_{Y \mid X}$ is a conditional distribution of $Y$ given $X$,
$\phi : X_0 \times Y_0 \to Z_0$ is measurable, and $Z = \phi(X, Y)$, then
$P_{Z \mid X}(\cdot, x) := (P_{Y \mid X}(\cdot, x)).\mathrm{map}\;(\phi \circ i_x)$ is a
conditional distribution of $Z$ given $X$, satisfying
$P_{Z \mid X}(K, x) = P_{Y \mid X}((\phi \circ i_x)^{-1}(K), x)$ for all measurable $K$. -/
theorem prop3_substitution_condDistrib {Ω X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₀] [MeasurableSpace Y₀] [MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Q : X₀ → Measure Y₀}
    (hX : Measurable X) (hY : Measurable Y)
    (hQ : IsRegularCondDistrib P X Y Q)
    {φ : X₀ × Y₀ → Z₀} (hφ : Measurable φ) :
    let QZ : X₀ → Measure Z₀ := fun x ↦ (Q x).map (fun y ↦ φ (x, y))
    IsRegularCondDistrib P X (fun ω ↦ φ (X ω, Y ω)) QZ ∧
      ∀ (K : Set Z₀) (x : X₀), MeasurableSet K →
        (QZ x).real K = (Q x).real ((fun y ↦ φ (x, y)) ⁻¹' K) := by
  intro QZ
  have hsec_meas : ∀ x : X₀, Measurable (fun y : Y₀ ↦ φ (x, y)) :=
    fun x ↦ hφ.comp measurable_prodMk_left
  have hformula : ∀ (K : Set Z₀) (x : X₀), MeasurableSet K →
      (QZ x).real K = (Q x).real ((fun y ↦ φ (x, y)) ⁻¹' K) := by
    intro K x hK
    simp only [QZ, Measure.real, Measure.map_apply (hsec_meas x) hK]
  have hQZ_meas : ∀ K : Set Z₀, MeasurableSet K → Measurable (fun x ↦ (QZ x).real K) := by
    intro K hK
    have heq : (fun x ↦ (QZ x).real K) = fun x ↦ (Q x).real (Prod.mk x ⁻¹' (φ ⁻¹' K)) := by
      ext x; rw [hformula K x hK]; rfl
    rw [heq]; exact lemma7_measurable_kernel_section hQ.1 (hφ hK)
  refine ⟨⟨⟨fun x ↦ ?_, hQZ_meas⟩, fun A K hA hK ↦ ?_⟩, hformula⟩
  · have := hQ.1.1 x
    exact (Measure.isProbabilityMeasure_map_iff (hsec_meas x).aemeasurable).2 inferInstance
  · have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    have hjoint := hQ.map_prodMk_eq_compProd hX hY
    let C : Set (X₀ × Y₀) := (A ×ˢ Set.univ) ∩ (φ ⁻¹' K)
    have hC : MeasurableSet C := (hA.prod MeasurableSet.univ).inter (hφ hK)
    have hpre : X ⁻¹' A ∩ (fun ω ↦ φ (X ω, Y ω)) ⁻¹' K = (fun ω ↦ (X ω, Y ω)) ⁻¹' C := by
      ext ω; simp [C]
    have hreal : P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' C) =
        (P.map X ⊗ₘ hQ.isMarkovKernelMap.toKernel).real C := by
      rw [← hjoint, Measure.real, Measure.real, Measure.map_apply (hX.prodMk hY) hC]
    rw [hpre, hreal, Measure.real, Measure.compProd_apply hC, ← integral_indicator hA,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ A <;> simp [hx, measureReal_nonneg])
        ((hQZ_meas K hK).indicator hA).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have := hQ.1.1 x
    by_cases hx : x ∈ A
    · have hsecC : Prod.mk x ⁻¹' C = (fun y ↦ φ (x, y)) ⁻¹' K := by ext y; simp [C, hx]
      simp only [hx, Set.indicator_of_mem, hsecC, IsMarkovKernelMap.toKernel_apply]
      rw [hformula K x hK, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (Q x) _)]
    · have hsecC : Prod.mk x ⁻¹' C = ∅ := by ext y; simp [C, hx]
      simp [hx, hsecC]

/-- **Proposition 4 (`prop:conditional-independence-from-conditional-distribution`,
`article.tex:2194–2201`)**: Suppose $P_{Y \mid (X, Z)}$ is a conditional distribution of $Y$ given
$(X, Z)$ such that $P_{Y \mid (X, Z)}(G, (x, z)) = Q(G, z)$ for a family $Q : Z_0 \to
\mathrm{Measure}\;Y_0$ of probability measures. Then $Q$ is a Markov kernel, $Q$ is a conditional
distribution of $Y$ given $Z$, and $X \perp\!\!\!\perp Y \mid Z$ (`CondIndepRV`). -/
theorem prop4_condIndep_of_condDistrib_factor {Ω X₀ Y₀ Z₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₀] [MeasurableSpace Y₀] [mZ : MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → X₀} {Y : Ω → Y₀} {Z : Ω → Z₀}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {P_YXZ : X₀ × Z₀ → Measure Y₀}
    (hP : IsRegularCondDistrib P (fun ω ↦ (X ω, Z ω)) Y P_YXZ)
    {Q : Z₀ → Measure Y₀} (hQprob : ∀ z : Z₀, IsProbabilityMeasure (Q z))
    (hfactor : ∀ (x : X₀) (z : Z₀) (G : Set Y₀), MeasurableSet G →
      (P_YXZ (x, z)).real G = (Q z).real G) :
    IsMarkovKernelMap Q ∧ IsRegularCondDistrib P Z Y Q ∧ CondIndepRV P X Y Z := by
  have hneΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let x₀ : X₀ := X (Classical.arbitrary Ω)
  have hQmarkov : IsMarkovKernelMap Q := by
    refine ⟨hQprob, fun G hG ↦ ?_⟩
    have heq : (fun z ↦ (Q z).real G) = fun z ↦ (P_YXZ (x₀, z)).real G := by
      ext z; exact (hfactor x₀ z G hG).symm
    rw [heq]; exact (hP.1.2 G hG).comp measurable_prodMk_left
  have hQcond : IsRegularCondDistrib P Z Y Q := by
    refine ⟨hQmarkov, fun K G hK hG ↦ ?_⟩
    have hpre : Z ⁻¹' K = (fun ω ↦ (X ω, Z ω)) ⁻¹' (Set.univ ×ˢ K) := by ext ω; simp
    rw [hpre, hP.2 (Set.univ ×ˢ K) G (MeasurableSet.univ.prod hK) hG]
    have hmapZ : P.map Z = (P.map (fun ω ↦ (X ω, Z ω))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hX.prodMk hZ)]; rfl
    rw [hmapZ, setIntegral_map hK (hQmarkov.2 G hG).aestronglyMeasurable
      measurable_snd.aemeasurable]
    have hpre2 : Prod.snd ⁻¹' K = (Set.univ : Set X₀) ×ˢ K := by ext ⟨x, z⟩; simp
    rw [hpre2]
    exact setIntegral_congr_fun (MeasurableSet.univ.prod hK) fun ⟨x, z⟩ _ ↦ hfactor x z G hG
  refine ⟨hQmarkov, hQcond, ?_⟩
  intro f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  let gbar : Z₀ → ℝ := fun z ↦ ∫ y, g y ∂(Q z)
  have hgbar_meas : Measurable gbar := by
    have : gbar = fun z ↦ ∫ y, g y ∂(hQmarkov.toKernel z) := by ext z; simp [gbar]
    rw [this]; exact hg.stronglyMeasurable.integral_kernel.measurable
  have hCg0 : 0 ≤ Cg := le_trans (abs_nonneg _) (hCg (Y (Classical.arbitrary Ω)))
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hCf (X (Classical.arbitrary Ω)))
  have hgbar_bdd : ∀ z, |gbar z| ≤ Cg := fun z ↦ by
    have := hQprob z
    calc |∫ y, g y ∂(Q z)|
        ≤ ∫ y, |g y| ∂(Q z) := abs_integral_le_integral_abs
      _ ≤ ∫ _, Cg ∂(Q z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const Cg) (Eventually.of_forall hCg)
      _ = Cg := by simp
  have hfX_int : Integrable (fun ω ↦ f (X ω)) P :=
    Integrable.of_bound (hf.comp hX).aestronglyMeasurable Cf
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hCf (X ω))
  have hgY_int : Integrable (fun ω ↦ g (Y ω)) P :=
    Integrable.of_bound (hg.comp hY).aestronglyMeasurable Cg
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hCg (Y ω))
  have hfg_int : Integrable (fun ω ↦ f (X ω) * g (Y ω)) P :=
    Integrable.of_bound ((hf.comp hX).mul (hg.comp hY)).aestronglyMeasurable (Cf * Cg)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf (X ω)) (hCg (Y ω)) (abs_nonneg _) hCf0)
  have hgbarZ_meas : Measurable[mZ.comap Z] (fun ω ↦ gbar (Z ω)) :=
    hgbar_meas.comp (Measurable.of_comap_le le_rfl)
  have hgbarZ_int : Integrable (fun ω ↦ gbar (Z ω)) P :=
    Integrable.of_bound (hgbar_meas.comp hZ).aestronglyMeasurable Cg
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hgbar_bdd (Z ω))
  have hcond_g : P[(fun ω ↦ g (Y ω)) | mZ.comap Z] =ᵐ[P] fun ω ↦ gbar (Z ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hgY_int
      (fun s _ _ ↦ hgbarZ_int.integrableOn) (fun s hs _ ↦ ?_)
      hgbarZ_meas.aestronglyMeasurable).symm
    rcases hs with ⟨K, hK, rfl⟩
    have hjointZ := hQcond.map_prodMk_eq_compProd hZ hY
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
    let φ₁ : Z₀ × Y₀ → ℝ := (K ×ˢ Set.univ).indicator fun p ↦ g p.2
    have hφ₁_meas : Measurable φ₁ := (hg.comp measurable_snd).indicator (hK.prod .univ)
    have hφ₁_int : Integrable φ₁ (P.map Z ⊗ₘ hQcond.isMarkovKernelMap.toKernel) := by
      refine Integrable.of_bound hφ₁_meas.aestronglyMeasurable Cg (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ K ×ˢ (Set.univ : Set Y₀)
      · simp only [φ₁, hp, Set.indicator_of_mem, Real.norm_eq_abs]; exact hCg p.2
      · simp [φ₁, hp, hCg0]
    have h1 : ∫ ω in Z ⁻¹' K, g (Y ω) ∂P = ∫ p, φ₁ p ∂(P.map fun ω ↦ (Z ω, Y ω)) := by
      rw [← integral_indicator (hZ hK), integral_map (hZ.prodMk hY).aemeasurable
        hφ₁_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : Z ω ∈ K <;> simp [φ₁, hω]
    let ψ₁ : Z₀ → ℝ := K.indicator gbar
    have hψ₁_meas : Measurable ψ₁ := hgbar_meas.indicator hK
    have h2 : ∫ ω in Z ⁻¹' K, gbar (Z ω) ∂P = ∫ z, ψ₁ z ∂(P.map Z) := by
      rw [← integral_indicator (hZ hK),
        integral_map hZ.aemeasurable hψ₁_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : Z ω ∈ K <;> simp [ψ₁, hω]
    rw [h2, h1, hjointZ, Measure.integral_compProd hφ₁_int]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ K <;> simp [ψ₁, φ₁, gbar, hz]
  have hPeq : P_YXZ = fun p : X₀ × Z₀ ↦ Q p.2 := by
    ext ⟨x, z⟩ G hG
    have := hP.1.1 (x, z); have := hQprob z
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P_YXZ (x, z)) G),
      ← ENNReal.ofReal_toReal (measure_ne_top (Q z) G)]
    exact congrArg ENNReal.ofReal (hfactor x z G hG)
  have hf_gbar_int : Integrable (fun ω ↦ f (X ω) * gbar (Z ω)) P :=
    Integrable.of_bound ((hf.comp hX).mul (hgbar_meas.comp hZ)).aestronglyMeasurable (Cf * Cg)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf (X ω)) (hgbar_bdd (Z ω)) (abs_nonneg _) hCf0)
  have hcond_fg_eq :
      P[(fun ω ↦ f (X ω) * g (Y ω)) | mZ.comap Z] =ᵐ[P]
        P[(fun ω ↦ f (X ω) * gbar (Z ω)) | mZ.comap Z] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hfg_int
      (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable).symm
    rw [setIntegral_condExp hZ.comap_le hf_gbar_int hs]
    rcases hs with ⟨K, hK, rfl⟩
    have hjointXZ := hP.map_prodMk_eq_compProd (hX.prodMk hZ) hY
    have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Z ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hZ).aemeasurable).2 inferInstance
    let φ₂ : (X₀ × Z₀) × Y₀ → ℝ :=
      ((Set.univ ×ˢ K) ×ˢ Set.univ).indicator fun p ↦ f p.1.1 * g p.2
    have hφ₂_meas : Measurable φ₂ :=
      ((hf.comp (measurable_fst.comp measurable_fst)).mul (hg.comp measurable_snd)).indicator
        ((MeasurableSet.univ.prod hK).prod .univ)
    have hφ₂_int : Integrable φ₂ (P.map (fun ω ↦ (X ω, Z ω)) ⊗ₘ hP.isMarkovKernelMap.toKernel) := by
      refine Integrable.of_bound hφ₂_meas.aestronglyMeasurable (Cf * Cg)
        (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ ((Set.univ : Set X₀) ×ˢ K) ×ˢ (Set.univ : Set Y₀)
      · simp only [φ₂, hp, Set.indicator_of_mem, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf p.1.1) (hCg p.2) (abs_nonneg _) hCf0
      · simp [φ₂, hp, mul_nonneg hCf0 hCg0]
    have hL : ∫ ω in Z ⁻¹' K, f (X ω) * g (Y ω) ∂P =
        ∫ p, φ₂ p ∂(P.map fun ω ↦ ((X ω, Z ω), Y ω)) := by
      rw [← integral_indicator (hZ hK),
        integral_map ((hX.prodMk hZ).prodMk hY).aemeasurable hφ₂_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : Z ω ∈ K <;> simp [φ₂, hω]
    let ψ₂ : X₀ × Z₀ → ℝ := ((Set.univ : Set X₀) ×ˢ K).indicator fun q ↦ f q.1 * gbar q.2
    have hψ₂_meas : Measurable ψ₂ :=
      ((hf.comp measurable_fst).mul (hgbar_meas.comp measurable_snd)).indicator
        (MeasurableSet.univ.prod hK)
    have hR : ∫ ω in Z ⁻¹' K, f (X ω) * gbar (Z ω) ∂P =
        ∫ p, ψ₂ p ∂(P.map fun ω ↦ (X ω, Z ω)) := by
      rw [← integral_indicator (hZ hK),
        integral_map (hX.prodMk hZ).aemeasurable hψ₂_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : Z ω ∈ K <;> simp [ψ₂, hω]
    rw [hR, hL, hjointXZ, Measure.integral_compProd hφ₂_int]
    refine integral_congr_ae (Eventually.of_forall fun ⟨x, z⟩ ↦ ?_)
    by_cases hz : z ∈ K
    · simp only [ψ₂, φ₂, hz, Set.mem_prod, Set.mem_univ, true_and, Set.indicator_of_mem,
        IsMarkovKernelMap.toKernel_apply, hPeq, integral_const_mul, gbar]
    · simp [ψ₂, φ₂, hz]
  have hpull : P[(fun ω ↦ f (X ω) * gbar (Z ω)) | mZ.comap Z] =ᵐ[P]
      fun ω ↦ P[(fun ω' ↦ f (X ω')) | mZ.comap Z] ω * gbar (Z ω) :=
    condExp_mul_of_stronglyMeasurable_right hgbarZ_meas.stronglyMeasurable hf_gbar_int hfX_int
  filter_upwards [hcond_fg_eq, hpull, hcond_g] with ω h1 h2 h3
  rw [h1, h2, h3]

/-! ## Appendix A.3 Orthogonal Hilbert Direct Sums and Gaussian Propositions 5, 6, 7 -/

section HilbertOrthogonalDirectSum

variable {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Left orthogonal inclusion $H_1 \toL[\mathbb{R}] H_1 \oplus_2 H_2$ (`WithLp 2 (H₁ × H₂)`). -/
@[expose] noncomputable def inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L .inl ℝ H₁ H₂

/-- Right orthogonal inclusion $H_2 \toL[\mathbb{R}] H_1 \oplus_2 H_2$ (`WithLp 2 (H₁ × H₂)`). -/
@[expose] noncomputable def inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L .inr ℝ H₁ H₂

/-- Adjoint of `WithLp.fstL 2 ℝ H₁ H₂` is `inlL2`. -/
theorem adjoint_fstL2 :
    adjoint (WithLp.fstL 2 ℝ H₁ H₂) = (inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂)) := by
  ext x; apply ext_inner_right ℝ; intro z
  rw [adjoint_inner_left, WithLp.prod_inner_apply]; simp [inlL2]

/-- Adjoint of `WithLp.sndL 2 ℝ H₁ H₂` is `inrL2`. -/
theorem adjoint_sndL2 :
    adjoint (WithLp.sndL 2 ℝ H₁ H₂) = (inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) := by
  ext y; apply ext_inner_right ℝ; intro z
  rw [adjoint_inner_left, WithLp.prod_inner_apply]; simp [inrL2]

/-- Adjoint of `inlL2` is `WithLp.fstL 2 ℝ H₁ H₂`. -/
theorem adjoint_inlL2 :
    adjoint (inlL2 : H₁ →L[ℝ] WithLp 2 (H₁ × H₂)) = WithLp.fstL 2 ℝ H₁ H₂ := by
  rw [← adjoint_fstL2, adjoint_adjoint]

/-- Adjoint of `inrL2` is `WithLp.sndL 2 ℝ H₁ H₂`. -/
theorem adjoint_inrL2 :
    adjoint (inrL2 : H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) = WithLp.sndL 2 ℝ H₁ H₂ := by
  rw [← adjoint_sndL2, adjoint_adjoint]

/-- **Remark 1 (`remark:hilbert-space-orthogonal-decomposition`, `article.tex:2223–2229`)**:
On the orthogonal direct sum $\mathcal{H} = H_1 \oplus_2 H_2$, every bounded operator
$\mathscr{A} : \mathcal{H} \toL[\mathbb{R}] \mathcal{H}$ decomposes into four block operators
$\mathscr{A}_{11}, \mathscr{A}_{12}, \mathscr{A}_{21}, \mathscr{A}_{22}$, and for any $L^2$ random
vector $X = (X_1, X_2)$ on $\mathcal{H}$ with covariance operator $\mathscr{C} = \mathrm{Cov}(X)$,
we have $\mathscr{C}_{11} = \mathrm{Cov}(X_1)$, $\mathscr{C}_{22} = \mathrm{Cov}(X_2)$, and
$\mathscr{C}_{12} = \mathscr{C}_{21}^* = \mathrm{Cov}(X_1, X_2)$. -/
theorem remark1_orthogonal_block_covariance
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (A : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) :
    let π₁ := WithLp.fstL 2 ℝ H₁ H₂
    let π₂ := WithLp.sndL 2 ℝ H₁ H₂
    let ι₁ : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) := inlL2
    let ι₂ : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) := inrL2
    let X : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ ι₁ (X₁ ω) + ι₂ (X₂ ω)
    let C := covOp P X
    (A = ι₁ ∘L (π₁ ∘L A ∘L ι₁) ∘L π₁ + ι₁ ∘L (π₁ ∘L A ∘L ι₂) ∘L π₂ +
         ι₂ ∘L (π₂ ∘L A ∘L ι₁) ∘L π₁ + ι₂ ∘L (π₂ ∘L A ∘L ι₂) ∘L π₂) ∧
    (π₁ ∘L C ∘L ι₁ = covOp P X₁) ∧
    (π₂ ∘L C ∘L ι₂ = covOp P X₂) ∧
    (π₁ ∘L C ∘L ι₂ = crossCovOp P X₁ X₂) ∧
    (adjoint (π₂ ∘L C ∘L ι₁) = crossCovOp P X₁ X₂) := by
  intro π₁ π₂ ι₁ ι₂ X C
  have hX : MemLp X 2 P := (ι₁.comp_memLp' hX₁).add (ι₂.comp_memLp' hX₂)
  have hπ₁X : (fun ω ↦ π₁ (X ω)) = X₁ := by ext ω; simp [X, π₁, ι₁, ι₂, inlL2, inrL2]
  have hπ₂X : (fun ω ↦ π₂ (X ω)) = X₂ := by ext ω; simp [X, π₂, ι₁, ι₂, inlL2, inrL2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext z
    have hz : ι₁ (π₁ z) + ι₂ (π₂ z) = z := by
      apply WithLp.ofLp_injective; ext <;> simp [π₁, π₂, ι₁, ι₂, inlL2, inrL2]
    have hdecomp : ι₁ (π₁ (A z)) + ι₂ (π₂ (A z)) = A z := by
      apply WithLp.ofLp_injective; ext <;> simp [π₁, π₂, ι₁, ι₂, inlL2, inrL2]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    calc A z
        = ι₁ (π₁ (A (ι₁ (π₁ z) + ι₂ (π₂ z)))) + ι₂ (π₂ (A (ι₁ (π₁ z) + ι₂ (π₂ z)))) := by
            rw [hz, hdecomp]
      _ = ι₁ (π₁ (A (ι₁ (π₁ z)))) + ι₁ (π₁ (A (ι₂ (π₂ z)))) +
          ι₂ (π₂ (A (ι₁ (π₁ z)))) + ι₂ (π₂ (A (ι₂ (π₂ z)))) := by
            simp only [map_add]; abel
  · have h11 := crossCovOp_affine hX hX π₁ π₁ 0 0
    simp only [add_zero, hπ₁X] at h11
    dsimp only [C, covOp, ι₁, π₁]; rw [← adjoint_fstL2, ← h11]
  · have h22 := crossCovOp_affine hX hX π₂ π₂ 0 0
    simp only [add_zero, hπ₂X] at h22
    dsimp only [C, covOp, ι₂, π₂]; rw [← adjoint_sndL2, ← h22]
  · have h12 := crossCovOp_affine hX hX π₁ π₂ 0 0
    simp only [add_zero, hπ₁X, hπ₂X] at h12
    dsimp only [C, covOp, ι₂, π₁, π₂]; rw [← adjoint_sndL2, ← h12]
  · have h21 := crossCovOp_affine hX hX π₂ π₁ 0 0
    simp only [add_zero, hπ₁X, hπ₂X] at h21
    dsimp only [C, covOp, ι₁, π₁, π₂]
    rw [← adjoint_fstL2, ← h21, adjoint_crossCovOp hX₁ hX₂]

end HilbertOrthogonalDirectSum

section HilbertGaussianDecomp

variable {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]

/-- **Proposition 5 (`prop:uncorrelated-independence-gaussian`, `article.tex:2233–2236`)**:
Let $X = (X_1, X_2)$ be jointly Gaussian on $\mathcal{H} = H_1 \oplus_2 H_2$. Then $X_1$ and $X_2$
are independent under $P$ if and only if $\mathrm{Cov}_P(X_1, X_2) = 0$. -/
theorem prop5_gaussian_indep_iff_crossCov_zero
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    [IsGaussian (P.map fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))] :
    IndepFun X₁ X₂ P ↔ crossCovOp P X₁ X₂ = 0 := by
  let Z : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (X₁ ω) + inrL2 (X₂ ω)
  have hZm : Measurable Z :=
    (inlL2.continuous.measurable.comp hX₁).add (inrL2.continuous.measurable.comp hX₂)
  have htoLp_meas : Measurable (WithLp.toLp 2 : H₁ × H₂ → WithLp 2 (H₁ × H₂)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.measurable
  have hmap_toLp : P.map Z = (P.map fun ω ↦ (X₁ ω, X₂ ω)).map (WithLp.toLp 2) := by
    rw [Measure.map_map htoLp_meas (hX₁.prodMk hX₂)]
    congr 1; ext ω
    apply WithLp.ofLp_injective; ext <;> simp [Z, inlL2, inrL2]
  have hX₁_eq : X₁ = WithLp.fstL 2 ℝ H₁ H₂ ∘ Z := by ext ω; simp [Z, inlL2, inrL2]
  have hX₂_eq : X₂ = WithLp.sndL 2 ℝ H₁ H₂ ∘ Z := by ext ω; simp [Z, inlL2, inrL2]
  have hG₁ : IsGaussian (P.map X₁) := by
    have : P.map X₁ = (P.map Z).map (WithLp.fstL 2 ℝ H₁ H₂) := by
      rw [Measure.map_map (WithLp.fstL 2 ℝ H₁ H₂).continuous.measurable hZm, ← hX₁_eq]
    rw [this]; exact isGaussian_map_of_measurable (WithLp.fstL 2 ℝ H₁ H₂).continuous.measurable
  have hG₂ : IsGaussian (P.map X₂) := by
    have : P.map X₂ = (P.map Z).map (WithLp.sndL 2 ℝ H₁ H₂) := by
      rw [Measure.map_map (WithLp.sndL 2 ℝ H₁ H₂).continuous.measurable hZm, ← hX₂_eq]
    rw [this]; exact isGaussian_map_of_measurable (WithLp.sndL 2 ℝ H₁ H₂).continuous.measurable
  have hZ_mem : MemLp Z 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).1 IsGaussian.memLp_two_id
  have hX₁_mem : MemLp X₁ 2 P := by
    rw [hX₁_eq]; exact (WithLp.fstL 2 ℝ H₁ H₂).comp_memLp' hZ_mem
  have hX₂_mem : MemLp X₂ 2 P := by
    rw [hX₂_eq]; exact (WithLp.sndL 2 ℝ H₁ H₂).comp_memLp' hZ_mem
  let ι₁ : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) := inlL2
  let ι₂ : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) := inrL2
  have hmZ' : P[Z] = ι₁ (P[X₁]) + ι₂ (P[X₂]) := by
    have hι₁ : MemLp (fun ω ↦ ι₁ (X₁ ω)) 2 P := ι₁.comp_memLp' hX₁_mem
    have hι₂ : MemLp (fun ω ↦ ι₂ (X₂ ω)) 2 P := ι₂.comp_memLp' hX₂_mem
    change ∫ ω, (ι₁ (X₁ ω) + ι₂ (X₂ ω)) ∂P = ι₁ (P[X₁]) + ι₂ (P[X₂])
    rw [integral_add (hι₁.integrable one_le_two) (hι₂.integrable one_le_two),
      ι₁.integral_comp_comm (hX₁_mem.integrable one_le_two),
      ι₂.integral_comp_comm (hX₂_mem.integrable one_le_two)]
  have hmZ : (P.map Z)[id] = ι₁ ((P.map X₁)[id]) + ι₂ ((P.map X₂)[id]) := by
    rw [integral_map hZm.aemeasurable aestronglyMeasurable_id,
      integral_map hX₁.aemeasurable aestronglyMeasurable_id,
      integral_map hX₂.aemeasurable aestronglyMeasurable_id]
    exact hmZ'
  have hquad : ∀ t : WithLp 2 (H₁ × H₂),
      ⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ =
        ⟪centeredCovarianceOperator (P.map X₁) (WithLp.ofLp t).1, (WithLp.ofLp t).1⟫_ℝ +
        ⟪centeredCovarianceOperator (P.map X₂) (WithLp.ofLp t).2, (WithLp.ofLp t).2⟫_ℝ +
        2 * ⟪crossCovOp P X₁ X₂ (WithLp.ofLp t).2, (WithLp.ofLp t).1⟫_ℝ := by
    intro t
    rw [← covOp_eq_centeredCovarianceOperator hZ_mem,
      ← covOp_eq_centeredCovarianceOperator hX₁_mem,
      ← covOp_eq_centeredCovarianceOperator hX₂_mem,
      covOp, inner_crossCovOp hZ_mem hZ_mem t t,
      covOp, inner_crossCovOp hX₁_mem hX₁_mem,
      covOp, inner_crossCovOp hX₂_mem hX₂_mem,
      inner_crossCovOp hX₁_mem hX₂_mem]
    have hX₁c : MemLp (fun ω ↦ X₁ ω - P[X₁]) 2 P := hX₁_mem.sub (memLp_const (P[X₁]))
    have hX₂c : MemLp (fun ω ↦ X₂ ω - P[X₂]) 2 P := hX₂_mem.sub (memLp_const (P[X₂]))
    have hu := memLp_inner_right hX₁c (WithLp.ofLp t).1
    have hv := memLp_inner_right hX₂c (WithLp.ofLp t).2
    have heq : (fun ω ↦ ⟪Z ω - P[Z], t⟫_ℝ * ⟪Z ω - P[Z], t⟫_ℝ) =
        fun ω ↦ (⟪X₁ ω - P[X₁], (WithLp.ofLp t).1⟫_ℝ *
            ⟪X₁ ω - P[X₁], (WithLp.ofLp t).1⟫_ℝ +
          ⟪X₂ ω - P[X₂], (WithLp.ofLp t).2⟫_ℝ *
            ⟪X₂ ω - P[X₂], (WithLp.ofLp t).2⟫_ℝ) +
          2 * (⟪X₁ ω - P[X₁], (WithLp.ofLp t).1⟫_ℝ *
            ⟪X₂ ω - P[X₂], (WithLp.ofLp t).2⟫_ℝ) := by
      ext ω
      have hsub : Z ω - P[Z] = ι₁ (X₁ ω - P[X₁]) + ι₂ (X₂ ω - P[X₂]) := by
        simp only [Z, ι₁, ι₂, hmZ', map_sub]; abel
      rw [hsub, WithLp.prod_inner_apply]
      simp only [ι₁, ι₂, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inlL2, inrL2,
        ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, add_zero, zero_add]
      ring
    have huu := integrable_fun_mul hu hu
    have hvv := integrable_fun_mul hv hv
    have huv := integrable_fun_mul hu hv
    have huuvv : Integrable (fun ω ↦
        ⟪X₁ ω - P[X₁], (WithLp.ofLp t).1⟫_ℝ * ⟪X₁ ω - P[X₁], (WithLp.ofLp t).1⟫_ℝ +
          ⟪X₂ ω - P[X₂], (WithLp.ofLp t).2⟫_ℝ * ⟪X₂ ω - P[X₂], (WithLp.ofLp t).2⟫_ℝ) P :=
      huu.add hvv
    rw [heq, integral_add huuvv (huv.const_mul 2), integral_add huu hvv, integral_const_mul]
  have : IsProbabilityMeasure (P.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω ↦ (X₁ ω, X₂ ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX₁.prodMk hX₂).aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable,
    ← charFun_eq_prod_iff, ← hmap_toLp]
  constructor
  · intro hchar
    ext h₂; apply ext_inner_right ℝ; intro h₁
    rw [zero_apply, inner_zero_left]
    let t : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (h₁, h₂)
    have ht := hchar t
    rw [IsGaussian.charFun_inner_eq, IsGaussian.charFun_inner_eq,
      IsGaussian.charFun_inner_eq, ← Complex.exp_add] at ht
    have hmean_sum : ⟪t, (P.map Z)[id]⟫_ℝ =
        ⟪(WithLp.ofLp t).1, (P.map X₁)[id]⟫_ℝ + ⟪(WithLp.ofLp t).2, (P.map X₂)[id]⟫_ℝ := by
      rw [hmZ, WithLp.prod_inner_apply]; simp [ι₁, ι₂, inlL2, inrL2]
    have hexp_ne : cexp (↑⟪t, (P.map Z)[id]⟫_ℝ * I) ≠ 0 := Complex.exp_ne_zero _
    let q₁ : ℝ := ⟪centeredCovarianceOperator (P.map X₁) (WithLp.ofLp t).1, (WithLp.ofLp t).1⟫_ℝ
    let q₂ : ℝ := ⟪centeredCovarianceOperator (P.map X₂) (WithLp.ofLp t).2, (WithLp.ofLp t).2⟫_ℝ
    have hsplit1 : (↑⟪t, (P.map Z)[id]⟫_ℝ * I -
        ↑⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2 : ℂ) =
        ↑⟪t, (P.map Z)[id]⟫_ℝ * I +
          (-(↑⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2)) := by ring
    have hsplit2 : (↑⟪(WithLp.ofLp t).1, (P.map X₁)[id]⟫_ℝ * I - ↑q₁ / 2 +
        (↑⟪(WithLp.ofLp t).2, (P.map X₂)[id]⟫_ℝ * I - ↑q₂ / 2) : ℂ) =
        ↑⟪t, (P.map Z)[id]⟫_ℝ * I + (-(↑(q₁ + q₂) / 2)) := by
      rw [hmean_sum]; push_cast; ring
    change cexp (↑⟪t, (P.map Z)[id]⟫_ℝ * I -
        ↑⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2) =
      cexp (↑⟪(WithLp.ofLp t).1, (P.map X₁)[id]⟫_ℝ * I - ↑q₁ / 2 +
        (↑⟪(WithLp.ofLp t).2, (P.map X₂)[id]⟫_ℝ * I - ↑q₂ / 2)) at ht
    rw [hsplit1, hsplit2, Complex.exp_add, Complex.exp_add] at ht
    have hreal_exp := mul_left_cancel₀ hexp_ne ht
    have hre_exp : Real.exp (-⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2) =
        Real.exp (-(q₁ + q₂) / 2) := by
      have h1 : (-(↑⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2) : ℂ) =
          ↑(-⟪centeredCovarianceOperator (P.map Z) t, t⟫_ℝ / 2) := by push_cast; ring
      have h2 : (-(↑(q₁ + q₂) / 2) : ℂ) = ↑(-(q₁ + q₂) / 2) := by push_cast; ring
      rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hreal_exp
      exact Complex.ofReal_injective hreal_exp
    have hinj := Real.exp_injective hre_exp
    have hq := hquad t
    dsimp only [q₁, q₂] at hinj
    rw [hq] at hinj
    dsimp only [t] at hinj
    linarith
  · intro hzero t
    rw [IsGaussian.charFun_inner_eq, IsGaussian.charFun_inner_eq,
      IsGaussian.charFun_inner_eq, ← Complex.exp_add, hquad t, hzero]
    have hmean_sum : ⟪t, (P.map Z)[id]⟫_ℝ =
        ⟪(WithLp.ofLp t).1, (P.map X₁)[id]⟫_ℝ + ⟪(WithLp.ofLp t).2, (P.map X₂)[id]⟫_ℝ := by
      rw [hmZ, WithLp.prod_inner_apply]; simp [ι₁, ι₂, inlL2, inrL2]
    rw [hmean_sum]
    simp only [zero_apply, inner_zero_left, mul_zero, add_zero]
    congr 1; push_cast; ring

/-- **Proposition 6 (`prop:linear-transformation-gaussian`, `article.tex:2246–2249`)**:
If $X$ is Gaussian on $H_1$ with mean $\mu$ and covariance operator $\mathscr{C}$, $\mathscr{A} :
H_1 \toL[\mathbb{R}] H_2$ is a bounded linear operator, and $z \in H_2$, then $Y = \mathscr{A} X +
z$ is Gaussian on $H_2$ with mean $\mathscr{A}\mu + z$ and covariance operator
$\mathscr{A} \mathscr{C} \mathscr{A}^*$. -/
theorem prop6_gaussian_affine_map
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → H₁} (hX : Measurable X) [IsGaussian (P.map X)]
    (A : H₁ →L[ℝ] H₂) (z : H₂) :
    let Y : Ω → H₂ := fun ω ↦ A (X ω) + z
    IsGaussian (P.map Y) ∧
      P[Y] = A (P[X]) + z ∧
      covOp P Y = A ∘L covOp P X ∘L adjoint A := by
  intro Y
  have hX_lp2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 IsGaussian.memLp_two_id
  have hAX_lp2 : MemLp (fun ω ↦ A (X ω)) 2 P := A.comp_memLp' hX_lp2
  have hYm : Measurable Y := (A.continuous.measurable.comp hX).add measurable_const
  have hY_gauss : IsGaussian (P.map Y) := by
    apply isGaussian_of_isGaussian_map
    intro L
    have hLY : (P.map Y).map L = ((P.map X).map (L.comp A)).map (· + L z) := by
      rw [Measure.map_map L.continuous.measurable hYm,
        Measure.map_map (L.comp A).continuous.measurable hX,
        Measure.map_map (measurable_add_const (L z)) ((L.comp A).continuous.measurable.comp hX)]
      congr 1; ext ω; simp [Y, map_add]
    rw [hLY]
    have hLA : IsGaussian ((P.map X).map (L.comp A)) :=
      isGaussian_map_of_measurable (L.comp A).continuous.measurable
    rw [IsGaussian.eq_gaussianReal ((P.map X).map (L.comp A)) hLA,
      gaussianReal_map_add_const]
    infer_instance
  refine ⟨hY_gauss, ?_, crossCovOp_affine hX_lp2 hX_lp2 A A z z⟩
  rw [integral_add (hAX_lp2.integrable one_le_two) (integrable_const z),
    A.integral_comp_comm (hX_lp2.integrable one_le_two), integral_const, probReal_univ, one_smul]

/-- **Proposition 7 (`prop:gaussian-conditional-distribution`, `article.tex:2268–2285`)**:
Let $X = (X_1, X_2)$ be mean-zero jointly Gaussian on $\mathcal{H} = H_1 \oplus_2 H_2$ with
$\mathscr{C}_{11} = \mathrm{Cov}(X_1)$, $\mathscr{C}_{22} = \mathrm{Cov}(X_2)$, and
$\mathscr{C}_{12} = \mathscr{C}_{21}^* = \mathrm{Cov}(X_1, X_2)$. If $\mathscr{C}_{22}$ is
injective and $\mathscr{A} : H_2 \toL[\mathbb{R}] H_1$ is the bounded linear extension of
$\mathscr{C}_{12} \mathscr{C}_{22}^\dagger$ satisfying $\mathscr{A} \circ \mathscr{C}_{22} =
\mathscr{C}_{12}$, then the conditional distribution of $X_1$ given $X_2$ is the Gaussian kernel
$x_2 \mapsto \mathcal{N}(\mathscr{A} x_2,\; \mathscr{C}_{11} - \mathscr{A} \mathscr{C}_{21})$ on
$H_1$, with $\mathbb{E}[X_1 \mid X_2] =^{\mathrm{a.s.}} \mathscr{A} X_2$ and residual covariance
$\mathrm{Cov}(X_1 - \mathscr{A} X_2) = \mathscr{C}_{11} - \mathscr{A} \mathscr{C}_{21}$. -/
theorem prop7_gaussian_condDistrib
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    [IsGaussian (P.map fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))]
    (hm₁ : P[X₁] = 0) (hm₂ : P[X₂] = 0)
    (_hker : LinearMap.ker (covOp P X₂ : H₂ →ₗ[ℝ] H₂) = ⊥)
    (A : H₂ →L[ℝ] H₁) (hA : A ∘L covOp P X₂ = crossCovOp P X₁ X₂) :
    let C_cond : H₁ →L[ℝ] H₁ := covOp P X₁ - A ∘L crossCovOp P X₂ X₁
    IsRegularCondDistrib P X₂ X₁ (fun x₂ ↦ hilbertGaussian (A x₂) C_cond) ∧
      P[X₁ | (inferInstance : MeasurableSpace H₂).comap X₂] =ᵐ[P] (fun ω ↦ A (X₂ ω)) ∧
      covOp P (fun ω ↦ X₁ ω - A (X₂ ω)) = C_cond := by
  intro C_cond
  let W : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (X₁ ω) + inrL2 (X₂ ω)
  have hWm : Measurable W :=
    (inlL2.continuous.measurable.comp hX₁).add (inrL2.continuous.measurable.comp hX₂)
  have hW_lp2 : MemLp W 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hWm.aemeasurable).1 IsGaussian.memLp_two_id
  have hX₁_mem : MemLp X₁ 2 P := by
    have : X₁ = WithLp.fstL 2 ℝ H₁ H₂ ∘ W := by ext ω; simp [W, inlL2, inrL2]
    rw [this]; exact (WithLp.fstL 2 ℝ H₁ H₂).comp_memLp' hW_lp2
  have hX₂_mem : MemLp X₂ 2 P := by
    have : X₂ = WithLp.sndL 2 ℝ H₁ H₂ ∘ W := by ext ω; simp [W, inlL2, inrL2]
    rw [this]; exact (WithLp.sndL 2 ℝ H₁ H₂).comp_memLp' hW_lp2
  have hAX₂_mem : MemLp (fun ω ↦ A (X₂ ω)) 2 P := A.comp_memLp' hX₂_mem
  let Z : Ω → H₁ := fun ω ↦ X₁ ω - A (X₂ ω)
  have hZm : Measurable Z := hX₁.sub (A.continuous.measurable.comp hX₂)
  have hZ_mem : MemLp Z 2 P := hX₁_mem.sub hAX₂_mem
  let T : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
    inlL2 ∘L (WithLp.fstL 2 ℝ H₁ H₂ - A ∘L WithLp.sndL 2 ℝ H₁ H₂) +
      inrL2 ∘L WithLp.sndL 2 ℝ H₁ H₂
  have hTW : (fun ω ↦ inlL2 (Z ω) + inrL2 (X₂ ω)) = T ∘ W := by
    ext ω; apply WithLp.ofLp_injective; ext <;> simp [T, W, Z, inlL2, inrL2]
  have hZX₂_gauss :
      IsGaussian (P.map fun ω ↦ (inlL2 (Z ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂))) := by
    have hmapT : P.map (fun ω ↦ inlL2 (Z ω) + inrL2 (X₂ ω)) = (P.map W).map T := by
      rw [hTW, ← Measure.map_map T.continuous.measurable hWm]
    rw [hmapT]; exact isGaussian_map_of_measurable T.continuous.measurable
  have hZm0 : P[Z] = 0 := by
    change ∫ ω, (X₁ ω - A (X₂ ω)) ∂P = 0
    rw [integral_sub (hX₁_mem.integrable one_le_two) (hAX₂_mem.integrable one_le_two),
      A.integral_comp_comm (hX₂_mem.integrable one_le_two), hm₁, hm₂, map_zero, sub_zero]
  have hcov_ZX₂ : crossCovOp P Z X₂ = 0 := by
    ext h₂; apply ext_inner_right ℝ; intro h₁
    rw [zero_apply, inner_zero_left, inner_crossCovOp hZ_mem hX₂_mem h₁ h₂]
    have hexp : (fun ω ↦ ⟪Z ω - P[Z], h₁⟫_ℝ * ⟪X₂ ω - P[X₂], h₂⟫_ℝ) =
        fun ω ↦ ⟪X₁ ω - P[X₁], h₁⟫_ℝ * ⟪X₂ ω - P[X₂], h₂⟫_ℝ -
          ⟪X₂ ω - P[X₂], adjoint A h₁⟫_ℝ * ⟪X₂ ω - P[X₂], h₂⟫_ℝ := by
      ext ω; simp only [Z, hZm0, hm₁, hm₂, sub_zero, inner_sub_left, adjoint_inner_right]; ring
    have hX₁c : MemLp (fun ω ↦ X₁ ω - P[X₁]) 2 P := hX₁_mem.sub (memLp_const (P[X₁]))
    have hX₂c : MemLp (fun ω ↦ X₂ ω - P[X₂]) 2 P := hX₂_mem.sub (memLp_const (P[X₂]))
    have hu₁ := memLp_inner_right hX₁c h₁
    have hu₂ := memLp_inner_right hX₂c (adjoint A h₁)
    have hv := memLp_inner_right hX₂c h₂
    rw [hexp, integral_sub (integrable_fun_mul hu₁ hv) (integrable_fun_mul hu₂ hv),
      ← inner_crossCovOp hX₁_mem hX₂_mem h₁ h₂,
      ← inner_crossCovOp hX₂_mem hX₂_mem (adjoint A h₁) h₂,
      ← covOp, adjoint_inner_right, ← ContinuousLinearMap.comp_apply A, hA, sub_self]
  have hindep : IndepFun Z X₂ P :=
    (prop5_gaussian_indep_iff_crossCov_zero P hZm hX₂).2 hcov_ZX₂
  have hcov_Z : covOp P Z = C_cond := by
    ext u; apply ext_inner_right ℝ; intro v
    rw [covOp, inner_crossCovOp hZ_mem hZ_mem v u]
    have hsplit : (fun ω ↦ ⟪Z ω - P[Z], v⟫_ℝ * ⟪Z ω - P[Z], u⟫_ℝ) =
        fun ω ↦ (⟪X₁ ω - P[X₁], v⟫_ℝ * ⟪X₁ ω - P[X₁], u⟫_ℝ -
            ⟪X₂ ω - P[X₂], adjoint A v⟫_ℝ * ⟪X₁ ω - P[X₁], u⟫_ℝ) -
          ⟪Z ω - P[Z], v⟫_ℝ * ⟪X₂ ω - P[X₂], adjoint A u⟫_ℝ := by
      ext ω; simp only [Z, hZm0, hm₁, hm₂, sub_zero, inner_sub_left, adjoint_inner_right]; ring
    have hX₁c : MemLp (fun ω ↦ X₁ ω - P[X₁]) 2 P := hX₁_mem.sub (memLp_const (P[X₁]))
    have hX₂c : MemLp (fun ω ↦ X₂ ω - P[X₂]) 2 P := hX₂_mem.sub (memLp_const (P[X₂]))
    have hZc : MemLp (fun ω ↦ Z ω - P[Z]) 2 P := hZ_mem.sub (memLp_const (P[Z]))
    have h₁v := memLp_inner_right hX₁c v
    have h₁u := memLp_inner_right hX₁c u
    have h₂Au := memLp_inner_right hX₂c (adjoint A u)
    have h₂Av := memLp_inner_right hX₂c (adjoint A v)
    have hZv := memLp_inner_right hZc v
    have hdiff₁ : Integrable (fun ω ↦
        ⟪X₁ ω - P[X₁], v⟫_ℝ * ⟪X₁ ω - P[X₁], u⟫_ℝ -
          ⟪X₂ ω - P[X₂], adjoint A v⟫_ℝ * ⟪X₁ ω - P[X₁], u⟫_ℝ) P :=
      (integrable_fun_mul h₁v h₁u).sub (integrable_fun_mul h₂Av h₁u)
    rw [hsplit, integral_sub hdiff₁ (integrable_fun_mul hZv h₂Au),
      integral_sub (integrable_fun_mul h₁v h₁u) (integrable_fun_mul h₂Av h₁u),
      ← inner_crossCovOp hX₁_mem hX₁_mem v u,
      ← inner_crossCovOp hX₂_mem hX₁_mem (adjoint A v) u,
      ← inner_crossCovOp hZ_mem hX₂_mem v (adjoint A u),
      hcov_ZX₂]
    simp only [C_cond, covOp, sub_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, zero_apply, inner_zero_left, sub_zero, inner_sub_left]
    rw [adjoint_inner_right]
  have hZ_gauss : IsGaussian (P.map Z) := by
    let W' : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ inlL2 (Z ω) + inrL2 (X₂ ω)
    have hW'm : Measurable W' :=
      (inlL2.continuous.measurable.comp hZm).add (inrL2.continuous.measurable.comp hX₂)
    have hZ_eq : Z = WithLp.fstL 2 ℝ H₁ H₂ ∘ W' := by ext ω; simp [W', inlL2, inrL2]
    have : P.map Z = (P.map W').map (WithLp.fstL 2 ℝ H₁ H₂) := by
      rw [Measure.map_map (WithLp.fstL 2 ℝ H₁ H₂).continuous.measurable hW'm, ← hZ_eq]
    rw [this]; exact isGaussian_map_of_measurable (WithLp.fstL 2 ℝ H₁ H₂).continuous.measurable
  have hC_pos : C_cond.IsPositive := by
    rw [← hcov_Z, covOp_eq_centeredCovarianceOperator hZ_mem]
    exact isPositive_centeredCovarianceOperator (P.map Z)
  have hC_tc :
      C_cond ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H₁ H₁).finiteSubmodule := by
    rw [← hcov_Z, covOp_eq_centeredCovarianceOperator hZ_mem]
    exact centeredCovarianceOperator_mem_traceClass
      ((memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).2 hZ_mem)
  have hshift : ∀ x₂ : H₂,
      (P.map Z).map (fun z ↦ A x₂ + z) = hilbertGaussian (A x₂) C_cond := by
    intro x₂
    let Yx : Ω → H₁ := fun ω ↦ ContinuousLinearMap.id ℝ H₁ (Z ω) + A x₂
    have hYxm : Measurable Yx := hZm.add measurable_const
    have hmapZ : (P.map Z).map (fun z ↦ A x₂ + z) = P.map Yx := by
      rw [Measure.map_map (measurable_const_add (A x₂)) hZm]
      congr 1; ext ω; simp [Yx, add_comm]
    have h6 := prop6_gaussian_affine_map P hZm (ContinuousLinearMap.id ℝ H₁) (A x₂)
    have : IsGaussian ((P.map Z).map (fun z ↦ A x₂ + z)) := by rw [hmapZ]; exact h6.1
    apply IsGaussian.ext_centeredCovarianceOperator
    · rw [hmapZ, integral_map hYxm.aemeasurable aestronglyMeasurable_id]
      change P[Yx] = (hilbertGaussian (A x₂) C_cond)[id]
      rw [h6.2.1, ContinuousLinearMap.id_apply, hZm0, zero_add, integral_id_hilbertGaussian]
    · have hmem' : MemLp Yx 2 P := hZ_mem.add (memLp_const (A x₂))
      rw [hmapZ, ← covOp_eq_centeredCovarianceOperator hmem', h6.2.2,
        adjoint_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hcov_Z,
        centeredCovarianceOperator_hilbertGaussian (A x₂) hC_pos hC_tc]
  have hQ₀ : IsRegularCondDistrib P X₂ Z (fun _ ↦ P.map Z) := by
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
    refine ⟨⟨fun _ ↦ inferInstance, fun _ _ ↦ measurable_const⟩, fun B G hB hG ↦ ?_⟩
    have hind_set := hindep.symm.measure_inter_preimage_eq_mul B G hB hG
    rw [Measure.real, hind_set, ENNReal.toReal_mul, integral_const, smul_eq_mul]
    congr 1
    · simp [Measure.real, Measure.map_apply hX₂ hB]
    · simp [Measure.real, Measure.map_apply hZm hG]
  have hφ : Measurable (fun p : H₂ × H₁ ↦ A p.1 + p.2) :=
    (A.continuous.measurable.comp measurable_fst).add measurable_snd
  have hsub := (prop3_substitution_condDistrib hX₂ hZm hQ₀ hφ).1
  have hX₁_decomp : (fun ω ↦ A (X₂ ω) + Z ω) = X₁ := by ext ω; simp [Z]
  have hQZ_eq : (fun x₂ ↦ (P.map Z).map (fun z ↦ A x₂ + z)) =
      fun x₂ ↦ hilbertGaussian (A x₂) C_cond := by ext x₂ : 1; exact hshift x₂
  rw [hX₁_decomp, hQZ_eq] at hsub
  have hZ_meas_comap : StronglyMeasurable[(inferInstance : MeasurableSpace H₁).comap Z] Z :=
    stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
  have hcondExp_Z : P[Z | (inferInstance : MeasurableSpace H₂).comap X₂] =ᵐ[P] 0 := by
    filter_upwards [condExp_indep_eq hZm.comap_le hX₂.comap_le hZ_meas_comap hindep] with ω hω
    rw [hω, hZm0]; rfl
  have hAX₂_meas : StronglyMeasurable[(inferInstance : MeasurableSpace H₂).comap X₂]
      (fun ω ↦ A (X₂ ω)) :=
    A.continuous.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hAX₂_int : Integrable (fun ω ↦ A (X₂ ω)) P := hAX₂_mem.integrable one_le_two
  have hcondExp_AX₂ :
      P[(fun ω ↦ A (X₂ ω)) | (inferInstance : MeasurableSpace H₂).comap X₂] =
        fun ω ↦ A (X₂ ω) :=
    condExp_of_stronglyMeasurable hX₂.comap_le hAX₂_meas hAX₂_int
  have hcondExp_X₁ :
      P[X₁ | (inferInstance : MeasurableSpace H₂).comap X₂] =ᵐ[P] fun ω ↦ A (X₂ ω) := by
    have hsum : ((fun ω ↦ A (X₂ ω)) + Z) = X₁ := by ext ω; simp [Z]
    rw [← hsum]
    filter_upwards [condExp_add hAX₂_int (hZ_mem.integrable one_le_two) _,
      hcondExp_Z] with ω hadd hz
    rw [hadd, Pi.add_apply, hcondExp_AX₂, hz, Pi.zero_apply, add_zero]
  exact ⟨hsub, hcondExp_X₁, hcov_Z⟩

/-- **Finite-dimensional specialization of Proposition 7 (`article.tex:2268–2285`)**: when $H_2$ is
finite-dimensional and $\mathscr{C}_{22} = \mathrm{Cov}(X_2)$ is injective, $\mathscr{C}_{22}$ has
a bounded linear inverse on $H_2$, so $\mathscr{A} = \mathscr{C}_{12} \mathscr{C}_{22}^{-1} : H_2
\toL[\mathbb{R}] H_1$ exists automatically without any additional range hypothesis. -/
theorem prop7_gaussian_condDistrib_finDim [FiniteDimensional ℝ H₂]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → H₁} {X₂ : Ω → H₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    [IsGaussian (P.map fun ω ↦ (inlL2 (X₁ ω) + inrL2 (X₂ ω) : WithLp 2 (H₁ × H₂)))]
    (hm₁ : P[X₁] = 0) (hm₂ : P[X₂] = 0)
    (hker : LinearMap.ker (covOp P X₂ : H₂ →ₗ[ℝ] H₂) = ⊥) :
    ∃! A : H₂ →L[ℝ] H₁,
      A ∘L covOp P X₂ = crossCovOp P X₁ X₂ ∧
      IsRegularCondDistrib P X₂ X₁
        (fun x₂ ↦ hilbertGaussian (A x₂) (covOp P X₁ - A ∘L crossCovOp P X₂ X₁)) ∧
      P[X₁ | (inferInstance : MeasurableSpace H₂).comap X₂] =ᵐ[P] (fun ω ↦ A (X₂ ω)) := by
  have hinj : Function.Injective (covOp P X₂ : H₂ →ₗ[ℝ] H₂) :=
    LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective (covOp P X₂ : H₂ →ₗ[ℝ] H₂) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eL : H₂ ≃ₗ[ℝ] H₂ := LinearEquiv.ofBijective (covOp P X₂ : H₂ →ₗ[ℝ] H₂) hbij
  let eCLM : H₂ ≃L[ℝ] H₂ := eL.toContinuousLinearEquiv
  let A : H₂ →L[ℝ] H₁ := crossCovOp P X₁ X₂ ∘L eCLM.symm.toContinuousLinearMap
  have hA : A ∘L covOp P X₂ = crossCovOp P X₁ X₂ := by
    ext y
    simp only [A, ContinuousLinearMap.coe_comp, Function.comp_apply]
    change crossCovOp P X₁ X₂ (eL.symm (eL y)) = crossCovOp P X₁ X₂ y
    rw [eL.symm_apply_apply]
  have hp7 := prop7_gaussian_condDistrib P hX₁ hX₂ hm₁ hm₂ hker A hA
  refine ⟨A, ⟨hA, hp7.1, hp7.2.1⟩, ?_⟩
  rintro A' ⟨hA', _, _⟩
  ext y
  have hy : y = covOp P X₂ (eL.symm y) := (eL.apply_symm_apply y).symm
  rw [hy, ← ContinuousLinearMap.comp_apply A', ← ContinuousLinearMap.comp_apply A, hA', hA]

end HilbertGaussianDecomp

end Papers.arxiv_2101_07108
