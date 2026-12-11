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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.CentralLimitTheorem.UniformIntegrability
public import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Uniform Convergence of Random Variables (Appendix B, Part 1)

Formalization of **Appendix B (`app:uniform-convergence`, `article.tex:2304–2621`)** of Lundborg,
Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications
to Functional Data Analysis* (`arXiv:2101.07108v3`):

- **Definition 3 (`def:conv`, `article.tex:2312–2331`)**: `dBL`, `UniformlyConvergesInDistrib`,
  `UniformlyConvergesInProb`.
- **Proposition 8 (`prop:alternative-definition-uniform-convergence`, `article.tex:2335–2347`)**:
  `prop8_uniform_conv_distrib_seq_iff`, `prop8_uniform_conv_prob_seq_iff`,
  `prop8_uniform_conv_seq_iff`.
- **Proposition 9 (`prop:uniform-continuous-mapping-theorem`, `article.tex:2354–2360`)**:
  `prop9_uniform_continuous_mapping_distrib`, `prop9_uniform_continuous_mapping_prob`,
  `prop9_uniform_continuous_mapping`.
- **Definition 4 (`def:tight`, `article.tex:2370–2379`)**: `IsTightMeasureFamily`,
  `IsUniformlyTight`, `IsSequentiallyTight`, `IsRelativelyCompactMeasureFamily`, and Prokhorov's
  Polish equivalence `isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily`.
- **Proposition 10 (`article.tex:2383–2389`)**: `prop10_uniform_conv_prob_continuous_of_tight`.
- **Definition 5 (`article.tex:2408–2414`)**: `IsUniformlyAbsContMeasure`, `IsUniformlyAbsCont`.
- **Proposition 11 (`prop:uniform-absolute-continuity-and-uniform-integrability`,
  `article.tex:2419–2422`)**: `prop11_uniform_abs_cont_iff_uniform_integrable`.
- **Proposition 12 (`prop:uniformly-absolutely-continuous-under-domination`,
  `article.tex:2432–2435`)**: `prop12_uniform_abs_cont_domination` (with explicit uniform tightness
  hypothesis used in `article.tex:2430, 2437`) and `prop12_missing_tightness_counterexample`.
- **Corollary 1 (`corollary:uniform-absolute-continuity-wrt-lebesgue-iff-wrt-gaussian`,
  `article.tex:2463–2466`)**: `uniform_abs_cont_gaussian_imp_lebesgue`,
  `cor1_uniform_abs_cont_lebesgue_iff_gaussian`, and `cor1_missing_tightness_counterexample`.
- **Theorem 9 (`thm:independent-convolution-preserves-uniform-absolute-continuity`,
  `article.tex:2475–2478`)**: `thm9_indep_add_preserves_uniform_abs_cont_lebesgue`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2101_07108

/-! ## 1. Definition 3 & Proposition 8: Uniform Convergence in Distribution and Probability -/

/-- **Bounded-Lipschitz distance $d_{\mathrm{BL}}^P(X, Y)$ (`article.tex:2320–2323`)** between two
random variables $X, Y : \Omega \to E$ under a measure $P$, defined as the bounded-Lipschitz
distance `MeasureTheory.boundedLipDist (P.map X) (P.map Y)` over $\mathrm{BL}_1(E)$. -/
@[expose] noncomputable def dBL {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure Ω) (X Y : Ω → E) : ℝ :=
  MeasureTheory.boundedLipDist (P.map X) (P.map Y)

/-- Expectation supremum representation of `dBL` matching `article.tex:2321`:
$d_{\mathrm{BL}}^P(X, Y) = \sup_{f \in \mathrm{BL}_1(E)} |\mathbb{E}_P[f(X)] - \mathbb{E}_P[f(Y)]|$
whenever $X$ and $Y$ are measurable. -/
theorem dBL_eq_sSup_expectation {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) :
    dBL P X Y =
      sSup {r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet E, r = |∫ ω, f (X ω) ∂P - ∫ ω, f (Y ω) ∂P|} := by
  rw [dBL, MeasureTheory.boundedLipDist_def]
  congr 1
  ext r
  constructor <;> rintro ⟨f, hf, rfl⟩ <;> refine ⟨f, hf, ?_⟩
  · have hcont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf.2
    rw [integral_map hX.aemeasurable hcont.aestronglyMeasurable,
      integral_map hY.aemeasurable hcont.aestronglyMeasurable]
  · have hcont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf.2
    rw [integral_map hX.aemeasurable hcont.aestronglyMeasurable,
      integral_map hY.aemeasurable hcont.aestronglyMeasurable]

theorem dBL_nonneg {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure Ω) (X Y : Ω → E) :
    0 ≤ dBL P X Y :=
  MeasureTheory.boundedLipDist_nonneg (P.map X) (P.map Y)

theorem dBL_comm {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure Ω) (X Y : Ω → E) :
    dBL P X Y = dBL P Y X :=
  MeasureTheory.boundedLipDist_comm (P.map X) (P.map Y)

/-- Pushforward of any probability measure by any map $X : \Omega \to E$ is a probability measure
(since Mathlib maps non-a.e.-measurable functions on non-zero measures to a Dirac mass). -/
theorem isProbabilityMeasure_map_any {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) :
    IsProbabilityMeasure (P.map X) := by
  by_cases hX : AEMeasurable X P
  · exact (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  · have hne : P ≠ 0 := IsProbabilityMeasure.ne_zero P
    have : Nonempty E := Measure.nonempty_of_not_aemeasurable hX
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hX hne]
    infer_instance

theorem ofReal_measureReal_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Set α) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [Measure.real_def]
  exact ENNReal.ofReal_toReal (measure_ne_top μ s)

theorem dBL_le_two {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → E) : dBL P X Y ≤ 2 :=
  MeasureTheory.boundedLipDist_le_two
    ⟨P.map X, isProbabilityMeasure_map_any P X⟩ ⟨P.map Y, isProbabilityMeasure_map_any P Y⟩

theorem dBL_triangle {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Z : Ω → E) : dBL P X Z ≤ dBL P X Y + dBL P Y Z := by
  have := isProbabilityMeasure_map_any P X
  have := isProbabilityMeasure_map_any P Y
  have := isProbabilityMeasure_map_any P Z
  exact MeasureTheory.boundedLipDist_triangle (P.map X) (P.map Y) (P.map Z)

/-- **Definition 3(i) (`def:conv`, `article.tex:2315–2323`)**: $X_{n, \theta}$ converges uniformly
in distribution over $\Theta$ to $X_\theta$ ($X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows}
X_\theta$) if $\lim_{n \to \infty} \sup_{\theta \in \Theta} d_{\mathrm{BL}}^\theta(X_{n, \theta},
X_\theta) = 0$. -/
@[expose] def UniformlyConvergesInDistrib {Θ Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (X_seq : ℕ → Θ → Ω → E) (X : Θ → Ω → E) : Prop :=
  Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦ dBL (P θ) (X_seq n θ) (X θ))) atTop (𝓝 0)

/-- **Definition 3(ii) (`def:conv`, `article.tex:2324–2330`)**: $X_{n, \theta}$ converges uniformly
in probability over $\Theta$ to $X_\theta$ ($X_{n, \theta} \overset{P}{\rightrightarrows} X_\theta$)
if for every $\varepsilon > 0$,
$\lim_{n \to \infty} \sup_{\theta \in \Theta} \mathbb{P}_\theta(\|X_{n, \theta} - X_\theta\| \ge
\varepsilon) = 0$. -/
@[expose] def UniformlyConvergesInProb {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E]
    (P : Θ → Measure Ω) (X_seq : ℕ → Θ → Ω → E) (X : Θ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦ (P θ).real {ω | ε ≤ ‖X_seq n θ ω - X θ ω‖}))
      atTop (𝓝 0)

private lemma tendsto_sSup_range_zero_iff_seq {Θ : Type*} {F : ℕ → Θ → ℝ} {B : ℝ}
    (hnn : ∀ n θ, 0 ≤ F n θ) (hbdd : ∀ n θ, F n θ ≤ B) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦ F n θ)) atTop (𝓝 0) ↔
      ∀ θ_seq : ℕ → Θ, Tendsto (fun n : ℕ ↦ F n (θ_seq n)) atTop (𝓝 0) := by
  constructor
  · intro h θ_seq
    have hB : ∀ n, BddAbove (Set.range fun θ : Θ ↦ F n θ) :=
      fun n ↦ ⟨B, by rintro _ ⟨θ, rfl⟩; exact hbdd n θ⟩
    exact squeeze_zero (fun n ↦ hnn n (θ_seq n))
      (fun n ↦ le_csSup (hB n) ⟨θ_seq n, rfl⟩) h
  · intro h
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      rw [Metric.tendsto_nhds]
      intro ε hε
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq : ∃ᶠ n in atTop, ε ≤ sSup (Set.range fun θ : Θ ↦ F n θ) := by
        refine hnot.mono fun n hn ↦ ?_
        have hs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦ F n θ) :=
          Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact hnn n θ)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn] at hn
        exact not_lt.mp hn
      obtain ⟨k, hk_mono, hk_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
      obtain ⟨θ₀⟩ := hΘ
      have hex_θ : ∀ n : ℕ, ∃ θ : Θ,
          (if ε ≤ sSup (Set.range fun θ' : Θ ↦ F n θ') then ε / 2 ≤ F n θ else True) := by
        intro n
        by_cases hge : ε ≤ sSup (Set.range fun θ' : Θ ↦ F n θ')
        · simp only [hge, ↓reduceIte]
          have hlt : ε / 2 < sSup (Set.range fun θ' : Θ ↦ F n θ') := by linarith
          obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
          exact ⟨θ, hθ.le⟩
        · exact ⟨θ₀, by simp [hge]⟩
      choose θ_seq hθ_seq using hex_θ
      have hlim := (Metric.tendsto_nhds.mp ((h θ_seq).comp hk_mono.tendsto_atTop))
        (ε / 2) (half_pos hε)
      obtain ⟨m, hm⟩ := hlim.exists
      have hge_m : ε / 2 ≤ F (k m) (θ_seq (k m)) := by
        have h1 := hθ_seq (k m)
        simp only [hk_ge m, ↓reduceIte] at h1
        exact h1
      rw [Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_nonneg (hnn (k m) (θ_seq (k m)))] at hm
      linarith
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      have hempty : ∀ n, (Set.range fun θ : Θ ↦ F n θ) = ∅ :=
        fun _ ↦ Set.range_eq_empty _
      simp_rw [hempty, Real.sSup_empty]
      exact tendsto_const_nhds

/-- **Proposition 8(i) (`prop:alternative-definition-uniform-convergence`,
`article.tex:2338–2341`)**:
$X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$ if and only if
$\lim_{n \to \infty} d_{\mathrm{BL}}^{\theta_n}(X_{n, \theta_n}, X_{\theta_n}) = 0$ for every
sequence $(\theta_n)_{n \in \mathbb{N}}$ in $\Theta$. -/
theorem prop8_uniform_conv_distrib_seq_iff {Θ Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (X_seq : ℕ → Θ → Ω → E) (X : Θ → Ω → E) :
    UniformlyConvergesInDistrib P X_seq X ↔
      ∀ θ_seq : ℕ → Θ, Tendsto (fun n : ℕ ↦ dBL (P (θ_seq n)) (X_seq n (θ_seq n)) (X (θ_seq n)))
        atTop (𝓝 0) :=
  tendsto_sSup_range_zero_iff_seq (fun n θ ↦ dBL_nonneg (P θ) (X_seq n θ) (X θ))
    (fun n θ ↦ dBL_le_two (P θ) (X_seq n θ) (X θ))

/-- **Proposition 8(ii) (`prop:alternative-definition-uniform-convergence`,
`article.tex:2342–2346`)**:
$X_{n, \theta} \overset{P}{\rightrightarrows} X_\theta$ if and only if for every sequence
$(\theta_n)_{n \in \mathbb{N}}$ in $\Theta$ and every $\varepsilon > 0$,
$\lim_{n \to \infty} \mathbb{P}_{\theta_n}(\|X_{n, \theta_n} - X_{\theta_n}\| \ge \varepsilon) =
0$. -/
theorem prop8_uniform_conv_prob_seq_iff {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (X_seq : ℕ → Θ → Ω → E) (X : Θ → Ω → E) :
    UniformlyConvergesInProb P X_seq X ↔
      ∀ (θ_seq : ℕ → Θ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ (P (θ_seq n)).real {ω | ε ≤ ‖X_seq n (θ_seq n) ω - X (θ_seq n) ω‖})
          atTop (𝓝 0) := by
  unfold UniformlyConvergesInProb
  constructor
  · intro h θ_seq ε hε
    exact (tendsto_sSup_range_zero_iff_seq (fun _ _ ↦ measureReal_nonneg)
      (fun _ θ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)).1 (h ε hε) θ_seq
  · intro h ε hε
    exact (tendsto_sSup_range_zero_iff_seq (fun _ _ ↦ measureReal_nonneg)
      (fun _ θ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)).2
      fun θ_seq ↦ h θ_seq ε hε

/-- **Proposition 8 (`prop:alternative-definition-uniform-convergence`, `article.tex:2335–2347`)**:
combined sequential characterizations of uniform convergence in distribution and in probability. -/
theorem prop8_uniform_conv_seq_iff {Θ Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (X_seq : ℕ → Θ → Ω → E) (X : Θ → Ω → E) :
    (UniformlyConvergesInDistrib P X_seq X ↔
      ∀ θ_seq : ℕ → Θ, Tendsto (fun n : ℕ ↦ dBL (P (θ_seq n)) (X_seq n (θ_seq n)) (X (θ_seq n)))
        atTop (𝓝 0)) ∧
    (UniformlyConvergesInProb P X_seq X ↔
      ∀ (θ_seq : ℕ → Θ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ ↦ (P (θ_seq n)).real {ω | ε ≤ ‖X_seq n (θ_seq n) ω - X (θ_seq n) ω‖})
          atTop (𝓝 0)) :=
  ⟨prop8_uniform_conv_distrib_seq_iff P X_seq X, prop8_uniform_conv_prob_seq_iff P X_seq X⟩

/-! ## 2. Proposition 9: Uniform Continuous Mapping Theorem -/

/-- Pushforward contraction/Lipschitz scaling for `dBL`: if $\psi : E \to F$ is $L$-Lipschitz,
then $d_{\mathrm{BL}}^P(\psi \circ X, \psi \circ Y) \le \max(L, 1)\,d_{\mathrm{BL}}^P(X, Y)$. -/
theorem dBL_comp_lipschitz_le {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {ψ : E → F} {L : ℝ≥0} (hψ : LipschitzWith L ψ) :
    dBL P (fun ω ↦ ψ (X ω)) (fun ω ↦ ψ (Y ω)) ≤ max (L : ℝ) 1 * dBL P X Y := by
  have := isProbabilityMeasure_map_any P X
  have := isProbabilityMeasure_map_any P Y
  refine MeasureTheory.boundedLipDist_le_of_forall fun f hf ↦ ?_
  have hf_meas : Measurable f := (Metric.continuous_of_mem_lipschitzSet hf.2).measurable
  have hψ_meas : Measurable ψ := hψ.continuous.measurable
  have hmapX : P.map (fun ω ↦ ψ (X ω)) = (P.map X).map ψ :=
    (AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hX).symm
  have hmapY : P.map (fun ω ↦ ψ (Y ω)) = (P.map Y).map ψ :=
    (AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hY).symm
  rw [hmapX, hmapY, integral_map hψ_meas.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hψ_meas.aemeasurable hf_meas.aestronglyMeasurable]
  have hcomp : (fun x ↦ f (ψ x)) ∈ Metric.lipschitzBoundedBySet E (L : ℝ) 1 := by
    obtain ⟨hf_lip, hf_bdd⟩ := Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one.mp hf
    refine Metric.mem_lipschitzBoundedBySet_iff.mpr ⟨fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · simpa only [Real.norm_eq_abs] using hf_bdd (ψ x)
    · have h1 := (hf_lip.comp hψ).dist_le_mul x₁ x₂
      simpa only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_one, one_mul,
        Real.dist_eq] using h1
  exact MeasureTheory.abs_integral_sub_le_of_mem_lipschitzBoundedBySet hcomp

/-- **Proposition 9(i) (`prop:uniform-continuous-mapping-theorem`, `article.tex:2358`)**: if
$X_{n, \theta} \overset{\mathcal{D}}{\rightrightarrows} X_\theta$ and $\psi : E \to F$ is Lipschitz
continuous, then $\psi(X_{n, \theta}) \overset{\mathcal{D}}{\rightrightarrows} \psi(X_\theta)$. -/
theorem prop9_uniform_continuous_mapping_distrib {Θ Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (hconv : UniformlyConvergesInDistrib P X_seq X)
    {ψ : E → F} {L : ℝ≥0} (hψ : LipschitzWith L ψ) :
    UniformlyConvergesInDistrib P (fun n θ ω ↦ ψ (X_seq n θ ω)) (fun θ ω ↦ ψ (X θ ω)) := by
  rw [prop8_uniform_conv_distrib_seq_iff] at hconv ⊢
  intro θ_seq
  refine squeeze_zero (fun n ↦ dBL_nonneg _ _ _)
    (fun n ↦ dBL_comp_lipschitz_le (P (θ_seq n)) (hX_seq n (θ_seq n)) (hX (θ_seq n)) hψ) ?_
  simpa only [mul_zero] using (hconv θ_seq).const_mul (max (L : ℝ) 1)

/-- **Proposition 9(ii) (`prop:uniform-continuous-mapping-theorem`, `article.tex:2359`)**: if
$X_{n, \theta} \overset{P}{\rightrightarrows} X_\theta$ and $\psi : E \to F$ is uniformly
continuous, then $\psi(X_{n, \theta}) \overset{P}{\rightrightarrows} \psi(X_\theta)$. -/
theorem prop9_uniform_continuous_mapping_prob {Θ Ω E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hconv : UniformlyConvergesInProb P X_seq X)
    {ψ : E → F} (hψ : UniformContinuous ψ) :
    UniformlyConvergesInProb P (fun n θ ω ↦ ψ (X_seq n θ ω)) (fun θ ω ↦ ψ (X θ ω)) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hconv ⊢
  intro θ_seq ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hψ ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (hconv θ_seq δ hδ)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 : dist (X_seq n (θ_seq n) ω) (X (θ_seq n) ω) < δ := by
    rwa [dist_eq_norm]
  have h2 := huc h1
  rw [dist_eq_norm] at h2
  linarith

/-- **Proposition 9 (`prop:uniform-continuous-mapping-theorem`, `article.tex:2354–2360`)**:
combined Lipschitz (in distribution) and uniformly continuous (in probability) mapping theorem. -/
theorem prop9_uniform_continuous_mapping {Θ Ω E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX_seq : ∀ n θ, AEMeasurable (X_seq n θ) (P θ))
    (hX : ∀ θ, AEMeasurable (X θ) (P θ)) :
    (∀ {ψ : E → F} {L : ℝ≥0}, LipschitzWith L ψ → UniformlyConvergesInDistrib P X_seq X →
      UniformlyConvergesInDistrib P (fun n θ ω ↦ ψ (X_seq n θ ω)) (fun θ ω ↦ ψ (X θ ω))) ∧
    (∀ {ψ : E → F}, UniformContinuous ψ → UniformlyConvergesInProb P X_seq X →
      UniformlyConvergesInProb P (fun n θ ω ↦ ψ (X_seq n θ ω)) (fun θ ω ↦ ψ (X θ ω))) :=
  ⟨fun hψ hc ↦ prop9_uniform_continuous_mapping_distrib P hX_seq hX hc hψ,
   fun hψ hc ↦ prop9_uniform_continuous_mapping_prob P hc hψ⟩

/-! ## 3. Definition 4, Prokhorov Equivalence & Proposition 10: Tightness -/

/-- **Definition 4(i) (`def:tight`, `article.tex:2373–2375`)**: a family of measures
$(\mu_\theta)_{\theta \in \Theta}$ on $E$ is *tight* if for every $\varepsilon > 0$ there exists a
compact set $K \subseteq E$ such that $\sup_{\theta \in \Theta} \mu_\theta(K^c) < \varepsilon$. -/
@[expose] def IsTightMeasureFamily {Θ E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Θ → Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
    sSup (Set.range fun θ : Θ ↦ (μ θ).real Kᶜ) < ε

/-- **Definition 4(i) (`def:tight`, `article.tex:2374–2375`)**: $(X_\theta)_{\theta \in \Theta}$ is
*uniformly tight* with respect to $\Theta$ if the pushforward family
$(X_\theta(\mathbb{P}_\theta))_{\theta \in \Theta}$ is tight. -/
@[expose] def IsUniformlyTight {Θ Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (X : Θ → Ω → E) : Prop :=
  IsTightMeasureFamily (fun θ : Θ ↦ (P θ).map (X θ))

/-- **Definition 4(ii) (`def:tight`, `article.tex:2376`)**: $(X_{n, \theta})_{n \in \mathbb{N},
\theta \in \Theta}$ is *sequentially tight* with respect to $\Theta$ if for every sequence
$(\theta_n)_{n \in \mathbb{N}}$ in $\Theta$, the pushforward sequence
$(X_{n, \theta_n}(\mathbb{P}_{\theta_n}))_{n \in \mathbb{N}}$ is tight. -/
@[expose] def IsSequentiallyTight {Θ Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E]
    (P : Θ → Measure Ω) (X_seq : ℕ → Θ → Ω → E) : Prop :=
  ∀ θ_seq : ℕ → Θ, IsTightMeasureFamily (fun n : ℕ ↦ (P (θ_seq n)).map (X_seq n (θ_seq n)))

/-- **Definition 4(iii) (`def:tight`, `article.tex:2377–2378`)**: a family of probability measures
$(\mu_\theta)_{\theta \in \Theta}$ is *relatively compact* if every sequence $(\mu_{\theta_n})$ has
a weakly convergent subsequence in `ProbabilityMeasure E`. -/
@[expose] def IsRelativelyCompactMeasureFamily {Θ E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Θ → Measure E) [hprob : ∀ θ, IsProbabilityMeasure (μ θ)] : Prop :=
  ∀ θ_seq : ℕ → Θ, ∃ (k : ℕ → ℕ) (ν : ProbabilityMeasure E),
    StrictMono k ∧
      Tendsto (fun n : ℕ ↦ (μ (θ_seq (k n))).toProbabilityMeasure)
        atTop (𝓝 ν)

/-- Bridge between `IsTightMeasureFamily μ` and Mathlib's `IsTightMeasureSet (Set.range μ)` for
probability measures. -/
theorem isTightMeasureFamily_iff_isTightMeasureSet {Θ E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    (μ : Θ → Measure E) [∀ θ, IsProbabilityMeasure (μ θ)] :
    IsTightMeasureFamily μ ↔ IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      let η : ℝ := if ε = ⊤ then 1 / 2 else min 1 (ε.toReal / 2)
      have hη_pos : 0 < η := by
        rcases eq_or_ne ε ⊤ with rfl | htop
        · norm_num [η]
        · simp only [η, htop, ↓reduceIte]
          exact lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hε.ne' htop))
      obtain ⟨K, hK, hK_lt⟩ := h η hη_pos
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨θ, rfl⟩
      have hbdd : BddAbove (Set.range fun θ' : Θ ↦ (μ θ').real Kᶜ) :=
        ⟨1, by
          rintro _ ⟨θ', rfl⟩
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have hθ_lt : (μ θ).real Kᶜ < η := (le_csSup hbdd ⟨θ, rfl⟩).trans_lt hK_lt
      rw [← ofReal_measureReal_eq (μ θ) Kᶜ]
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact le_top
      · have hle : η ≤ ε.toReal := by
          simp only [η, htop, ↓reduceIte]
          exact (min_le_right _ _).trans (half_le_self ENNReal.toReal_nonneg)
        exact (ENNReal.ofReal_le_ofReal (hθ_lt.le.trans hle)).trans_eq (ENNReal.ofReal_toReal htop)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      exact ⟨∅, isCompact_empty, by rintro _ ⟨θ, _⟩; exact (IsEmpty.false θ).elim⟩
  · intro h ε hε
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      obtain ⟨K, hK, hK_le⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
      refine ⟨K, hK, ?_⟩
      have hpt : ∀ θ : Θ, (μ θ).real Kᶜ ≤ ε / 2 := fun θ ↦ by
        have h1 := hK_le (μ θ) ⟨θ, rfl⟩
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (half_pos hε).le)
      exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt θ)).trans_lt
        (half_lt_self hε)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      refine ⟨∅, isCompact_empty, ?_⟩
      have hempty : (Set.range fun θ : Θ ↦ (μ θ).real (∅ : Set E)ᶜ) = ∅ :=
        Set.range_eq_empty _
      rw [hempty, Real.sSup_empty]
      exact hε

private structure ProbMeasBL (E : Type*) [MeasurableSpace E] where
  val : ProbabilityMeasure E

private noncomputable instance instMetricSpaceProbMeasBL {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    MetricSpace (ProbMeasBL E) where
  dist a b := MeasureTheory.boundedLipDist (a.val : Measure E) (b.val : Measure E)
  dist_self a := MeasureTheory.boundedLipDist_self (a.val : Measure E)
  dist_comm a b := MeasureTheory.boundedLipDist_comm (a.val : Measure E) (b.val : Measure E)
  dist_triangle a b c :=
    MeasureTheory.boundedLipDist_triangle
      (a.val : Measure E) (b.val : Measure E) (c.val : Measure E)
  eq_of_dist_eq_zero {a b} h := by
    cases a; cases b
    congr 1
    exact ProbabilityMeasure.toMeasure_injective (MeasureTheory.eq_of_boundedLipDist_eq_zero h)

private noncomputable def probMeasBLHomeomorph (E : Type*)
    [PseudoMetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    ProbMeasBL E ≃ₜ ProbabilityMeasure E where
  toFun a := a.val
  invFun μ := ⟨μ⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds a hε] with b hb
    rw [Metric.mem_ball] at hb
    change |MeasureTheory.boundedLipDist (b.val : Measure E) (a.val : Measure E) - 0| < ε
    rw [sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)]
    exact hb
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro μ
    rw [Metric.continuousAt_iff']
    intro ε hε
    have ht : Tendsto (fun ν : ProbabilityMeasure E ↦
        MeasureTheory.boundedLipDist (ν : Measure E) (μ : Measure E)) (𝓝 μ) (𝓝 0) :=
      MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp tendsto_id
    filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with ν hν
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.boundedLipDist_nonneg _ _)] at hν
    exact hν

/-- **Prokhorov's equivalence on Polish Borel spaces (`article.tex:2381`)**: for any family of
probability measures $(\mu_\theta)_{\theta \in \Theta}$ on a Polish Borel space $E$, tightness
(Definition 4(i)) is equivalent to relative compactness (Definition 4(iii)). -/
theorem isTightMeasureFamily_iff_isRelativelyCompactMeasureFamily {Θ E : Type*}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Θ → Measure E) [hprob : ∀ θ, IsProbabilityMeasure (μ θ)] :
    IsTightMeasureFamily μ ↔ IsRelativelyCompactMeasureFamily μ := by
  unfold IsRelativelyCompactMeasureFamily
  constructor
  · intro htight θ_seq
    have htight_seq : IsTightMeasureSet (Set.range fun n : ℕ ↦ μ (θ_seq n)) := by
      refine (isTightMeasureFamily_iff_isTightMeasureSet μ).1 htight |>.subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨θ_seq n, rfl⟩
    have hmass : ∀ n : ℕ, μ (θ_seq n) Set.univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
      fun n ↦ by simp [measure_univ]
    obtain ⟨μ₀, φ, hfin₀, hφ_mono, _, hweak⟩ :=
      TauCeti.finite_measure_subseq_limit (fun n ↦ μ (θ_seq n)) 1 hmass htight_seq
    have : IsFiniteMeasure μ₀ := hfin₀
    have hprob₀ : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      have h1 := hweak (BoundedContinuousFunction.const E (1 : ℝ))
      simp only [BoundedContinuousFunction.const_apply, integral_const, probReal_univ,
        smul_eq_mul, mul_one] at h1
      have hreal : μ₀.real Set.univ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
      rw [← ofReal_measureReal_eq μ₀ Set.univ, hreal, ENNReal.ofReal_one]
    let ν : ProbabilityMeasure E := ⟨μ₀, hprob₀⟩
    refine ⟨φ, ν, hφ_mono, ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    exact hweak g
  · intro hrc
    rw [isTightMeasureFamily_iff_isTightMeasureSet]
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      let S : Set (ProbabilityMeasure E) :=
        Set.range fun θ : Θ ↦ (μ θ).toProbabilityMeasure
      have hsub : Set.range μ ⊆ {(ν : Measure E) | ν ∈ S} := by
        rintro _ ⟨θ, rfl⟩
        exact ⟨⟨μ θ, hprob θ⟩, ⟨θ, rfl⟩, rfl⟩
      refine (MeasureTheory.isTightMeasureSet_of_isCompact_closure (S := S) ?_).subset hsub
      let H := probMeasBLHomeomorph E
      let T : Set (ProbMeasBL E) := H ⁻¹' S
      have hseqT : IsSeqCompact (closure T) := by
        intro x hx
        have hnear : ∀ n : ℕ, ∃ θ : Θ,
            dist (x n) ⟨⟨μ θ, hprob θ⟩⟩ < 1 / ((n : ℝ) + 1) := fun n ↦ by
          obtain ⟨y, hyT, hxy⟩ := Metric.mem_closure_iff.mp (hx n)
            (1 / ((n : ℝ) + 1)) (Nat.one_div_pos_of_nat (n := n))
          rcases hyT with ⟨θ, hθ⟩
          refine ⟨θ, ?_⟩
          have hy_eq : y = ⟨⟨μ θ, hprob θ⟩⟩ := by
            apply H.injective
            exact hθ.symm
          rwa [← hy_eq]
        choose θ_seq hθ_dist using hnear
        obtain ⟨k, ν, hk_mono, hk_tendsto⟩ := hrc θ_seq
        have hy_lim : Tendsto (fun m ↦ (⟨⟨μ (θ_seq (k m)), hprob (θ_seq (k m))⟩⟩ : ProbMeasBL E))
            atTop (𝓝 ⟨ν⟩) := H.continuous_invFun.continuousAt.tendsto.comp hk_tendsto
        have hx_lim : Tendsto (x ∘ k) atTop (𝓝 ⟨ν⟩) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h1 : Tendsto (fun m : ℕ ↦ 1 / ((k m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hk_mono.tendsto_atTop
          filter_upwards [(Metric.tendsto_nhds.mp hy_lim) (ε / 2) (half_pos hε),
            (Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε)] with m hm1 hm2
          rw [Real.dist_eq, sub_zero, abs_of_pos (Nat.one_div_pos_of_nat (n := k m))] at hm2
          calc dist (x (k m)) ⟨ν⟩
              ≤ dist (x (k m)) ⟨⟨μ (θ_seq (k m)), hprob (θ_seq (k m))⟩⟩ +
                  dist (⟨⟨μ (θ_seq (k m)), hprob (θ_seq (k m))⟩⟩ : ProbMeasBL E) ⟨ν⟩ :=
                dist_triangle _ _ _
            _ < 1 / ((k m : ℝ) + 1) + ε / 2 := add_lt_add (hθ_dist (k m)) hm1
            _ < ε / 2 + ε / 2 := add_lt_add_left hm2 _
            _ = ε := add_halves ε
        refine ⟨⟨ν⟩, ?_, k, hk_mono, hx_lim⟩
        exact isClosed_closure.mem_of_tendsto hx_lim (Eventually.of_forall fun m ↦ hx (k m))
      have hcompT : IsCompact (closure T) := isCompact_iff_isSeqCompact.mpr hseqT
      have himg : H '' closure T = closure S := by
        rw [H.image_closure, Homeomorph.image_preimage]
      rw [← himg]
      exact hcompT.image H.continuous
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      rw [Set.range_eq_empty μ, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      exact fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩

private lemma exists_delta_of_isCompact_continuous {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} (hK : IsCompact K) {ψ : E → F} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : E, dist y x < δ → dist (ψ y) (ψ x) < ε := by
  have hpt : ∀ x : E, ∃ r : ℝ, 0 < r ∧ ∀ y : E, dist y x < 2 * r → dist (ψ y) (ψ x) < ε / 2 := by
    intro x
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hψ.continuousAt (ε / 2) (half_pos hε)
    refine ⟨r / 2, half_pos hr_pos, fun y hy ↦ hr ?_⟩
    linarith
  choose r hr_pos hr_lt using hpt
  obtain ⟨t, _, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x))
    (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
  by_cases ht : t.Nonempty
  · let δ : ℝ := t.inf' ht r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht).2 fun x _ ↦ hr_pos x
    refine ⟨δ, hδ_pos, fun x hx y hyx ↦ ?_⟩
    have hx_cov := hcover hx
    rw [Set.mem_iUnion₂] at hx_cov
    obtain ⟨z, hzt, hxz⟩ := hx_cov
    rw [Metric.mem_ball] at hxz
    have hδ_le : δ ≤ r z := Finset.inf'_le r hzt
    have hyz : dist y z < 2 * r z := by
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ < δ + r z := add_lt_add hyx hxz
        _ ≤ 2 * r z := by linarith
    have hxz2 : dist x z < 2 * r z := by linarith [hr_pos z]
    calc dist (ψ y) (ψ x) ≤ dist (ψ y) (ψ z) + dist (ψ z) (ψ x) := dist_triangle _ _ _
      _ = dist (ψ y) (ψ z) + dist (ψ x) (ψ z) := by rw [dist_comm (ψ z) (ψ x)]
      _ < ε / 2 + ε / 2 := add_lt_add (hr_lt z y hyz) (hr_lt z x hxz2)
      _ = ε := add_halves ε
  · refine ⟨1, zero_lt_one, fun x hx _ _ ↦ ?_⟩
    have hx_cov := hcover hx
    simp [Finset.not_nonempty_iff_eq_empty.mp ht] at hx_cov

/-- **Proposition 10
(`prop:uniform-convergence-in-probability-preserved-under-continuous-operations-when-tight`,
`article.tex:2383–2389`)**: if $X_{n, \theta} \overset{P}{\rightrightarrows} X_\theta$ and
$(X_\theta)_{\theta \in \Theta}$ is uniformly tight, then for any continuous map $\psi : E \to F$,
$\psi(X_{n, \theta}) \overset{P}{\rightrightarrows} \psi(X_\theta)$. -/
theorem prop10_uniform_conv_prob_continuous_of_tight {Θ Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X_seq : ℕ → Θ → Ω → E} {X : Θ → Ω → E}
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (hconv : UniformlyConvergesInProb P X_seq X)
    (htight : IsUniformlyTight P X)
    {ψ : E → F} (hψ : Continuous ψ) :
    UniformlyConvergesInProb P (fun n θ ω ↦ ψ (X_seq n θ ω)) (fun θ ω ↦ ψ (X θ ω)) := by
  rw [prop8_uniform_conv_prob_seq_iff] at hconv ⊢
  intro θ_seq ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hK_lt⟩ := htight (η / 2) (half_pos hη)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_isCompact_continuous hK hψ hε
  have hK_meas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hbdd : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real Kᶜ) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩
      have := isProbabilityMeasure_map_any (P θ) (X θ)
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hconv θ_seq δ hδ_pos)) (η / 2) (half_pos hη)]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn ⊢
  have hsub : {ω | ε ≤ ‖ψ (X_seq n (θ_seq n) ω) - ψ (X (θ_seq n) ω)‖} ⊆
      X (θ_seq n) ⁻¹' Kᶜ ∪ {ω | δ ≤ ‖X_seq n (θ_seq n) ω - X (θ_seq n) ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff] at hω ⊢
    by_cases hxK : X (θ_seq n) ω ∈ K
    · right
      by_contra hlt
      push Not at hlt
      have hd : dist (X_seq n (θ_seq n) ω) (X (θ_seq n) ω) < δ := by rwa [dist_eq_norm]
      have hψd := hδ (X (θ_seq n) ω) hxK (X_seq n (θ_seq n) ω) hd
      rw [dist_eq_norm] at hψd
      linarith
    · exact Or.inl hxK
  have hK_θ : (P (θ_seq n)).real (X (θ_seq n) ⁻¹' Kᶜ) < η / 2 := by
    have hmap_eq : ((P (θ_seq n)).map (X (θ_seq n))).real Kᶜ =
        (P (θ_seq n)).real (X (θ_seq n) ⁻¹' Kᶜ) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable (hX (θ_seq n)) hK_meas]
    rw [← hmap_eq]
    exact (le_csSup hbdd ⟨θ_seq n, rfl⟩).trans_lt hK_lt
  calc (P (θ_seq n)).real {ω | ε ≤ ‖ψ (X_seq n (θ_seq n) ω) - ψ (X (θ_seq n) ω)‖}
      ≤ (P (θ_seq n)).real (X (θ_seq n) ⁻¹' Kᶜ ∪
          {ω | δ ≤ ‖X_seq n (θ_seq n) ω - X (θ_seq n) ω‖}) := measureReal_mono hsub
    _ ≤ (P (θ_seq n)).real (X (θ_seq n) ⁻¹' Kᶜ) +
          (P (θ_seq n)).real {ω | δ ≤ ‖X_seq n (θ_seq n) ω - X (θ_seq n) ω‖} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hK_θ hn
    _ = η := add_halves η

/-! ## 4. Definition 5, Propositions 11 & 12, Corollary 1, and Theorem 9:
    Uniform Absolute Continuity -/

/-- **Definition 5 (`article.tex:2408–2414`, measure form)**: a family of measures
$(\mu_\theta)_{\theta \in \Theta}$ is *uniformly absolutely continuous with respect to $\mu$* if for
every $\varepsilon > 0$ there exists $\delta > 0$ such that for every measurable set $B$,
$\mu(B) < \delta \implies \sup_{\theta \in \Theta} \mu_\theta(B) < \varepsilon$. (Stating
$\mu(B) < \mathrm{ENNReal.ofReal}\;\delta$ in $\mathbb{R}_{\ge 0}^\infty$ handles both finite and
infinite $\sigma$-finite reference measures $\mu$ such as Lebesgue measure.) -/
@[expose] def IsUniformlyAbsContMeasure {Θ E : Type*} [MeasurableSpace E]
    (μ_fam : Θ → Measure E) (μ : Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ B : Set E, MeasurableSet B → μ B < ENNReal.ofReal δ →
      sSup (Set.range fun θ : Θ ↦ (μ_fam θ).real B) < ε

/-- **Definition 5 (`article.tex:2413–2414`, random-variable form)**: $(X_\theta)_{\theta \in
\Theta}$ is *uniformly absolutely continuous over $\Theta$ with respect to $\mu$* if the pushforward
family $(X_\theta(\mathbb{P}_\theta))_{\theta \in \Theta}$ is uniformly absolutely continuous with
respect to $\mu$. -/
@[expose] def IsUniformlyAbsCont {Θ Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Θ → Measure Ω) (X : Θ → Ω → E) (μ : Measure E) : Prop :=
  IsUniformlyAbsContMeasure (fun θ : Θ ↦ (P θ).map (X θ)) μ

/-- **Proposition 11 (`prop:uniform-absolute-continuity-and-uniform-integrability`,
`article.tex:2419–2422`)**: for any $\sigma$-finite measure $\mu$, $(X_\theta)_{\theta \in \Theta}$
is uniformly absolutely continuous with respect to $\mu$ if and only if each pushforward law
$X_\theta(\mathbb{P}_\theta)$ admits a non-negative density $f_\theta$ with respect to $\mu$ and
the family $(f_\theta)_{\theta \in \Theta}$ is uniformly integrable with respect to $\mu$
(`MeasureTheory.IsUnifIntegrable`). -/
theorem prop11_uniform_abs_cont_iff_uniform_integrable {Θ Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (X : Θ → Ω → E) (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (μ : Measure E) [SigmaFinite μ] :
    IsUniformlyAbsCont P X μ ↔
      ∃ f : Θ → E → ℝ,
        (∀ θ x, 0 ≤ f θ x) ∧
        (∀ θ, (P θ).map (X θ) = μ.withDensity (fun x ↦ ENNReal.ofReal (f θ x))) ∧
        MeasureTheory.IsUnifIntegrable f (fun _ ↦ μ) := by
  have hprob_map : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
  constructor
  · intro huac
    have hac : ∀ θ : Θ, (P θ).map (X θ) ≪ μ := fun θ ↦ by
      refine Measure.AbsolutelyContinuous.mk fun B hB hμB ↦ ?_
      have hreal0 : ((P θ).map (X θ)).real B = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
        rw [zero_add]
        obtain ⟨δ, hδ_pos, hδ⟩ := huac ε hε
        have hlt : μ B < ENNReal.ofReal δ := by
          rw [hμB]
          exact ENNReal.ofReal_pos.mpr hδ_pos
        have hbdd : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (X θ')).real B) :=
          ⟨1, by
            rintro _ ⟨θ', rfl⟩
            exact (measureReal_mono (Set.subset_univ _)).trans_eq
              (@probReal_univ _ _ _ (hprob_map θ'))⟩
        exact ((le_csSup hbdd ⟨θ, rfl⟩).trans_lt (hδ B hB hlt)).le
      have := hprob_map θ
      have hfin : ((P θ).map (X θ)) B ≠ ⊤ := measure_ne_top ((P θ).map (X θ)) B
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hfin
    let g : Θ → E → ℝ≥0∞ := fun θ ↦ ((P θ).map (X θ)).rnDeriv μ
    let f : Θ → E → ℝ := fun θ x ↦ (g θ x).toReal
    have hf_nn : ∀ θ x, 0 ≤ f θ x := fun _ _ ↦ ENNReal.toReal_nonneg
    have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦ Measure.measurable_rnDeriv _ _
    have hf_meas : ∀ θ, Measurable (f θ) := fun θ ↦ (hg_meas θ).ennreal_toReal
    have hwd_g : ∀ θ, μ.withDensity (g θ) = (P θ).map (X θ) :=
      fun θ ↦ Measure.withDensity_rnDeriv_eq _ _ (hac θ)
    have hg_lint : ∀ θ, ∫⁻ x, g θ x ∂μ = 1 := fun θ ↦ by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd_g θ]
      exact @measure_univ _ _ _ (hprob_map θ)
    have hwd_f : ∀ θ, (P θ).map (X θ) = μ.withDensity (fun x ↦ ENNReal.ofReal (f θ x)) :=
      fun θ ↦ by
        rw [← hwd_g θ]
        refine withDensity_congr_ae ?_
        have hlt_top : ∀ᵐ x ∂μ, g θ x < ⊤ :=
          ae_lt_top (hg_meas θ) (by rw [hg_lint θ]; exact ENNReal.one_ne_top)
        filter_upwards [hlt_top] with x hx
        exact (ENNReal.ofReal_toReal hx.ne).symm
    have hf_int : ∀ θ, Integrable (f θ) μ := fun θ ↦
      integrable_toReal_of_lintegral_ne_top (hg_meas θ).aemeasurable
        (by rw [hg_lint θ]; exact ENNReal.one_ne_top)
    refine ⟨f, hf_nn, hwd_f, MeasureTheory.isUnifIntegrable_iff.2 ⟨hf_int, fun ε hε ↦ ?_⟩⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := huac ε hε
    let K : ℝ := max 1 (2 / δ)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨K, hK_pos.le, fun θ ↦ ?_⟩
    let B : Set E := {x | K < |f θ x|}
    have hB_meas : MeasurableSet B :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf_meas θ))
    have hμB_lt : μ B < ENNReal.ofReal δ := by
      have hmarkov : ENNReal.ofReal K * μ B ≤ 1 := by
        calc ENNReal.ofReal K * μ B
            = ∫⁻ _ in B, ENNReal.ofReal K ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in B, ENNReal.ofReal (f θ x) ∂μ := by
              refine setLIntegral_mono (hf_meas θ).ennreal_ofReal fun x hx ↦ ?_
              have hx' : K < f θ x := by
                simpa only [B, Set.mem_ofPred_eq, abs_of_nonneg (hf_nn θ x)] using hx
              exact ENNReal.ofReal_le_ofReal hx'.le
          _ ≤ 1 := by
              have := hprob_map θ
              have h1 : ∫⁻ x in B, ENNReal.ofReal (f θ x) ∂μ = ((P θ).map (X θ)) B := by
                rw [hwd_f θ, withDensity_apply _ hB_meas]
              rw [h1]
              exact prob_le_one
      have hK_ne0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
      have hμB_le : μ B ≤ ENNReal.ofReal K⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hK_pos, inv_eq_one_div]
        exact (ENNReal.le_div_iff_mul_le (Or.inl hK_ne0) (Or.inl ENNReal.ofReal_ne_top)).2
          (by rw [mul_comm]; exact hmarkov)
      have hinv_lt : K⁻¹ < δ := by
        have h2 : 2 / δ ≤ K := le_max_right _ _
        have h3 : K⁻¹ ≤ δ / 2 := by
          rw [inv_le_iff_one_le_mul₀' hK_pos]
          have : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ_pos.ne']
          nlinarith
        linarith
      exact hμB_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hinv_lt)
    have hset_eq : ∫ x in B, |f θ x| ∂μ = ((P θ).map (X θ)).real B := by
      have habs_eq : ∫ x in B, |f θ x| ∂μ = ∫ x in B, f θ x ∂μ :=
        setIntegral_congr_fun hB_meas fun x _ ↦ abs_of_nonneg (hf_nn θ x)
      rw [habs_eq, hwd_f θ, Measure.real_def, withDensity_apply _ hB_meas,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hf_nn θ x)
          (hf_int θ).aestronglyMeasurable.restrict]
    rw [hset_eq]
    have hbdd : BddAbove (Set.range fun θ' : Θ ↦ ((P θ').map (X θ')).real B) :=
      ⟨1, by
        rintro _ ⟨θ', rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq
          (@probReal_univ _ _ _ (hprob_map θ'))⟩
    exact ((le_csSup hbdd ⟨θ, rfl⟩).trans_lt (hδ B hB_meas hμB_lt)).le
  · rintro ⟨f, hf_nn, hwd, hUI⟩ ε hε
    obtain ⟨hUI_int, hUI_tail⟩ := MeasureTheory.isUnifIntegrable_iff.1 hUI
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      obtain ⟨K, hK_nn, hK_bd⟩ := hUI_tail (ε / 3) (by positivity)
      let δ : ℝ := (ε / 3) / (K + 1)
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun B hB hμB ↦ ?_⟩
      have hμB_ne_top : μ B ≠ ⊤ := ne_top_of_lt (hμB.trans_le le_top)
      have hμB_real : μ.real B < δ := by
        rw [Measure.real_def]
        have h1 := (ENNReal.toReal_lt_toReal hμB_ne_top ENNReal.ofReal_ne_top).2 hμB
        rwa [ENNReal.toReal_ofReal hδ_pos.le] at h1
      have hpt : ∀ θ : Θ, ((P θ).map (X θ)).real B ≤ 2 * ε / 3 := fun θ ↦ by
        have hreal_eq : ((P θ).map (X θ)).real B = ∫ x in B, f θ x ∂μ := by
          rw [hwd θ, Measure.real_def, withDensity_apply _ hB,
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hf_nn θ x)
              (hUI_int θ).aestronglyMeasurable.restrict]
        rw [hreal_eq]
        let S : Set E := {x | K < |f θ x|}
        have hS_nm : NullMeasurableSet S μ :=
          nullMeasurableSet_lt aemeasurable_const (hUI_int θ).abs.aemeasurable
        have hS_res : NullMeasurableSet S (μ.restrict B) :=
          hS_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous
        have hsplit : ∫ x in B, f θ x ∂μ =
            ∫ x in Sᶜ, f θ x ∂(μ.restrict B) + ∫ x in S, f θ x ∂(μ.restrict B) := by
          rw [add_comm]
          exact (integral_add_compl₀ hS_res (hUI_int θ).integrableOn).symm
        have hfin_res : IsFiniteMeasure (μ.restrict B) := ⟨by simp [hμB_ne_top.lt_top]⟩
        have hgood : ∫ x in Sᶜ, f θ x ∂(μ.restrict B) ≤ ε / 3 := by
          calc ∫ x in Sᶜ, f θ x ∂(μ.restrict B)
              ≤ ∫ _ in Sᶜ, K ∂(μ.restrict B) := by
                refine setIntegral_mono_ae_restrict (hUI_int θ).integrableOn.integrableOn
                  integrableOn_const ?_
                filter_upwards [ae_restrict_mem₀ hS_res.compl] with x hx
                have habs : |f θ x| ≤ K := le_of_not_gt (by simpa [S] using hx)
                exact (le_abs_self _).trans habs
            _ = K * ((μ.restrict B).real Sᶜ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ K * ((μ.restrict B).real Set.univ) :=
                mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hK_nn
            _ = K * μ.real B := by simp [Measure.real_def]
            _ ≤ (K + 1) * δ :=
                mul_le_mul (by linarith) hμB_real.le measureReal_nonneg (by positivity)
            _ = ε / 3 := by dsimp [δ]; field_simp
        have hbad : ∫ x in S, f θ x ∂(μ.restrict B) ≤ ε / 3 := by
          calc ∫ x in S, f θ x ∂(μ.restrict B)
              ≤ ∫ x in S, |f θ x| ∂(μ.restrict B) :=
                integral_mono (hUI_int θ).integrableOn.integrableOn
                  (hUI_int θ).abs.integrableOn.integrableOn fun x ↦ le_abs_self _
            _ ≤ ∫ x in S, |f θ x| ∂μ :=
                integral_mono_measure (Measure.restrict_mono Set.Subset.rfl
                  Measure.restrict_le_self) (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (hUI_int θ).abs.integrableOn
            _ ≤ ε / 3 := hK_bd θ
        linarith
      exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt θ)).trans_lt
        (by linarith)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
      refine ⟨1, zero_lt_one, fun B _ _ ↦ ?_⟩
      rw [Set.range_eq_empty (fun θ : Θ ↦ ((P θ).map (X θ)).real B), Real.sSup_empty]
      exact hε

/-- **Proposition 12 (`prop:uniformly-absolutely-continuous-under-domination`,
`article.tex:2432–2459`)**: if $(X_\theta)_{\theta \in \Theta}$ is uniformly tight (`article.tex:
2430, 2437`) and uniformly absolutely continuous with respect to $\mu$, and $\mu$ has a continuous
non-negative Radon–Nikodym density $g$ with respect to $\nu$, then $(X_\theta)_{\theta \in \Theta}$
is uniformly absolutely continuous with respect to $\nu$. -/
theorem prop12_uniform_abs_cont_domination {Θ Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → E} (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (htight : IsUniformlyTight P X)
    {μ ν : Measure E} (huac : IsUniformlyAbsCont P X μ)
    {g : E → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hμν : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    IsUniformlyAbsCont P X ν := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    obtain ⟨K, hK, hK_lt⟩ := htight (ε / 3) (by positivity)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := huac (ε / 3) (by positivity)
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, g x ≤ M := by
      by_cases hKne : K.Nonempty
      · refine ⟨sSup (g '' K), ?_, fun x hx ↦ le_csSup (hK.image hg_cont).bddAbove ⟨x, hx, rfl⟩⟩
        obtain ⟨x₀, hx₀⟩ := hKne
        exact (hg_nn x₀).trans (le_csSup (hK.image hg_cont).bddAbove ⟨x₀, hx₀, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨0, le_rfl, fun x hx ↦ by simp [hKne] at hx⟩
    obtain ⟨M, hM_nn, hM_bd⟩ := hM_ex
    let δ : ℝ := δ' / (M + 1)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun B hB hνB ↦ ?_⟩
    have hμBK : μ (B ∩ K) < ENNReal.ofReal δ' := by
      rw [hμν, withDensity_apply _ (hB.inter hK_meas)]
      have hle1 : ∫⁻ x in B ∩ K, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal M * ν (B ∩ K) := by
        calc ∫⁻ x in B ∩ K, ENNReal.ofReal (g x) ∂ν
            ≤ ∫⁻ _ in B ∩ K, ENNReal.ofReal M ∂ν :=
              setLIntegral_mono measurable_const
                fun x hx ↦ ENNReal.ofReal_le_ofReal (hM_bd x hx.2)
          _ = ENNReal.ofReal M * ν (B ∩ K) := setLIntegral_const _ _
      have hle2 : ENNReal.ofReal M * ν (B ∩ K) ≤ ENNReal.ofReal (M * δ) := by
        calc ENNReal.ofReal M * ν (B ∩ K)
            ≤ ENNReal.ofReal M * ENNReal.ofReal δ :=
              mul_le_mul_of_nonneg_left ((measure_mono Set.inter_subset_left).trans hνB.le)
                zero_le
          _ = ENNReal.ofReal (M * δ) := (ENNReal.ofReal_mul hM_nn).symm
      have hlt3 : M * δ < δ' := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < M + 1)]
        nlinarith
      exact (hle1.trans hle2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ'_pos).2 hlt3)
    have hBK_lt := hδ' (B ∩ K) (hB.inter hK_meas) hμBK
    have hprob_map : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
      fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
    have hbdd_BK : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real (B ∩ K)) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq
          (@probReal_univ _ _ _ (hprob_map θ))⟩
    have hbdd_Kc : BddAbove (Set.range fun θ : Θ ↦ ((P θ).map (X θ)).real Kᶜ) :=
      ⟨1, by
        rintro _ ⟨θ, rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq
          (@probReal_univ _ _ _ (hprob_map θ))⟩
    have hpt : ∀ θ : Θ, ((P θ).map (X θ)).real B ≤ 2 * ε / 3 := fun θ ↦ by
      have hsub : B ⊆ (B ∩ K) ∪ Kᶜ := fun x hx ↦ by
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨hx, hxK⟩
        · exact Or.inr hxK
      have h1 : ((P θ).map (X θ)).real (B ∩ K) ≤ ε / 3 :=
        ((le_csSup hbdd_BK ⟨θ, rfl⟩).trans_lt hBK_lt).le
      have h2 : ((P θ).map (X θ)).real Kᶜ ≤ ε / 3 :=
        ((le_csSup hbdd_Kc ⟨θ, rfl⟩).trans_lt hK_lt).le
      calc ((P θ).map (X θ)).real B
          ≤ ((P θ).map (X θ)).real ((B ∩ K) ∪ Kᶜ) := measureReal_mono hsub
        _ ≤ ((P θ).map (X θ)).real (B ∩ K) + ((P θ).map (X θ)).real Kᶜ :=
            measureReal_union_le _ _
        _ ≤ 2 * ε / 3 := by linarith
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt θ)).trans_lt
      (by linarith)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    refine ⟨1, zero_lt_one, fun B _ _ ↦ ?_⟩
    rw [Set.range_eq_empty (fun θ : Θ ↦ ((P θ).map (X θ)).real B), Real.sSup_empty]
    exact hε

/-- Unconditional direction of **Corollary 1 (`article.tex:2463–2466`)**: uniform absolute
continuity with respect to $\mathcal{N}(0, 1)$ (`gaussianReal 0 1`) implies uniform absolute
continuity with respect to Lebesgue measure (`volume`) without requiring uniform tightness, because
the standard normal density is globally bounded above by $(2\pi)^{-1/2} \le 1$. -/
theorem uniform_abs_cont_gaussian_imp_lebesgue {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (X : Θ → Ω → ℝ)
    (h : IsUniformlyAbsCont P X (gaussianReal 0 1)) :
    IsUniformlyAbsCont P X (volume : Measure ℝ) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := h ε hε
  refine ⟨δ, hδ_pos, fun B hB hvolB ↦ hδ B hB ?_⟩
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := fun x ↦ by
    rw [gaussianPDF, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hinv_le : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))]
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      norm_num at *; linarith
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact (mul_le_of_le_one_right (by positivity) hexp_le).trans hinv_le
  have hle : (gaussianReal 0 1) B ≤ (volume : Measure ℝ) B := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hB]
    calc ∫⁻ x in B, gaussianPDF 0 1 x ∂volume
        ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono measurable_const fun x _ ↦ hpdf_le x
      _ = (volume : Measure ℝ) B := by simp
  exact hle.trans_lt hvolB

/-- **Corollary 1 (`corollary:uniform-absolute-continuity-wrt-lebesgue-iff-wrt-gaussian`,
`article.tex:2461–2469`)**: a uniformly tight real-valued family $(X_\theta)_{\theta \in \Theta}$
is uniformly absolutely continuous with respect to Lebesgue measure if and only if it is uniformly
absolutely continuous with respect to the standard Gaussian measure $\mathcal{N}(0, 1)$. -/
theorem cor1_uniform_abs_cont_lebesgue_iff_gaussian {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → ℝ} (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (htight : IsUniformlyTight P X) :
    IsUniformlyAbsCont P X (volume : Measure ℝ) ↔
      IsUniformlyAbsCont P X (gaussianReal 0 1) := by
  refine ⟨fun hleb ↦ ?_, uniform_abs_cont_gaussian_imp_lebesgue P X⟩
  let g : ℝ → ℝ := fun x ↦ (gaussianPDFReal 0 1 x)⁻¹
  have hg_pos : ∀ x, 0 < gaussianPDFReal 0 1 x :=
    fun x ↦ gaussianPDFReal_pos 0 (1 : ℝ≥0) x one_ne_zero
  have hg_cont : Continuous g := by
    have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    exact hcont_pdf.inv₀ fun x ↦ (hg_pos x).ne'
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ inv_nonneg.mpr (hg_pos x).le
  have hvol_eq : (volume : Measure ℝ) =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) hg_cont.measurable.ennreal_ofReal]
    have hcancel :
        (gaussianPDF 0 1 * fun x : ℝ ↦ ENNReal.ofReal (g x)) = (1 : ℝ → ℝ≥0∞) := by
      ext x
      dsimp only [Pi.mul_apply, Pi.one_apply, gaussianPDF, g]
      rw [← ENNReal.ofReal_mul (hg_pos x).le, mul_inv_cancel₀ (hg_pos x).ne', ENNReal.ofReal_one]
    rw [hcancel, withDensity_one]
  exact prop12_uniform_abs_cont_domination P hX htight hleb hg_cont hg_nn hvol_eq

/-- **Machine-checked counterexample to Proposition 12 & Corollary 1 without uniform tightness**
(`article.tex:2432, 2463`): the shifted uniform probability laws $P_n = \mathrm{Uniform}([n, n+1])$
on $\mathbb{R}$ ($n \in \mathbb{N}$) are uniformly absolutely continuous with respect to Lebesgue
measure (`volume`), which has the continuous strictly positive Radon–Nikodym density
$\phi(x)^{-1} = \sqrt{2\pi} e^{x^2/2}$ with respect to `gaussianReal 0 1`, yet $(X_n)$ is **not**
uniformly absolutely continuous with respect to `gaussianReal 0 1`. -/
theorem prop12_missing_tightness_counterexample :
    ∃ (P : ℕ → Measure ℝ) (X : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, Measurable (X n)) ∧
      Continuous g ∧
      (∀ x, 0 < g x) ∧
      (volume : Measure ℝ) = (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
      IsUniformlyAbsCont P X (volume : Measure ℝ) ∧
      ¬ IsUniformlyAbsCont P X (gaussianReal 0 1) := by
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  let P : ℕ → Measure ℝ := fun n ↦ (volume : Measure ℝ).restrict (I n)
  have hI_vol : ∀ n : ℕ, (volume : Measure ℝ) (I n) = 1 := fun n ↦ by
    rw [Real.volume_Icc]
    ring_nf
    exact ENNReal.ofReal_one
  have hP_prob : ∀ n : ℕ, IsProbabilityMeasure (P n) := fun n ↦
    ⟨by rw [Measure.restrict_apply_univ, hI_vol n]⟩
  let X : ℕ → ℝ → ℝ := fun _ x ↦ x
  let g : ℝ → ℝ := fun x ↦ (gaussianPDFReal 0 1 x)⁻¹
  have hg_pos : ∀ x, 0 < gaussianPDFReal 0 1 x :=
    fun x ↦ gaussianPDFReal_pos 0 (1 : ℝ≥0) x one_ne_zero
  have hg_cont : Continuous g := by
    have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    exact hcont_pdf.inv₀ fun x ↦ (hg_pos x).ne'
  have hvol_eq : (volume : Measure ℝ) =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) hg_cont.measurable.ennreal_ofReal]
    have hcancel :
        (gaussianPDF 0 1 * fun x : ℝ ↦ ENNReal.ofReal (g x)) = (1 : ℝ → ℝ≥0∞) := by
      ext x
      dsimp only [Pi.mul_apply, Pi.one_apply, gaussianPDF, g]
      rw [← ENNReal.ofReal_mul (hg_pos x).le, mul_inv_cancel₀ (hg_pos x).ne', ENNReal.ofReal_one]
    rw [hcancel, withDensity_one]
  have huac_leb : IsUniformlyAbsCont P X (volume : Measure ℝ) := by
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun B _ hvolB ↦ ?_⟩
    have hvol_ne_top : (volume : Measure ℝ) B ≠ ⊤ := ne_top_of_lt (hvolB.trans_le le_top)
    have hpt : ∀ n : ℕ, ((P n).map (X n)).real B ≤ ε / 2 := fun n ↦ by
      rw [show X n = id from rfl, Measure.map_id]
      have hle : (P n) B ≤ (volume : Measure ℝ) B :=
        Measure.restrict_le_self B
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hvolB.le)).trans_eq
        (ENNReal.toReal_ofReal (half_pos hε).le)
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hpt n)).trans_lt
      (half_lt_self hε)
  have hnot_gauss : ¬ IsUniformlyAbsCont P X (gaussianReal 0 1) := by
    intro hgauss
    obtain ⟨δ, hδ_pos, hδ⟩ := hgauss (1 / 2) (by positivity)
    have htail : Tendsto (fun n : ℕ ↦ 1 - cdf (gaussianReal 0 1) ((n : ℝ) - 1)) atTop (𝓝 0) := by
      have hc : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) ((n : ℝ) - 1)) atTop (𝓝 1) :=
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htail).2 δ hδ_pos).exists
    have hIn_meas : MeasurableSet (I n) := isClosed_Icc.measurableSet
    have hIn_sub : I n ⊆ Set.Ioi ((n : ℝ) - 1) := fun x hx ↦ by
      dsimp only [I] at hx
      rw [Set.mem_Icc] at hx
      rw [Set.mem_Ioi]
      linarith [hx.1]
    have hgauss_In : (gaussianReal 0 1) (I n) < ENNReal.ofReal δ := by
      have hreal_lt : (gaussianReal 0 1).real (I n) < δ := by
        have h1 : (gaussianReal 0 1).real (I n) ≤ (gaussianReal 0 1).real (Set.Ioi ((n : ℝ) - 1)) :=
          measureReal_mono hIn_sub
        have h2 : (gaussianReal 0 1).real (Set.Ioi ((n : ℝ) - 1)) =
            1 - cdf (gaussianReal 0 1) ((n : ℝ) - 1) := by
          have hcompl : Set.Ioi ((n : ℝ) - 1) = (Set.Iic ((n : ℝ) - 1))ᶜ := by
            ext y; simp
          rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
        linarith
      rw [← ofReal_measureReal_eq (gaussianReal 0 1) (I n)]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hreal_lt
    have hlt := hδ (I n) hIn_meas hgauss_In
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ((P m).map (X m)).real (I n)) :=
      ⟨1, by
        rintro _ ⟨m, rfl⟩
        have := hP_prob m
        have := isProbabilityMeasure_map_any (P m) (X m)
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hn_val : ((P n).map (X n)).real (I n) = 1 := by
      rw [show X n = id from rfl, Measure.map_id]
      dsimp only [P]
      rw [Measure.real_def, Measure.restrict_apply hIn_meas, Set.inter_self, hI_vol n,
        ENNReal.toReal_one]
    have h1_lt : (1 : ℝ) < 1 / 2 := by
      have h2 := (le_csSup hbdd ⟨n, rfl⟩).trans_lt hlt
      dsimp only at h2
      rwa [hn_val] at h2
    linarith
  exact ⟨P, X, g, hP_prob, fun _ ↦ measurable_id, hg_cont, fun x ↦ inv_pos.mpr (hg_pos x),
    hvol_eq, huac_leb, hnot_gauss⟩

/-- **Corollary 1 sharpness witness (`article.tex:2463`)**: without uniform tightness, equivalence
between Lebesgue and standard Gaussian uniform absolute continuity fails. -/
theorem cor1_missing_tightness_counterexample :
    ∃ (P : ℕ → Measure ℝ) (X : ℕ → ℝ → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, Measurable (X n)) ∧
      ¬ (IsUniformlyAbsCont P X (volume : Measure ℝ) ↔
          IsUniformlyAbsCont P X (gaussianReal 0 1)) := by
  obtain ⟨P, X, _, hprob, hmeas, _, _, _, hleb, hnot_gauss⟩ :=
    prop12_missing_tightness_counterexample
  exact ⟨P, X, hprob, hmeas, fun hiff ↦ hnot_gauss (hiff.mp hleb)⟩

/-- **Theorem 9 (`thm:independent-convolution-preserves-uniform-absolute-continuity`,
`article.tex:2475–2490`)**: if $X_\theta$ and $Y_\theta$ are independent real-valued random
variables under $\mathbb{P}_\theta$ for every $\theta \in \Theta$ and $(X_\theta)_{\theta \in
\Theta}$ is uniformly absolutely continuous with respect to Lebesgue measure, then
$(X_\theta + Y_\theta)_{\theta \in \Theta}$ is uniformly absolutely continuous with respect to
Lebesgue measure. -/
theorem thm9_indep_add_preserves_uniform_abs_cont_lebesgue {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X Y : Θ → Ω → ℝ}
    (hX : ∀ θ, AEMeasurable (X θ) (P θ))
    (hY : ∀ θ, AEMeasurable (Y θ) (P θ))
    (hindep : ∀ θ, IndepFun (X θ) (Y θ) (P θ))
    (huac : IsUniformlyAbsCont P X (volume : Measure ℝ)) :
    IsUniformlyAbsCont P (fun θ ω ↦ X θ ω + Y θ ω) (volume : Measure ℝ) := by
  intro ε hε
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    obtain ⟨δ, hδ_pos, hδ⟩ := huac (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun B hB hvolB ↦ ?_⟩
    have hprobX : ∀ θ, IsProbabilityMeasure ((P θ).map (X θ)) :=
      fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hX θ)).2 inferInstance
    have hprobY : ∀ θ, IsProbabilityMeasure ((P θ).map (Y θ)) :=
      fun θ ↦ (Measure.isProbabilityMeasure_map_iff (hY θ)).2 inferInstance
    have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    have hpt : ∀ θ : Θ, ((P θ).map (fun ω ↦ X θ ω + Y θ ω)).real B ≤ ε / 2 := fun θ ↦ by
      have := hprobX θ
      have := hprobY θ
      have hconv_eq : (P θ).map (fun ω ↦ X θ ω + Y θ ω) =
          (((P θ).map (X θ)).prod ((P θ).map (Y θ))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map (hX θ) (hY θ)).1 (hindep θ),
          AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable ((hX θ).prodMk (hY θ))]
        rfl
      have hS_meas : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B) := hadd_m hB
      have htonelli : ((P θ).map (fun ω ↦ X θ ω + Y θ ω)) B =
          ∫⁻ y, ((P θ).map (X θ)) ((fun x : ℝ ↦ x + y) ⁻¹' B) ∂((P θ).map (Y θ)) := by
        rw [hconv_eq, Measure.map_apply hadd_m hB, Measure.prod_apply_symm hS_meas]
        rfl
      have hslice_le : ∀ y : ℝ,
          ((P θ).map (X θ)) ((fun x : ℝ ↦ x + y) ⁻¹' B) ≤ ENNReal.ofReal (ε / 2) := fun y ↦ by
        have hBy_meas : MeasurableSet ((fun x : ℝ ↦ x + y) ⁻¹' B) :=
          (measurable_add_const y) hB
        have hBy_vol : (volume : Measure ℝ) ((fun x : ℝ ↦ x + y) ⁻¹' B) < ENNReal.ofReal δ := by
          rwa [measure_preimage_add_right]
        have hlt := hδ ((fun x : ℝ ↦ x + y) ⁻¹' B) hBy_meas hBy_vol
        have hbdd : BddAbove
            (Set.range fun θ' : Θ ↦ ((P θ').map (X θ')).real ((fun x : ℝ ↦ x + y) ⁻¹' B)) :=
          ⟨1, by
            rintro _ ⟨θ', rfl⟩
            have := hprobX θ'
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        have hreal_le : ((P θ).map (X θ)).real ((fun x : ℝ ↦ x + y) ⁻¹' B) ≤ ε / 2 :=
          ((le_csSup hbdd ⟨θ, rfl⟩).trans_lt hlt).le
        rw [← ofReal_measureReal_eq ((P θ).map (X θ)) _]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hB_le : ((P θ).map (fun ω ↦ X θ ω + Y θ ω)) B ≤ ENNReal.ofReal (ε / 2) := by
        rw [htonelli]
        calc ∫⁻ y, ((P θ).map (X θ)) ((fun x : ℝ ↦ x + y) ⁻¹' B) ∂((P θ).map (Y θ))
            ≤ ∫⁻ _, ENNReal.ofReal (ε / 2) ∂((P θ).map (Y θ)) := lintegral_mono hslice_le
          _ = ENNReal.ofReal (ε / 2) := by simp
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le).trans_eq
        (ENNReal.toReal_ofReal (half_pos hε).le)
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hpt θ)).trans_lt
      (half_lt_self hε)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    refine ⟨1, zero_lt_one, fun B _ _ ↦ ?_⟩
    rw [Set.range_eq_empty (fun θ : Θ ↦ ((P θ).map (fun ω ↦ X θ ω + Y θ ω)).real B),
      Real.sSup_empty]
    exact hε


end Papers.arxiv_2101_07108
