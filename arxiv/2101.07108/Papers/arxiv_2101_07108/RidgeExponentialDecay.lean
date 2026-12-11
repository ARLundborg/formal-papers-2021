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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_07108.RidgeRegressionBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential Eigenvalue Decay $O(\log n / n)$ Ridge MSPE (§4.3, §C.4: Corollary 2)

Formalization of **Corollary 2 (`cor:exponential-decay-mse`, `article.tex:3631–3650`)** of
Lundborg, Shah, and Peters (2021/2022), *Conditional Independence Testing in Hilbert Spaces with
Applications to Functional Data Analysis* (`arXiv:2101.07108v3`), proving the sharp uniform
$O(\log n / n)$ in-sample GCV ridge MSPE bound under $\mu_{\theta, k} \le a e^{-b(k+1)}$
(`cor2_exponential_decay_mse_bigO`) together with the machine-checked refutation of the
intermediate $o(\log n / n)$ inequalities in `article.tex:3640, 3648`
(`cor2_proof_bounds_not_littleO`); see `RidgeExponentialDecayCounterexample.lean` for the
end-to-end probabilistic counterexample `cor2_literal_littleO_counterexample` on `SeqL2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace
  Asymptotics

namespace Papers.arxiv_2101_07108

section Corollary2

lemma summable_exp_decay {a b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) := by
  have hr0 : 0 ≤ Real.exp (-b) := Real.exp_nonneg _
  have hr1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hfn : (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (a * Real.exp (-b)) * (Real.exp (-b)) ^ k := by
    ext k
    rw [show -b * ((k : ℝ) + 1) = -b + (k : ℝ) * (-b) by ring, Real.exp_add, Real.exp_nat_mul]
    ring
  rw [hfn]
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left _

private lemma exp_decay_gcv_inf_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n)
    (hanb : 1 ≤ a * (n : ℝ) * b) :
    sInf ((fun γ : ℝ ↦
        (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) + γ) ''
      Set.Ioi 0) ≤
      (Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let γ_star : ℝ := ((n : ℝ) * b)⁻¹
  have hγ_pos : 0 < γ_star := by positivity
  have hsum_exp : Summable (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) :=
    summable_exp_decay hb
  have hbdd : BddBelow ((fun γ : ℝ ↦
      (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) + γ) ''
      Set.Ioi 0) :=
    ⟨0, by
      rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
      have hts : 0 ≤ ∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ :=
        tsum_nonneg fun k ↦ le_min (by positivity) hγ.le
      positivity⟩
  refine (csInf_le hbdd ⟨γ_star, hγ_pos, rfl⟩).trans ?_
  dsimp only
  have hlog_nn : 0 ≤ Real.log (a * (n : ℝ) * b) := Real.log_nonneg hanb
  let M : ℕ := Nat.floor (Real.log (a * (n : ℝ) * b) / b)
  have hM_le : (M : ℝ) ≤ Real.log (a * (n : ℝ) * b) / b :=
    Nat.floor_le (div_nonneg hlog_nn hb.le)
  have hlt_M1 : Real.log (a * (n : ℝ) * b) / b < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  let f_min : ℕ → ℝ := fun k ↦ min (a * Real.exp (-b * ((k : ℝ) + 1))) γ_star
  have hf_sum : Summable f_min :=
    Summable.of_nonneg_of_le (fun k ↦ le_min (by positivity) hγ_pos.le)
      (fun _ ↦ min_le_left _ _) hsum_exp
  change (γ_star * (n : ℝ))⁻¹ * (∑' k : ℕ, f_min k) + γ_star ≤ _
  rw [← hf_sum.sum_add_tsum_nat_add M]
  have hhead : (∑ k ∈ Finset.range M, f_min k) ≤ (Real.log (a * (n : ℝ) * b) / b) * γ_star := by
    calc (∑ k ∈ Finset.range M, f_min k)
        ≤ ∑ _k ∈ Finset.range M, γ_star := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (M : ℝ) * γ_star := by simp
      _ ≤ (Real.log (a * (n : ℝ) * b) / b) * γ_star :=
          mul_le_mul_of_nonneg_right hM_le hγ_pos.le
  have hr0 : 0 ≤ Real.exp (-b) := Real.exp_nonneg _
  have hr1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hbase_le : a * Real.exp (-b * ((M : ℝ) + 1)) ≤ γ_star := by
    have h1 : -b * ((M : ℝ) + 1) ≤ -Real.log (a * (n : ℝ) * b) := by
      have hm := (div_lt_iff₀ hb).1 hlt_M1
      linarith
    calc a * Real.exp (-b * ((M : ℝ) + 1))
        ≤ a * Real.exp (-Real.log (a * (n : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) ha.le
      _ = a * (a * (n : ℝ) * b)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = γ_star := by
          dsimp only [γ_star]
          field_simp [ha.ne', hn_pos.ne', hb.ne']
  have hgeom_le : (1 - Real.exp (-b))⁻¹ ≤ (1 + b) / b := by
    have hexp_b : 1 + b ≤ Real.exp b := by
      have h := Real.add_one_le_exp b; linarith
    have hexp_neg : Real.exp (-b) ≤ (1 + b)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp_b
    have h1_sub : b / (1 + b) ≤ 1 - Real.exp (-b) := by
      have hrw : 1 - (1 + b)⁻¹ = b / (1 + b) := by
        field_simp [show (1 + b) ≠ 0 by linarith]; ring
      linarith
    have hinv := inv_anti₀ (div_pos hb (by linarith)) h1_sub
    simpa only [inv_div] using hinv
  have htail : (∑' k : ℕ, f_min (k + M)) ≤ γ_star * ((1 + b) / b) := by
    have hterm : ∀ k : ℕ, f_min (k + M) ≤ γ_star * (Real.exp (-b)) ^ k := fun k ↦ by
      refine (min_le_left _ _).trans ?_
      have hexp_split : a * Real.exp (-b * (((k + M : ℕ) : ℝ) + 1)) =
          (a * Real.exp (-b * ((M : ℝ) + 1))) * (Real.exp (-b)) ^ k := by
        push_cast
        rw [show -b * ((k : ℝ) + (M : ℝ) + 1) = -b * ((M : ℝ) + 1) + (k : ℝ) * (-b) by ring,
          Real.exp_add, Real.exp_nat_mul]
        ring
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_right hbase_le (pow_nonneg hr0 k)
    calc (∑' k : ℕ, f_min (k + M))
        ≤ ∑' k : ℕ, γ_star * (Real.exp (-b)) ^ k :=
          Summable.tsum_le_tsum hterm (hf_sum.comp_injective (add_left_injective M))
            ((summable_geometric_of_lt_one hr0 hr1).mul_left γ_star)
      _ = γ_star * (1 - Real.exp (-b))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      _ ≤ γ_star * ((1 + b) / b) := mul_le_mul_of_nonneg_left hgeom_le hγ_pos.le
  have htot : (∑ k ∈ Finset.range M, f_min k) + (∑' k : ℕ, f_min (k + M)) ≤
      γ_star * ((Real.log (a * (n : ℝ) * b) + 1 + b) / b) := by
    have hrw : (Real.log (a * (n : ℝ) * b) / b) * γ_star + γ_star * ((1 + b) / b) =
        γ_star * ((Real.log (a * (n : ℝ) * b) + 1 + b) / b) := by
      field_simp [hb.ne']; ring
    linarith
  calc (γ_star * (n : ℝ))⁻¹ *
          ((∑ k ∈ Finset.range M, f_min k) + (∑' k : ℕ, f_min (k + M))) + γ_star
      ≤ (γ_star * (n : ℝ))⁻¹ * (γ_star * ((Real.log (a * (n : ℝ) * b) + 1 + b) / b)) + γ_star :=
        add_le_add (mul_le_mul_of_nonneg_left htot (by positivity)) (le_refl _)
    _ = (Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b) := by
        dsimp only [γ_star]
        field_simp [hn_pos.ne', hb.ne']
        ring

/-- **Corollary 2 (`cor:exponential-decay-mse`, `article.tex:3631–3650`, repaired $O(\log n / n)$
bound)**: under the Hilbertian linear model setup of Lemma 19 with $\mathbb{N}$-indexed covariance
eigenvalues satisfying $\mu_{\theta, k} \le a e^{-b(k+1)}$ for some $a, b > 0$ and all $\theta \in
\Theta, k \in \mathbb{N}$, the uniform in-sample GCV ridge MSPE satisfies the explicit
non-asymptotic upper bound
\[
  \sup_{\theta \in \Theta} \mathbb{E}_\theta\left[\frac{1}{n} \sum_{i=1}^n
    \lVert \mathscr{S}_\theta(Z_{i, \theta}) - \hat{f}_{\hat{\gamma}}(Z_{i, \theta}) \rVert^2\right]
  \le \max(\sigma^2, C^2) \frac{\log(a n b) + 2 + b}{n b}
\]
for all $n \ge 1$ with $a n b \ge 1$, and hence is $O(\log n / n)$ as $n \to \infty$ (repairing the
literal $o(\log n / n)$ typo in `article.tex:3634, 3640, 3648`; see
`cor2_proof_bounds_not_littleO` and `cor2_literal_littleO_counterexample`). -/
theorem cor2_exponential_decay_mse_bigO {Θ Ω H_Z H_X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H_X} {Z : Θ → Ω → H_Z}
    {X_seq : ℕ → Θ → Ω → H_X} {Z_seq : ℕ → Θ → Ω → H_Z}
    (S : Θ → HSOp H_Z H_X)
    {C σ_sq a b : ℝ} (hC_pos : 0 < C) (hσ_pos : 0 < σ_sq) (ha : 0 < a) (hb : 0 < b)
    (hS_le : ∀ θ, ‖S θ‖ ≤ C)
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (hindep : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hident : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ))
    (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    (b_Z : (θ : Θ) → HilbertBasis ℕ ℝ H_Z) {μ : Θ → ℕ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    (hμ_exp : ∀ θ (k : ℕ), μ θ k ≤ a * Real.exp (-b * ((k : ℝ) + 1)))
    (hε_lp2 : ∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hε_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ σ_sq) :
    (∀ {n : ℕ}, 1 ≤ n → 1 ≤ a * (n : ℝ) * b →
      sSup (Set.range fun θ : Θ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
        max σ_sq (C ^ 2) * ((Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b))) ∧
    ((fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) := by
  have hsum_exp : Summable (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) :=
    summable_exp_decay hb
  have hinf_mono : ∀ (θ : Θ) {n : ℕ}, 1 ≤ n →
      sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (μ θ k) γ) + γ) '' Set.Ioi 0) ≤
        sInf ((fun γ : ℝ ↦
            (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) + γ) ''
          Set.Ioi 0) := by
    intro θ n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hμ_nn : ∀ k : ℕ, 0 ≤ μ θ k := fun k ↦ by
      have h1 := inner_crossCovOp (hZ_lp2 θ) (hZ_lp2 θ) (b_Z θ k) (b_Z θ k)
      rw [hZ_mean θ] at h1
      simp only [sub_zero, ← sq] at h1
      have h2 : ⟪covOp (P θ) (Z θ) (b_Z θ k), b_Z θ k⟫_ℝ = μ θ k := by
        rw [hcoveig θ k, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          (b_Z θ).orthonormal.1 k, one_pow, mul_one]
      have h3 : 0 ≤ ∫ ω, ⟪Z θ ω, b_Z θ k⟫_ℝ ^ 2 ∂P θ := integral_nonneg fun _ ↦ sq_nonneg _
      change ⟪covOp (P θ) (Z θ) (b_Z θ k), b_Z θ k⟫_ℝ = _ at h1
      linarith
    have hbdd : BddBelow ((fun γ : ℝ ↦
        (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (μ θ k) γ) + γ) '' Set.Ioi 0) :=
      ⟨0, by
        rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
        have hts : 0 ≤ ∑' k : ℕ, min (μ θ k) γ := tsum_nonneg fun k ↦ le_min (hμ_nn k) hγ.le
        positivity⟩
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
    refine (csInf_le hbdd ⟨γ, hγ, rfl⟩).trans ?_
    dsimp only
    have hs1 : Summable (fun k : ℕ ↦ min (μ θ k) γ) :=
      Summable.of_nonneg_of_le (fun k ↦ le_min (hμ_nn k) hγ.le)
        (fun k ↦ (min_le_left _ _).trans (hμ_exp θ k)) hsum_exp
    have hs2 : Summable (fun k : ℕ ↦ min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) :=
      Summable.of_nonneg_of_le (fun k ↦ le_min (by positivity) hγ.le)
        (fun _ ↦ min_le_left _ _) hsum_exp
    have hts_le : (∑' k : ℕ, min (μ θ k) γ) ≤
        ∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ :=
      Summable.tsum_le_tsum (fun k ↦ min_le_min_right γ (hμ_exp θ k)) hs1 hs2
    have hm := mul_le_mul_of_nonneg_left hts_le (by positivity : 0 ≤ (γ * (n : ℝ))⁻¹)
    linarith
  have hnonasymp : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ a * (n : ℝ) * b →
      sSup (Set.range fun θ : Θ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
        max σ_sq (C ^ 2) * ((Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b)) := by
    intro n hn hanb
    have h19 := lemma19_ridge_gcv_mspe_upper_bound P S hC_pos hσ_pos hS_le hX_seq_meas hZ_seq_meas
      hindep hident hZ_lp2 hZ_mean b_Z hcoveig hε_lp2 hε_ce hε_var hn
    have hexp_bd := exp_decay_gcv_inf_le ha hb hn hanb
    have hbdd : BddAbove (Set.range fun θ : Θ ↦
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (μ θ k) γ) + γ) '' Set.Ioi 0)) :=
      ⟨(Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b), by
        rintro _ ⟨θ, rfl⟩
        exact (hinf_mono θ hn).trans hexp_bd⟩
    refine (h19.2.2 hbdd).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left hσ_pos.le)
    by_cases hΘ : Nonempty Θ
    · have : Nonempty Θ := hΘ
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      exact (hinf_mono θ hn).trans hexp_bd
    · have : IsEmpty Θ := not_nonempty_iff.1 hΘ
      rw [Set.range_eq_empty, Real.sSup_empty]
      have hlog_nn : 0 ≤ Real.log (a * (n : ℝ) * b) := Real.log_nonneg hanb
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      positivity
  refine ⟨hnonasymp, ?_⟩
  let C_rate : ℝ := max σ_sq (C ^ 2) * ((|Real.log (a * b)| + 3 + b) / b)
  refine Asymptotics.isBigO_iff.2 ⟨C_rate, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (Real.exp 1) ((a * b)⁻¹) + 1)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn_max
  have hn1 : 1 ≤ n := le_of_max_le_right hn_max
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn_ge : max (Real.exp 1) ((a * b)⁻¹) + 1 ≤ (n : ℝ) :=
    hN₀.trans (Nat.cast_le.2 (le_of_max_le_left hn_max))
  have hn_exp1 : Real.exp 1 ≤ (n : ℝ) := (le_max_left _ _).trans (by linarith)
  have hn_ab : (a * b)⁻¹ ≤ (n : ℝ) := (le_max_right _ _).trans (by linarith)
  have hanb : 1 ≤ a * (n : ℝ) * b := by
    have hab_pos : 0 < a * b := mul_pos ha hb
    have h1 := mul_le_mul_of_nonneg_left hn_ab hab_pos.le
    rw [mul_inv_cancel₀ hab_pos.ne'] at h1
    linarith
  have hlog_n_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hn_exp1
    rwa [Real.log_exp] at h
  have hlhs_nn : 0 ≤ sSup (Set.range fun θ : Θ ↦
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(S θ).op (Z_seq i θ ω) -
          ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) :=
    Real.sSup_nonneg (by
      rintro _ ⟨θ, rfl⟩
      exact integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hrhs_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  refine (hnonasymp hn1 hanb).trans ?_
  have hlog_split : Real.log (a * (n : ℝ) * b) = Real.log (a * b) + Real.log (n : ℝ) := by
    rw [show a * (n : ℝ) * b = (a * b) * (n : ℝ) by ring,
      Real.log_mul (mul_pos ha hb).ne' hn_pos.ne']
  have hnum_le : Real.log (a * (n : ℝ) * b) + 2 + b ≤
      (|Real.log (a * b)| + 3 + b) * Real.log (n : ℝ) := by
    rw [hlog_split]
    have habs : Real.log (a * b) ≤ |Real.log (a * b)| := le_abs_self _
    have hmul1 : |Real.log (a * b)| + 2 + b ≤
        (|Real.log (a * b)| + 2 + b) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog_n_ge1
    have hrw_mul : (|Real.log (a * b)| + 3 + b) * Real.log (n : ℝ) =
        (|Real.log (a * b)| + 2 + b) * Real.log (n : ℝ) + Real.log (n : ℝ) := by ring
    linarith
  have hfrac_le : (Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b) ≤
      ((|Real.log (a * b)| + 3 + b) / b) * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc (Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b)
        ≤ ((|Real.log (a * b)| + 3 + b) * Real.log (n : ℝ)) / ((n : ℝ) * b) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ((|Real.log (a * b)| + 3 + b) / b) * (Real.log (n : ℝ) / (n : ℝ)) := by
          field_simp [hn_pos.ne', hb.ne']
  calc max σ_sq (C ^ 2) * ((Real.log (a * (n : ℝ) * b) + 2 + b) / ((n : ℝ) * b))
      ≤ max σ_sq (C ^ 2) *
          (((|Real.log (a * b)| + 3 + b) / b) * (Real.log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hfrac_le (le_max_of_le_left hσ_pos.le)
    _ = C_rate * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [C_rate]; ring

/-- **Machine-checked refutation of the intermediate $o(\log n / n)$ claims in the proof of
Corollary 2 (`article.tex:3640, 3648`)**: for all $a, b > 0$, both the Lemma 19 infimum
$u_n := \inf_{\gamma > 0}(\frac{1}{\gamma n} \sum_{k=0}^\infty \min(a e^{-b(k+1)}, \gamma) +
\gamma)$ (`article.tex:3640`) and the closed-form proof bound $v_n := \frac{\log(a n b) + 2}{n b}$
(`article.tex:3648`) satisfy $u_n \ge \frac{1}{8 b} \frac{\log n}{n}$ eventually and are **not**
$o(\log n / n)$. -/
theorem cor2_proof_bounds_not_littleO {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let u : ℕ → ℝ := fun n ↦
      sInf ((fun γ : ℝ ↦
          (γ * (n : ℝ))⁻¹ * (∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) + γ) ''
        Set.Ioi 0)
    let v : ℕ → ℝ := fun n ↦ (Real.log (a * (n : ℝ) * b) + 2) / ((n : ℝ) * b)
    (∀ᶠ (n : ℕ) in atTop, (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤ u n) ∧
    ¬ (u =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) ∧
    ¬ (v =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) := by
  intro u v
  have hsum_exp : Summable (fun k : ℕ ↦ a * Real.exp (-b * ((k : ℝ) + 1))) :=
    summable_exp_decay hb
  have hu_low : ∀ᶠ (n : ℕ) in atTop, (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤ u n := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (max (8 * b) (2 / (a * b)) + 1) + 1)
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn_max
    have hn1 : 1 ≤ n := le_of_max_le_right hn_max
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hn_ge : Real.exp (max (8 * b) (2 / (a * b)) + 1) ≤ (n : ℝ) := by
      have h := hN₀.trans (Nat.cast_le.2 (le_of_max_le_left hn_max))
      linarith
    have hlog_ge : max (8 * b) (2 / (a * b)) + 1 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hn_ge
      rwa [Real.log_exp] at h
    have hlog_8b : 8 * b ≤ Real.log (n : ℝ) := (le_max_left _ _).trans (by linarith)
    have hlog_ab : 2 / (a * b) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans (by linarith)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hexp_quarter : Real.log (n : ℝ) / (4 * b * (n : ℝ)) ≤
        a * Real.exp (-(Real.log (n : ℝ) / 4)) := by
      have he2 : Real.log (n : ℝ) / 2 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
        have h := Real.add_one_le_exp (Real.log (n : ℝ) / 2); linarith
      have he4 : 1 / (2 * (a * b)) ≤ Real.exp (Real.log (n : ℝ) / 4) := by
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) / 4)
        have h2 : 1 / (2 * (a * b)) ≤ Real.log (n : ℝ) / 4 := by
          have hrw : 1 / (2 * (a * b)) = (2 / (a * b)) / 4 := by ring
          rw [hrw]
          exact div_le_div_of_nonneg_right hlog_ab (by norm_num)
        linarith
      have hn_prod : (n : ℝ) = Real.exp (Real.log (n : ℝ) / 4) *
          (Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add,
          show Real.log (n : ℝ) / 4 + (Real.log (n : ℝ) / 2 + Real.log (n : ℝ) / 4) =
            Real.log (n : ℝ) by ring,
          Real.exp_log hn_pos]
      have hprod_ge : Real.exp (Real.log (n : ℝ) / 4) * (Real.log (n : ℝ) / (4 * a * b)) ≤
          (n : ℝ) := by
        refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans_eq hn_prod.symm
        calc Real.log (n : ℝ) / (4 * a * b)
            = (Real.log (n : ℝ) / 2) * (1 / (2 * (a * b))) := by ring
          _ ≤ Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 4) :=
              mul_le_mul he2 he4 (by positivity) (Real.exp_nonneg _)
      rw [div_le_iff₀ (by positivity : 0 < 4 * b * (n : ℝ))]
      calc Real.log (n : ℝ)
          = (4 * a * b) * (Real.exp (Real.log (n : ℝ) / 4) *
              Real.exp (-(Real.log (n : ℝ) / 4))) *
              (Real.log (n : ℝ) / (4 * a * b)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            field_simp [ha.ne', hb.ne']
        _ = (a * Real.exp (-(Real.log (n : ℝ) / 4))) * (4 * b *
              (Real.exp (Real.log (n : ℝ) / 4) * (Real.log (n : ℝ) / (4 * a * b)))) := by ring
        _ ≤ (a * Real.exp (-(Real.log (n : ℝ) / 4))) * (4 * b * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod_ge (by positivity)) (by positivity)
    let m_n : ℕ := Nat.floor (Real.log (n : ℝ) / (4 * b))
    have hm_le : (m_n : ℝ) ≤ Real.log (n : ℝ) / (4 * b) := Nat.floor_le (by positivity)
    have hm_gt : Real.log (n : ℝ) / (8 * b) ≤ (m_n : ℝ) := by
      have h1 : Real.log (n : ℝ) / (4 * b) - 1 < (m_n : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h2 : 2 ≤ Real.log (n : ℝ) / (4 * b) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : Real.log (n : ℝ) / (8 * b) = (Real.log (n : ℝ) / (4 * b)) / 2 := by ring
      linarith
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
    dsimp only
    by_cases hγ_ge : (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤ γ
    · have hts_nn : 0 ≤ ∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ :=
        tsum_nonneg fun k ↦ le_min (by positivity) hγ.le
      have hterm_nn :
          0 ≤ (γ * (n : ℝ))⁻¹ * ∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ :=
        mul_nonneg (by positivity) hts_nn
      linarith
    · have hγ_lt : γ < Real.log (n : ℝ) / (4 * b * (n : ℝ)) := by
        have h1 : γ < (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) := not_le.1 hγ_ge
        have h2 : (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤
            Real.log (n : ℝ) / (4 * b * (n : ℝ)) := by
          have hrw1 : (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) =
              Real.log (n : ℝ) / (8 * b * (n : ℝ)) := by ring
          rw [hrw1]
          exact div_le_div_of_nonneg_left hlog_pos.le (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
        exact h1.trans_le h2
      have hf_sum : Summable (fun k : ℕ ↦ min (a * Real.exp (-b * ((k : ℝ) + 1))) γ) :=
        Summable.of_nonneg_of_le (fun k ↦ le_min (by positivity) hγ.le)
          (fun _ ↦ min_le_left _ _) hsum_exp
      have hsum_m : (m_n : ℝ) * γ ≤ ∑' k : ℕ, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ := by
        refine (le_of_eq ?_).trans
          (hf_sum.sum_le_tsum (Finset.range m_n) fun k _ ↦ le_min (by positivity) hγ.le)
        calc (m_n : ℝ) * γ
            = ∑ _k ∈ Finset.range m_n, γ := by simp
          _ = ∑ k ∈ Finset.range m_n, min (a * Real.exp (-b * ((k : ℝ) + 1))) γ := by
              refine Finset.sum_congr rfl fun k hk ↦ (min_eq_right ?_).symm
              have hk1 : (k : ℝ) + 1 ≤ (m_n : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk)
              have hbk : -b * ((k : ℝ) + 1) ≥ -(Real.log (n : ℝ) / 4) := by
                have hm1 : b * ((k : ℝ) + 1) ≤ b * (Real.log (n : ℝ) / (4 * b)) :=
                  mul_le_mul_of_nonneg_left (hk1.trans hm_le) hb.le
                have hm2 : b * (Real.log (n : ℝ) / (4 * b)) = Real.log (n : ℝ) / 4 := by
                  field_simp [hb.ne']
                linarith
              exact hγ_lt.le.trans (hexp_quarter.trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hbk) ha.le))
      have hdiv : (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤
          (γ * (n : ℝ))⁻¹ * ((m_n : ℝ) * γ) := by
        have hrw : (γ * (n : ℝ))⁻¹ * ((m_n : ℝ) * γ) = (m_n : ℝ) / (n : ℝ) := by
          field_simp [hγ.ne', hn_pos.ne']
        rw [hrw]
        calc (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ))
            = (Real.log (n : ℝ) / (8 * b)) / (n : ℝ) := by ring
          _ ≤ (m_n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hm_gt hn_pos.le
      have hm_ts := mul_le_mul_of_nonneg_left hsum_m (by positivity : 0 ≤ (γ * (n : ℝ))⁻¹)
      linarith
  have hnot_u : ¬ (u =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) := by
    intro ho
    have hbd := (Asymptotics.isLittleO_iff.1 ho) (by positivity : 0 < (16 * b)⁻¹)
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp 1 + 1)
    have hpos_ev : ∀ᶠ (n : ℕ) in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn_m
      have hn1 : 1 ≤ n := le_of_max_le_right hn_m
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hn_e : Real.exp 1 ≤ (n : ℝ) := by
        have h := hN₁.trans (Nat.cast_le.2 (le_of_max_le_left hn_m)); linarith
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 1) hn_e; rwa [Real.log_exp] at h
      exact div_pos (by linarith) hn_pos
    obtain ⟨n, hn_low, hn_up, hn_pos_g⟩ := (hu_low.and (hbd.and hpos_ev)).exists
    have hu_nn : 0 ≤ u n := (mul_nonneg (by positivity) hn_pos_g.le).trans hn_low
    rw [Real.norm_eq_abs, abs_of_nonneg hu_nn, Real.norm_eq_abs, abs_of_pos hn_pos_g] at hn_up
    have h16_lt_8 : (16 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) <
        (8 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) := by
      refine mul_lt_mul_of_pos_right ?_ hn_pos_g
      exact inv_strictAnti₀ (by positivity) (by linarith)
    linarith
  have hnot_v : ¬ (v =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) := by
    intro ho
    have hbd := (Asymptotics.isLittleO_iff.1 ho) (by positivity : 0 < (4 * b)⁻¹)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max (Real.exp 2) ((a * b)⁻¹ ^ 2) + 1)
    have hv_ev : ∀ᶠ (n : ℕ) in atTop,
        0 < Real.log (n : ℝ) / (n : ℝ) ∧
          (2 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) ≤ v n := by
      filter_upwards [eventually_ge_atTop (max N₂ 1)] with n hn_m
      have hn1 : 1 ≤ n := le_of_max_le_right hn_m
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hn_ge : max (Real.exp 2) ((a * b)⁻¹ ^ 2) + 1 ≤ (n : ℝ) :=
        hN₂.trans (Nat.cast_le.2 (le_of_max_le_left hn_m))
      have hn_e : Real.exp 2 ≤ (n : ℝ) := (le_max_left _ _).trans (by linarith)
      have hn_ab2 : (a * b)⁻¹ ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans (by linarith)
      have hlog2 : 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 2) hn_e; rwa [Real.log_exp] at h
      have hrt_le : Real.sqrt (n : ℝ) ≤ a * (n : ℝ) * b := by
        have hab_pos : 0 < a * b := mul_pos ha hb
        have h1 : (a * b)⁻¹ ≤ Real.sqrt (n : ℝ) := by
          have hs := Real.sqrt_le_sqrt hn_ab2
          rwa [Real.sqrt_sq (by positivity)] at hs
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hab_pos.le (Real.sqrt_nonneg (n : ℝ)))
        have hrw1 : a * b * Real.sqrt (n : ℝ) * (a * b)⁻¹ = Real.sqrt (n : ℝ) := by
          field_simp [hab_pos.ne']
        have hrw2 : a * b * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = a * (n : ℝ) * b := by
          rw [mul_assoc (a * b), Real.mul_self_sqrt hn_pos.le]; ring
        linarith
      have hlog_anb : Real.log (n : ℝ) / 2 ≤ Real.log (a * (n : ℝ) * b) := by
        have h := Real.log_le_log (Real.sqrt_pos.2 hn_pos) hrt_le
        rwa [Real.log_sqrt hn_pos.le] at h
      refine ⟨div_pos (by linarith) hn_pos, ?_⟩
      dsimp only [v]
      calc (2 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ))
          = (Real.log (n : ℝ) / 2) / ((n : ℝ) * b) := by ring
        _ ≤ (Real.log (a * (n : ℝ) * b) + 2) / ((n : ℝ) * b) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    obtain ⟨n, hn_up, hn_pos_g, hn_low⟩ := (hbd.and hv_ev).exists
    have hv_nn : 0 ≤ v n := (mul_nonneg (by positivity) hn_pos_g.le).trans hn_low
    rw [Real.norm_eq_abs, abs_of_nonneg hv_nn, Real.norm_eq_abs, abs_of_pos hn_pos_g] at hn_up
    have h4_lt_2 : (4 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) <
        (2 * b)⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_lt_mul_of_pos_right (inv_strictAnti₀ (by positivity) (by linarith)) hn_pos_g
    linarith
  exact ⟨hu_low, hnot_u, hnot_v⟩

end Corollary2

end Papers.arxiv_2101_07108
