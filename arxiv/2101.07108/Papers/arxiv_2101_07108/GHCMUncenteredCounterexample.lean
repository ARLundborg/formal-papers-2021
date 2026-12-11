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

public import Papers.arxiv_2101_07108.GHCMSampleSplitPower

import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric

/-!
# Counterexample to the Literal Uncentered Covariance Formula in Theorem 4 (§4.2)

Machine-checked counterexample `thm4_uncentered_cov_counterexample` refuting the literal uncentered
population operator $\mathscr{C}_P = \mathbb{E}_P[(\varepsilon_P \otimes \xi_P)
\otimes_{\mathrm{HS}} (\varepsilon_P \otimes \xi_P)]$ in **Theorem 4 (`article.tex:816–818`)** under
non-null alternatives ($\mathscr{K}_P \neq 0$), demonstrating why the centered covariance operator
$\mathscr{C}_P^{\mathrm{cent}} = \mathrm{Cov}_P(\varepsilon_P \otimes \xi_P)$ is required.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

private lemma add_group_sub_triangle_id {G : Type*} [AddCommGroup G] (a b c : G) :
    a - b = (c - b) - (c - a) := by
  abel

section UncenteredCounterexample

/-! ## 3. Machine-Checked Counterexample to the Literal Uncentered $\mathscr{C}_P$ Formula -/

private lemma uncentered_counterexample_moments :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Unit → Measure Ω)
      (_ : ∀ u, IsProbabilityMeasure (P u))
      (X_seq : ℕ → Unit → Ω → ℝ)
      (X : Unit → Ω → ℝ),
      (∀ u, Measurable (X u)) ∧
      (∀ k u, Measurable (X_seq k u)) ∧
      (∀ u, iIndepFun (fun k ω ↦ (X_seq k u ω, X_seq k u ω, ())) (P u)) ∧
      (∀ k u, IdentDistrib (fun ω ↦ (X_seq k u ω, X_seq k u ω, ()))
        (fun ω ↦ (X u ω, X u ω, ())) (P u) (P u)) ∧
      (∀ u, ∫ ω, X u ω ∂P u = 0) ∧
      (∀ k, ∫ ω, X_seq k () ω ∂P () = 0) ∧
      (∀ k, ∫ ω, ‖X_seq k () ω‖ ^ 2 ∂P () = 2) ∧
      (∀ u ω, |X u ω| ≤ 2) ∧
      1 ≤ ∫ ω, ‖X () ω‖ ^ 2 * ‖X () ω‖ ^ 2 ∂P () ∧
      ghcmPopCov (P ()) (X ()) (X ()) =
        (5 : ℝ) • tcOuter (hsOuter (1 : ℝ) (1 : ℝ)) (hsOuter (1 : ℝ) (1 : ℝ)) ∧
      ghcmCenteredPopCov (P ()) (X ()) (X ()) =
        (1 : ℝ) • tcOuter (hsOuter (1 : ℝ) (1 : ℝ)) (hsOuter (1 : ℝ) (1 : ℝ)) := by
  let val4 : Fin 4 → ℝ := fun a ↦
    if a = 0 then 1 else if a = 1 then -1 else if a = 2 then Real.sqrt 3 else -Real.sqrt 3
  have hv0 : val4 0 = 1 := rfl
  have hv1 : val4 1 = -1 := rfl
  have hv2 : val4 2 = Real.sqrt 3 := rfl
  have hv3 : val4 3 = -Real.sqrt 3 := rfl
  let μ₀ : Measure (Fin 4) :=
    ((4 : ℝ≥0∞)⁻¹) • ((Measure.dirac 0 + Measure.dirac 1) + (Measure.dirac 2 + Measure.dirac 3))
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    dsimp only [μ₀]
    simp only [smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show ((1 : ℝ≥0∞) + 1) + (1 + 1) = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hint_μ₀ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (φ : Fin 4 → E),
      ∫ a, φ a ∂μ₀ = ((4 : ℝ)⁻¹) • (φ 0 + φ 1 + φ 2 + φ 3) := by
    intro E _ _ _ _ _ _ φ
    have hd : ∀ a : Fin 4, Integrable φ (Measure.dirac a) :=
      fun a ↦ integrable_dirac (by simp : ‖φ a‖ₑ < ⊤)
    dsimp only [μ₀]
    rw [integral_smul_measure,
      integral_add_measure ((hd 0).add_measure (hd 1)) ((hd 2).add_measure (hd 3)),
      integral_add_measure (hd 0) (hd 1), integral_add_measure (hd 2) (hd 3)]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← add_assoc]
  let Ω := ℕ → Fin 4
  let P : Unit → Measure Ω := fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ₀
  have : ∀ u : Unit, IsProbabilityMeasure (P u) := fun _ ↦ inferInstance
  let X_seq : ℕ → Unit → Ω → ℝ := fun k _ ω ↦ val4 (ω k)
  let Z_seq : ℕ → Unit → Ω → Unit := fun _ _ _ ↦ ()
  let X : Unit → Ω → ℝ := fun _ ω ↦ val4 (ω 0)
  let Z : Unit → Ω → Unit := fun _ _ ↦ ()
  have hval_m : Measurable val4 := measurable_of_finite val4
  have hcoord_indep : iIndepFun (fun (k : ℕ) (ω : Ω) ↦ ω k) (P ()) :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep_sample : ∀ u, iIndepFun (fun k ω ↦ (X_seq k u ω, X_seq k u ω, Z_seq k u ω)) (P u) :=
    fun _ ↦ hcoord_indep.comp (fun _ a ↦ (val4 a, val4 a, ()))
      (fun _ ↦ hval_m.prodMk (hval_m.prodMk measurable_const))
  have hmap_coord : ∀ k : ℕ, (P ()).map (fun ω : Ω ↦ ω k) = μ₀ :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) k
  have hident_sample : ∀ k u, IdentDistrib (fun ω ↦ (X_seq k u ω, X_seq k u ω, Z_seq k u ω))
      (fun ω ↦ (X u ω, X u ω, Z u ω)) (P u) (P u) := fun k _ ↦ by
    have hmk : Measurable (fun a : Fin 4 ↦ (val4 a, val4 a, ())) :=
      hval_m.prodMk (hval_m.prodMk measurable_const)
    refine ⟨(hmk.comp (measurable_pi_apply k)).aemeasurable,
      (hmk.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 : (P ()).map (fun ω : Ω ↦ (val4 (ω k), val4 (ω k), ())) =
        ((P ()).map (fun ω : Ω ↦ ω k)).map (fun a : Fin 4 ↦ (val4 a, val4 a, ())) :=
      (Measure.map_map hmk (measurable_pi_apply k)).symm
    have h2 : (P ()).map (fun ω : Ω ↦ (val4 (ω 0), val4 (ω 0), ())) =
        ((P ()).map (fun ω : Ω ↦ ω 0)).map (fun a : Fin 4 ↦ (val4 a, val4 a, ())) :=
      (Measure.map_map hmk (measurable_pi_apply 0)).symm
    rw [h1, h2, hmap_coord k, hmap_coord 0]
  have hint_P : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (φ : Fin 4 → E),
      ∫ ω, φ (ω 0) ∂P () = ((4 : ℝ)⁻¹) • (φ 0 + φ 1 + φ 2 + φ 3) := fun φ ↦ by
    have hm : Measurable φ := measurable_of_finite φ
    have h1 : ∫ ω, φ (ω 0) ∂P () = ∫ a, φ a ∂((P ()).map (fun ω : Ω ↦ ω 0)) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hm.aestronglyMeasurable).symm
    rw [h1, hmap_coord 0, hint_μ₀ φ]
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hX_mean : ∀ u, ∫ ω, X u ω ∂P u = 0 := fun _ ↦ by
    change ∫ ω, val4 (ω 0) ∂P () = 0
    rw [hint_P val4, hv0, hv1, hv2, hv3, smul_eq_mul]
    ring
  have hXk_mean : ∀ k, ∫ ω, X_seq k () ω ∂P () = 0 := fun k ↦
    (((hident_sample k ()).comp measurable_fst).integral_eq).trans (hX_mean ())
  have hXk2_mean : ∀ k, ∫ ω, ‖X_seq k () ω‖ ^ 2 ∂P () = 2 := fun k ↦ by
    have hid2 := ((hident_sample k ()).comp
      (((continuous_pow 2).comp continuous_norm).measurable.comp measurable_fst)).integral_eq
    dsimp only [Function.comp_apply] at hid2
    rw [hid2]; change ∫ ω, ‖val4 (ω 0)‖ ^ 2 ∂P () = 2
    rw [hint_P (fun a ↦ ‖val4 a‖ ^ 2), hv0, hv1, hv2, hv3]
    simp only [Real.norm_eq_abs, sq_abs, neg_sq, hrt3_sq, smul_eq_mul]
    norm_num
  have hX_bd : ∀ u ω, |X u ω| ≤ 2 := fun _ ω ↦ by
    dsimp only [X]
    generalize ω 0 = a
    fin_cases a
    · dsimp only [val4]; norm_num
    · dsimp only [val4]; norm_num
    · change |Real.sqrt 3| ≤ 2
      rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    · change |-Real.sqrt 3| ≤ 2
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hmom4 : 1 ≤ ∫ ω, ‖X () ω‖ ^ 2 * ‖X () ω‖ ^ 2 ∂P () := by
    change 1 ≤ ∫ ω, ‖val4 (ω 0)‖ ^ 2 * ‖val4 (ω 0)‖ ^ 2 ∂P ()
    rw [hint_P (fun a ↦ ‖val4 a‖ ^ 2 * ‖val4 a‖ ^ 2), hv0, hv1, hv2, hv3]
    simp only [Real.norm_eq_abs, sq_abs, neg_sq, hrt3_sq, smul_eq_mul]
    norm_num
  let e1 : HSOp ℝ ℝ := hsOuter (1 : ℝ) (1 : ℝ)
  let E1 : TraceClassOp (HSOp ℝ ℝ) := tcOuter e1 e1
  have houter_val : ∀ a : Fin 4, hsOuter (val4 a) (val4 a) = (val4 a ^ 2) • e1 := fun a ↦ by
    apply HSOp.ext_op; apply ContinuousLinearMap.ext; intro x
    simp only [hsOuter_op_apply, HSOp.op_smul, smul_apply, e1,
      RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
    ring
  have hK_val : ghcmExpCondCov (P ()) (X ()) (X ()) = (2 : ℝ) • e1 := by
    dsimp only [ghcmExpCondCov, X]
    rw [hint_P (fun a ↦ hsOuter (val4 a) (val4 a)),
      houter_val 0, houter_val 1, houter_val 2, houter_val 3,
      hv0, hv1, hv2, hv3, ← add_smul, ← add_smul, ← add_smul, smul_smul, neg_sq, hrt3_sq]
    congr 1; norm_num
  have hCpop_val : ghcmPopCov (P ()) (X ()) (X ()) = (5 : ℝ) • E1 := by
    dsimp only [ghcmPopCov, X]
    rw [hint_P (fun a ↦ tcOuter (hsOuter (val4 a) (val4 a)) (hsOuter (val4 a) (val4 a)))]
    have htc : ∀ a : Fin 4,
        tcOuter (hsOuter (val4 a) (val4 a)) (hsOuter (val4 a) (val4 a)) =
          ((val4 a ^ 2) ^ 2) • E1 := fun a ↦ by
      rw [houter_val a]; apply TraceClassOp.ext_op; apply ContinuousLinearMap.ext; intro T
      simp only [tcOuter_op_apply, TraceClassOp.op_smul, smul_apply,
        inner_smul_left, RCLike.conj_to_real, smul_smul, E1]
      congr 1; ring
    rw [htc 0, htc 1, htc 2, htc 3, hv0, hv1, hv2, hv3,
      ← add_smul, ← add_smul, ← add_smul, smul_smul, neg_sq, hrt3_sq]
    congr 1; norm_num
  have hCcent_val : ghcmCenteredPopCov (P ()) (X ()) (X ()) = (1 : ℝ) • E1 := by
    have hX0_m : Measurable (X ()) := hval_m.comp (measurable_pi_apply 0)
    have hW_lp2 : MemLp (fun ω ↦ hsOuter (X () ω) (X () ω)) 2 (P ()) :=
      MemLp.of_bound
        (by
          simpa only [Function.comp_def, hsOuterCLM_apply] using
            hsOuterCLM.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
              (hX0_m.aestronglyMeasurable.prodMk hX0_m.aestronglyMeasurable))
        4 (Eventually.of_forall fun ω ↦ by
          rw [norm_hsOuter, Real.norm_eq_abs]
          nlinarith [hX_bd () ω, abs_nonneg (X () ω)])
    rw [ghcmCenteredPopCov_eq_sub_tcOuter hW_lp2, hCpop_val, hK_val]
    have hKK : tcOuter ((2 : ℝ) • e1) ((2 : ℝ) • e1) = (4 : ℝ) • E1 := by
      apply TraceClassOp.ext_op; apply ContinuousLinearMap.ext; intro T
      simp only [tcOuter_op_apply, TraceClassOp.op_smul, smul_apply,
        inner_smul_left, RCLike.conj_to_real, smul_smul, E1]
      congr 1; ring
    rw [hKK, ← sub_smul]; congr 1; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, X_seq, X,
    fun _ ↦ hval_m.comp (measurable_pi_apply 0),
    fun k _ ↦ hval_m.comp (measurable_pi_apply k),
    hindep_sample, hident_sample, hX_mean, hXk_mean, hXk2_mean, hX_bd, hmom4,
    hCpop_val, hCcent_val⟩

/-- **Machine-checked counterexample to the literal uncentered $\mathscr{C}_P$ formula in
Theorem 4 (`article.tex:816–818`)**: under non-null alternatives ($\mathscr{K}_P =
\mathbb{E}_P[\varepsilon_P \otimes \xi_P] \neq 0$), there exists a distribution $P_0$ of
$(X, Y, Z) \in \mathbb{R} \times \mathbb{R} \times \{*\}$ satisfying **every** hypothesis of
Theorem 4 (including $\lVert \mathscr{C}_{P_0}^{\mathrm{cent}} \rVert_{\mathrm{op}} = 1 > 0$ and
$\lVert \mathscr{C}_{P_0} \rVert_{\mathrm{op}} = 5 > 0$, with oracle regressions $\hat{f} = 0,
\hat{g} = 0$) for which $\mathscr{C}_{P_0} \neq \mathscr{C}_{P_0}^{\mathrm{cent}}$,
$\lVert \hat{\mathscr{C}} - \mathscr{C}_{P_0} \rVert_{\mathrm{TR}}$ does **not** converge in
probability to $0$, and $\tilde{\mathscr{T}}_n$ does **not** converge in distribution to
$\mathcal{N}(0, \mathscr{C}_{P_0})$. -/
theorem thm4_uncentered_cov_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Unit → Measure Ω)
      (_ : ∀ u, IsProbabilityMeasure (P u))
      (X_seq Y_seq : ℕ → Unit → Ω → ℝ) (Z_seq : ℕ → Unit → Ω → Unit)
      (X Y : Unit → Ω → ℝ) (Z : Unit → Ω → Unit),
      (∀ u, iIndepFun (fun k ω ↦ (X_seq k u ω, Y_seq k u ω, Z_seq k u ω)) (P u)) ∧
      (∀ k u, IdentDistrib (fun ω ↦ (X_seq k u ω, Y_seq k u ω, Z_seq k u ω))
        (fun ω ↦ (X u ω, Y u ω, Z u ω)) (P u) (P u)) ∧
      (∀ u, ∫ ω, X u ω ∂P u = 0) ∧
      (∀ u, ∫ ω, Y u ω ∂P u = 0) ∧
      0 < ‖(ghcmCenteredPopCov (P ()) (X ()) (Y ())).op‖ ∧
      0 < ‖(ghcmPopCov (P ()) (X ()) (Y ())).op‖ ∧
      ghcmPopCov (P ()) (X ()) (Y ()) ≠ ghcmCenteredPopCov (P ()) (X ()) (Y ()) ∧
      ¬ UniformlyConvergesInProb P
          (fun n u ω ↦ ghcmEmpCov (fun i : Fin n ↦ X_seq i u ω) (fun i : Fin n ↦ Y_seq i u ω))
          (fun u _ ↦ ghcmPopCov (P u) (X u) (Y u)) ∧
      ¬ Tendsto (fun n : ℕ ↦ MeasureTheory.boundedLipDist
          ((P ()).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
            (ghcmResidualOuter (fun j : Fin n ↦ X_seq j () ω) (fun j : Fin n ↦ Y_seq j () ω) i -
              ghcmExpCondCov (P ()) (X ()) (Y ()))))
          (hilbertGaussian 0 (ghcmPopCov (P ()) (X ()) (Y ())).op)) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, hP_prob, X_seq, X, hX_m, hXk_m, hindep_sample, hident_sample,
    hX_mean, hXk_mean, hXk2_mean, hX_bd, hmom4, hCpop_val, hCcent_val⟩ :=
    uncentered_counterexample_moments
  let Z_seq : ℕ → Unit → Ω → Unit := fun _ _ _ ↦ ()
  let Z : Unit → Ω → Unit := fun _ _ ↦ ()
  let e1 : HSOp ℝ ℝ := hsOuter (1 : ℝ) (1 : ℝ)
  have he1_norm : ‖e1‖ = 1 := by dsimp only [e1]; rw [norm_hsOuter, norm_one, mul_one]
  let E1 : TraceClassOp (HSOp ℝ ℝ) := tcOuter e1 e1
  have hE1_op_norm : ‖E1.op‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound E1.op zero_le_one fun T ↦ ?_
      dsimp only [E1]; rw [tcOuter_op_apply, norm_smul,
        Real.norm_eq_abs, he1_norm, mul_one, one_mul]
      exact (abs_real_inner_le_norm e1 T).trans_eq (by rw [he1_norm, one_mul])
    · have happ : ‖E1.op e1‖ = 1 := by
        dsimp only [E1]; rw [tcOuter_op_apply,
          real_inner_self_eq_norm_sq, he1_norm, one_pow, one_smul, he1_norm]
      have hle := E1.op.le_opNorm e1
      rwa [happ, he1_norm, mul_one] at hle
  have hCcent_pos_norm : 0 < ‖(ghcmCenteredPopCov (P ()) (X ()) (X ())).op‖ := by
    rw [hCcent_val, one_smul, hE1_op_norm]; exact zero_lt_one
  have hCpop_pos_norm : 0 < ‖(ghcmPopCov (P ()) (X ()) (X ())).op‖ := by
    rw [hCpop_val, TraceClassOp.op_smul, norm_smul, Real.norm_eq_abs, hE1_op_norm]; norm_num
  have hC_ne : ghcmPopCov (P ()) (X ()) (X ()) ≠ ghcmCenteredPopCov (P ()) (X ()) (X ()) := by
    intro heq
    have h1 := congrArg (fun T : TraceClassOp (HSOp ℝ ℝ) ↦ ‖T.op‖) heq
    rw [hCpop_val, hCcent_val, one_smul, TraceClassOp.op_smul, norm_smul, Real.norm_eq_abs,
      hE1_op_norm] at h1
    norm_num at h1
  let emb1 : Unit ↪ ℕ := ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl⟩
  let b1 : HilbertBasis Unit ℝ ℝ :=
    HilbertBasis.mkOfOrthogonalEqBot
      (v := fun _ : Unit ↦ (1 : ℝ))
      (orthonormal_iff_ite.2 fun ⟨⟩ ⟨⟩ ↦ by simp)
      (by
        rw [Submodule.eq_bot_iff]
        intro x hx
        simpa using (Submodule.mem_orthogonal _ x).1 hx 1 (Submodule.subset_span ⟨(), rfl⟩))
  have hX_lp2 : ∀ u, MemLp (fun ω ↦ X u ω - (0 : ℝ)) 2 (P u) := fun u ↦
    MemLp.of_bound ((hX_m u).aestronglyMeasurable.sub aestronglyMeasurable_const) 2
      (Eventually.of_forall fun ω ↦ by rw [sub_zero, Real.norm_eq_abs]; exact hX_bd u ω)
  have hce_triv : ∀ {f : Ω → ℝ} {c : ℝ}, Integrable f (P ()) → ∫ ω, f ω ∂P () = c →
      (P ())[f | (inferInstance : MeasurableSpace Unit).comap (fun _ : Ω ↦ ())] =ᵐ[P ()]
        fun _ ↦ c := fun {f c} hf hfc ↦ by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq measurable_const.comap_le hf
      (fun _ _ _ ↦ (integrable_const c).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _; rcases hs with ⟨B, _, rfl⟩
    by_cases hB : () ∈ B
    · have hu : ((fun _ : Ω ↦ ()) ⁻¹' B) = Set.univ := Set.eq_univ_of_forall fun _ ↦ hB
      rw [hu, Measure.restrict_univ, integral_const, probReal_univ, smul_eq_mul, one_mul, hfc]
    · have he : ((fun _ : Ω ↦ ()) ⁻¹' B) = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hB
      simp [he]
  have hXk_int : ∀ k, Integrable (X_seq k ()) (P ()) := fun k ↦
    (((hident_sample k ()).comp measurable_fst).memLp_iff.2
      (by simpa only [Function.comp_def, sub_zero] using hX_lp2 ())).integrable one_le_two
  have hXk2_int : ∀ k, Integrable (fun ω ↦ ‖X_seq k () ω‖ ^ 2) (P ()) := fun k ↦ by
    have hlp : MemLp (X_seq k ()) ((2 : ℕ) : ℝ≥0∞) (P ()) := by
      rw [show ((2 : ℕ) : ℝ≥0∞) = 2 by norm_num]
      exact ((hident_sample k ()).comp measurable_fst).memLp_iff.2
        (by simpa only [Function.comp_def, sub_zero] using hX_lp2 ())
    exact hlp.integrable_norm_pow two_ne_zero
  have hpow3 : ∀ r : ℝ, 0 ≤ r → r ^ (2 + (1 : ℝ)) = r ^ 3 := fun r _ ↦ by
    rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmom3_pt : ∀ u ω, ‖X u ω - 0‖ ^ (2 + (1 : ℝ)) * ‖X u ω - 0‖ ^ (2 + (1 : ℝ)) ≤ 100 :=
    fun u ω ↦ by
      rw [sub_zero, hpow3 _ (norm_nonneg _), Real.norm_eq_abs]
      have hp3 : |X u ω| ^ 3 ≤ 8 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hX_bd u ω) 3).trans_eq (by norm_num)
      nlinarith [pow_nonneg (abs_nonneg (X u ω)) 3]
  have hmom3_int : ∀ u, Integrable (fun ω ↦ ‖X u ω - 0‖ ^ (2 + (1 : ℝ)) *
      ‖X u ω - 0‖ ^ (2 + (1 : ℝ))) (P u) := fun u ↦ by
    have hm : Measurable (fun x : ℝ ↦ ‖x - 0‖ ^ (2 + (1 : ℝ)) * ‖x - 0‖ ^ (2 + (1 : ℝ))) :=
      (((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by positivity)).mul
        ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
          fun _ ↦ Or.inr (by positivity))).measurable
    exact Integrable.of_bound (hm.comp (hX_m u)).aestronglyMeasurable 100
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hmom3_pt u ω)
  have hmom3_le : ∀ u, ∫ ω, ‖X u ω - 0‖ ^ (2 + (1 : ℝ)) *
      ‖X u ω - 0‖ ^ (2 + (1 : ℝ)) ∂P u ≤ 100 := fun u ↦
    (integral_mono (hmom3_int u) (integrable_const 100) (hmom3_pt u)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have htail_zero : Tendsto (fun K : ℕ ↦ sSup (Set.range fun u : Unit ↦
      ∑' p : {q : Unit × Unit // K ≤ emb1 q.1 + emb1 q.2},
        ∫ ω, ⟪b1 p.1.1, X u ω - 0⟫_ℝ ^ 2 * ⟪b1 p.1.2, X u ω - 0⟫_ℝ ^ 2 ∂P u))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK1
    have hemp : IsEmpty {q : Unit × Unit // K ≤ emb1 q.1 + emb1 q.2} :=
      ⟨fun p ↦ by
        have hp2 := p.2
        change K ≤ 0 + 0 at hp2
        omega⟩
    have h0 : (Set.range fun u : Unit ↦
        ∑' p : {q : Unit × Unit // K ≤ emb1 q.1 + emb1 q.2},
          ∫ ω, ⟪b1 p.1.1, X u ω - 0⟫_ℝ ^ 2 * ⟪b1 p.1.2, X u ω - 0⟫_ℝ ^ 2 ∂P u) = {0} := by
      ext y; simp [tsum_empty]
    rw [h0, csSup_singleton]
  have hzero_prob : ∀ (g : ℕ → Unit → Ω → ℝ), (∀ n u ω, g n u ω = 0) →
      UniformlyConvergesInProb P g (fun _ _ ↦ 0) := fun g hg ↦ by
    rw [prop8_uniform_conv_prob_seq_iff]; intro θ_seq ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp : {ω : Ω | ε ≤ ‖g n (θ_seq n) ω - 0‖} = ∅ := by
      ext ω; simp [hg, not_le.2 hε]
    rw [hemp, measureReal_empty]
  have ⟨hop_thm4, hcov_thm4, _, _⟩ := thm4_sample_split_ghcm_power
    (X := X) (Y := X) (Z := Z) (X_seq := X_seq) (Y_seq := X_seq) (Z_seq := Z_seq)
    (f_P := fun _ _ ↦ (0 : ℝ)) (g_P := fun _ _ ↦ (0 : ℝ))
    (u_P := fun _ _ ↦ (2 : ℝ)) (v_P := fun _ _ ↦ (2 : ℝ))
    (f_hat := fun _ _ _ _ ↦ (0 : ℝ)) (g_hat := fun _ _ _ _ ↦ (0 : ℝ))
    (A_aux := fun _ _ ↦ ())
    P emb1 b1 emb1 b1
    hX_m hX_m (fun _ ↦ measurable_const)
    hXk_m hXk_m (fun _ _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    hindep_sample hident_sample
    (fun u ↦ indepFun_const_right (fun ω (k : ℕ) ↦ (X_seq k u ω, X_seq k u ω, Z_seq k u ω)) ())
    hX_lp2 hX_lp2
    (fun k ⟨⟩ ↦ by simpa only [sub_zero, ← Pi.zero_def] using hce_triv (hXk_int k) (hXk_mean k))
    (fun k ⟨⟩ ↦ by simpa only [sub_zero, ← Pi.zero_def] using hce_triv (hXk_int k) (hXk_mean k))
    (fun k ⟨⟩ ↦ by simpa only [sub_zero] using hce_triv (hXk2_int k) (hXk2_mean k))
    (fun k ⟨⟩ ↦ by simpa only [sub_zero] using hce_triv (hXk2_int k) (hXk2_mean k))
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ stronglyMeasurable_const)
    (hzero_prob _ fun _ _ _ ↦ by simp [ghcmMSPE])
    (hzero_prob _ fun _ _ _ ↦ by simp [ghcmWeightedMSPE])
    (hzero_prob _ fun _ _ _ ↦ by simp [ghcmWeightedMSPE])
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 100) zero_lt_one
    (fun _ ↦ by simpa only [sub_zero] using hmom4)
    hmom3_int hmom3_le htail_zero
    (fun ⟨⟩ ↦ by simp only [sub_zero]; rw [hCcent_val, one_smul, hE1_op_norm])
  simp only [sub_zero] at hop_thm4 hcov_thm4
  have hnot_cov_pop : ¬ UniformlyConvergesInProb P
      (fun n u ω ↦ ghcmEmpCov (fun i : Fin n ↦ X_seq i u ω) (fun i : Fin n ↦ X_seq i u ω))
      (fun u _ ↦ ghcmPopCov (P u) (X u) (X u)) := by
    intro hbad
    rw [prop8_uniform_conv_prob_seq_iff] at hcov_thm4 hbad
    have hsum := (hcov_thm4 (fun _ ↦ ()) 1 zero_lt_one).add (hbad (fun _ ↦ ()) 1 zero_lt_one)
    rw [add_zero] at hsum
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hsum) (1 / 2) (by positivity)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
      at hn
    have hcover : (Set.univ : Set Ω) ⊆
        {ω | (1 : ℝ) ≤ ‖ghcmEmpCov (fun i : Fin n ↦ X_seq i () ω) (fun i : Fin n ↦ X_seq i () ω) -
            ghcmCenteredPopCov (P ()) (X ()) (X ())‖} ∪
        {ω | (1 : ℝ) ≤ ‖ghcmEmpCov (fun i : Fin n ↦ X_seq i () ω) (fun i : Fin n ↦ X_seq i () ω) -
            ghcmPopCov (P ()) (X ()) (X ())‖} := fun ω _ ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra hnot; push Not at hnot
      let hatC := ghcmEmpCov (fun i : Fin n ↦ X_seq i () ω) (fun i : Fin n ↦ X_seq i () ω)
      have hdiff_norm : ‖ghcmPopCov (P ()) (X ()) (X ()) -
          ghcmCenteredPopCov (P ()) (X ()) (X ())‖ = 4 := by
        rw [hCpop_val, hCcent_val, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hE1_tr : ‖E1‖ = 1 := by dsimp only [E1]; rw [norm_tcOuter, he1_norm, mul_one]
        rw [hE1_tr]; norm_num
      have htri : ‖ghcmPopCov (P ()) (X ()) (X ()) - ghcmCenteredPopCov (P ()) (X ()) (X ())‖ ≤
          ‖hatC - ghcmCenteredPopCov (P ()) (X ()) (X ())‖ +
            ‖hatC - ghcmPopCov (P ()) (X ()) (X ())‖ := by
        rw [add_group_sub_triangle_id (G := TraceClassOp (HSOp ℝ ℝ))
          (ghcmPopCov (P ()) (X ()) (X ())) (ghcmCenteredPopCov (P ()) (X ()) (X ())) hatC]
        exact norm_sub_le _ _
      linarith
    have h1_le : (1 : ℝ) ≤
        (P ()).real {ω | (1 : ℝ) ≤
          ‖ghcmEmpCov (fun i : Fin n ↦ X_seq i () ω) (fun i : Fin n ↦ X_seq i () ω) -
            ghcmCenteredPopCov (P ()) (X ()) (X ())‖} +
        (P ()).real {ω | (1 : ℝ) ≤
          ‖ghcmEmpCov (fun i : Fin n ↦ X_seq i () ω) (fun i : Fin n ↦ X_seq i () ω) -
            ghcmPopCov (P ()) (X ()) (X ())‖} := by
      calc (1 : ℝ) = (P ()).real Set.univ := probReal_univ.symm
        _ ≤ _ := (measureReal_mono hcover).trans (measureReal_union_le _ _)
    linarith
  have hnot_dist_pop : ¬ Tendsto (fun n : ℕ ↦ MeasureTheory.boundedLipDist
      ((P ()).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
        (ghcmResidualOuter (fun j : Fin n ↦ X_seq j () ω) (fun j : Fin n ↦ X_seq j () ω) i -
          ghcmExpCondCov (P ()) (X ()) (X ()))))
      (hilbertGaussian 0 (ghcmPopCov (P ()) (X ()) (X ())).op)) atTop (𝓝 0) := by
    intro hbad_dist
    have hop1 : Tendsto (fun n : ℕ ↦ MeasureTheory.boundedLipDist
        ((P ()).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
          (ghcmResidualOuter (fun j : Fin n ↦ X_seq j () ω) (fun j : Fin n ↦ X_seq j () ω) i -
            ghcmExpCondCov (P ()) (X ()) (X ()))))
        (hilbertGaussian 0 (ghcmCenteredPopCov (P ()) (X ()) (X ())).op)) atTop (𝓝 0) := by
      have hsing : ∀ n : ℕ, (Set.range fun u : Unit ↦ MeasureTheory.boundedLipDist
          ((P u).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
            (ghcmResidualOuter (fun j : Fin n ↦ X_seq j u ω) (fun j : Fin n ↦ X_seq j u ω) i -
              ghcmExpCondCov (P u) (X u) (X u))))
          (hilbertGaussian 0 (ghcmCenteredPopCov (P u) (X u) (X u)).op)) =
          {MeasureTheory.boundedLipDist
            ((P ()).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
              (ghcmResidualOuter (fun j : Fin n ↦ X_seq j () ω) (fun j : Fin n ↦ X_seq j () ω) i -
                ghcmExpCondCov (P ()) (X ()) (X ()))))
            (hilbertGaussian 0 (ghcmCenteredPopCov (P ()) (X ()) (X ())).op)} := by
        intro n; ext y; constructor
        · rintro ⟨⟨⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨(), rfl⟩
      simpa only [hsing, csSup_singleton] using hop_thm4
    let μ_seq : ℕ → ProbabilityMeasure (HSOp ℝ ℝ) := fun n ↦
      ⟨(P ()).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
        (ghcmResidualOuter (fun j : Fin n ↦ X_seq j () ω) (fun j : Fin n ↦ X_seq j () ω) i -
          ghcmExpCondCov (P ()) (X ()) (X ()))),
        isProbabilityMeasure_map_any _ _⟩
    let ν_cent : ProbabilityMeasure (HSOp ℝ ℝ) :=
      ⟨hilbertGaussian 0 (ghcmCenteredPopCov (P ()) (X ()) (X ())).op, inferInstance⟩
    let ν_pop : ProbabilityMeasure (HSOp ℝ ℝ) :=
      ⟨hilbertGaussian 0 (ghcmPopCov (P ()) (X ()) (X ())).op, inferInstance⟩
    have ht1 : Tendsto μ_seq atTop (𝓝 ν_cent) :=
      MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.2 hop1
    have ht2 : Tendsto μ_seq atTop (𝓝 ν_pop) :=
      MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.2 hbad_dist
    have hν_eq : hilbertGaussian 0 (ghcmCenteredPopCov (P ()) (X ()) (X ())).op =
        hilbertGaussian 0 (ghcmPopCov (P ()) (X ()) (X ())).op := by
      simpa only [ν_cent, ν_pop, ProbabilityMeasure.coe_mk] using
        congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht1 ht2)
    have hE1_pos : E1.op.IsPositive := isPositive_tcOuter_self e1
    have hCc_pos : (ghcmCenteredPopCov (P ()) (X ()) (X ())).op.IsPositive := by
      rw [hCcent_val, one_smul]; exact hE1_pos
    have hCp_pos : (ghcmPopCov (P ()) (X ()) (X ())).op.IsPositive := by
      rw [hCpop_val, TraceClassOp.op_smul, ContinuousLinearMap.isPositive_iff]
      refine ⟨fun S T ↦ ?_, fun S ↦ ?_⟩
      · change ⟪((5 : ℝ) • E1.op) S, T⟫_ℝ = ⟪S, ((5 : ℝ) • E1.op) T⟫_ℝ
        simp only [smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        congr 1; exact hE1_pos.isSymmetric S T
      · change 0 ≤ ⟪((5 : ℝ) • E1.op) S, S⟫_ℝ
        simp only [smul_apply, inner_smul_left, RCLike.conj_to_real]
        exact mul_nonneg (by norm_num) (hE1_pos.inner_nonneg_left S)
    have hcov_eq := congrArg ProbabilityTheory.centeredCovarianceOperator hν_eq
    rw [centeredCovarianceOperator_hilbertGaussian 0 hCc_pos
        (ghcmCenteredPopCov (P ()) (X ()) (X ())).mem_traceClass,
      centeredCovarianceOperator_hilbertGaussian 0 hCp_pos
        (ghcmPopCov (P ()) (X ()) (X ())).mem_traceClass] at hcov_eq
    exact hC_ne (TraceClassOp.ext_op hcov_eq.symm)
  exact ⟨Ω, mΩ, P, hP_prob, X_seq, X_seq, Z_seq, X, X, Z, hindep_sample, hident_sample,
    hX_mean, hX_mean, hCcent_pos_norm, hCpop_pos_norm, hC_ne, hnot_cov_pop, hnot_dist_pop⟩


end UncenteredCounterexample

end Papers.arxiv_2101_07108
