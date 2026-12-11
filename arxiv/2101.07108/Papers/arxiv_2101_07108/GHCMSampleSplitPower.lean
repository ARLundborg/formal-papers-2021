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

public import Papers.arxiv_2101_07108.GHCMUniformLevel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric

/-!
# Sample-Split GHCM Power and Uncentered Covariance Counterexample (§4.2, §C.3: Theorem 4)

Formalization of **Theorem 4 (`thm: consistency of test`, `article.tex:812–828, 3250–3316`)**
for the sample-split GHCM test constructed from independent auxiliary regression data $A_\theta$,
establishing uniform asymptotic normality and trace-norm empirical covariance consistency with the
centered population covariance operator $\mathscr{C}_\theta^{\mathrm{cent}} =
\mathrm{Cov}_\theta(\varepsilon_\theta \otimes \xi_\theta)$, uniform null size control (Part (i)),
uniform local power $\ge \beta$ against $c / \sqrt{n}$ alternatives (Part (ii)), and the
machine-checked counterexample `thm4_uncentered_cov_counterexample` refuting the literal uncentered
$\mathscr{C}_P$ formula under non-null distributions ($\mathscr{K}_P \neq 0$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Sample-Split Conditioning on $(Z^{(n)}, A)$ (`article.tex:3252–3270`) -/

section SampleSplitConditioning

private lemma sum_fin_const_smul_power {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (n : ℕ) (x : M) : (∑ _i : Fin n, x) = (n : ℝ) • x := by
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma setIntegral_eq_of_forall_fin_cylinder_ZA {Ω Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z₀] {P : Measure Ω} :
    ∀ {n : ℕ} {f g : Ω → ℝ} (_hf : Integrable f P) (_hg : Integrable g P)
      (Z_fn : Fin n → Ω → Z₀) (_hZ : ∀ k, Measurable (Z_fn k)),
      (∀ E : Fin n → Set Z₀, (∀ k, MeasurableSet (E k)) →
        ∫ ω in (⋂ k : Fin n, Z_fn k ⁻¹' E k), f ω ∂P =
          ∫ ω in (⋂ k : Fin n, Z_fn k ⁻¹' E k), g ω ∂P) →
      ∀ S : Set (Fin n → Z₀), MeasurableSet S →
        ∫ ω in (fun ω k ↦ Z_fn k ω) ⁻¹' S, f ω ∂P =
          ∫ ω in (fun ω k ↦ Z_fn k ω) ⁻¹' S, g ω ∂P
  | 0, _, _, _, _, Z_fn, _, hrect, S, _ => by
      let z₀ : Fin 0 → Z₀ := Fin.elim0
      by_cases hz₀ : z₀ ∈ S
      · have hpre : (fun ω (k : Fin 0) ↦ Z_fn k ω) ⁻¹' S = Set.univ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; convert hz₀
        have hi : (⋂ k : Fin 0, Z_fn k ⁻¹' Set.univ) = Set.univ := by simp
        rw [hpre, ← hi]; exact hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      · have hpre : (fun ω (k : Fin 0) ↦ Z_fn k ω) ⁻¹' S = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hmem; apply hz₀; convert hmem
        simp [hpre]
  | n + 1, f, g, hf, hg, Z_fn, hZ, hrect, S, hS => by
      let e : (Fin (n + 1) → Z₀) ≃ᵐ Z₀ × (Fin n → Z₀) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z₀) 0
      let Ψ : Ω → Z₀ × (Fin n → Z₀) := fun ω ↦ (Z_fn 0 ω, fun j : Fin n ↦ Z_fn j.succ ω)
      have hΨ : Measurable Ψ := (hZ 0).prodMk (Measurable.of_eval fun j : Fin n ↦ hZ j.succ)
      have hpre_e : (fun ω k ↦ Z_fn k ω) ⁻¹' S = Ψ ⁻¹' (e.symm ⁻¹' S) := by
        ext ω; simp only [Set.mem_preimage]
        have he : e.symm (Ψ ω) = fun k ↦ Z_fn k ω := by
          apply e.injective; rw [e.apply_symm_apply]; rfl
        rw [he]
      rw [hpre_e]
      refine MeasurableSpace.induction_on_inter
        (C := fun U _ ↦ ∫ ω in Ψ ⁻¹' U, f ω ∂P = ∫ ω in Ψ ⁻¹' U, g ω ∂P)
        generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ (e.symm ⁻¹' S)
        (e.symm.measurable hS)
      · rintro _ ⟨E₀, hE₀, T, hT, rfl⟩
        have hA₀ : MeasurableSet (Z_fn 0 ⁻¹' E₀) := hZ 0 hE₀
        have hrw_ind : ∀ (B : Set Ω) (_ : MeasurableSet B) (h : Ω → ℝ),
            ∫ ω in (Z_fn 0 ⁻¹' E₀) ∩ B, h ω ∂P = ∫ ω in B, (Z_fn 0 ⁻¹' E₀).indicator h ω ∂P :=
          fun B _ h ↦ by rw [← Measure.restrict_restrict hA₀, integral_indicator hA₀]
        have hT_m : MeasurableSet ((fun ω (j : Fin n) ↦ Z_fn j.succ ω) ⁻¹' T) :=
          (Measurable.of_eval fun j : Fin n ↦ hZ j.succ) hT
        have hpre_rect : Ψ ⁻¹' (E₀ ×ˢ T) =
            (Z_fn 0 ⁻¹' E₀) ∩ ((fun ω (j : Fin n) ↦ Z_fn j.succ ω) ⁻¹' T) := rfl
        rw [hpre_rect, hrw_ind _ hT_m f, hrw_ind _ hT_m g]
        refine setIntegral_eq_of_forall_fin_cylinder_ZA (hf.indicator hA₀) (hg.indicator hA₀)
          (fun j : Fin n ↦ Z_fn j.succ) (fun j ↦ hZ j.succ) (fun E' hE' ↦ ?_) T hT
        have hi_m : MeasurableSet (⋂ j : Fin n, Z_fn j.succ ⁻¹' E' j) :=
          MeasurableSet.iInter fun j ↦ hZ j.succ (hE' j)
        rw [← hrw_ind _ hi_m f, ← hrw_ind _ hi_m g]
        have hinter_eq : (Z_fn 0 ⁻¹' E₀) ∩ (⋂ j : Fin n, Z_fn j.succ ⁻¹' E' j) =
            ⋂ k : Fin (n + 1), Z_fn k ⁻¹' Fin.cases E₀ E' k := by
          ext ω; simp [Fin.forall_fin_succ]
        rw [hinter_eq]
        exact hrect (Fin.cases E₀ E') (fun k ↦ Fin.cases hE₀ hE' k)
      · intro U hU ih
        have hU_m : MeasurableSet (Ψ ⁻¹' U) := hΨ hU
        have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
          have hi : (⋂ k : Fin (n + 1), Z_fn k ⁻¹' Set.univ) = Set.univ := by simp
          simpa only [hi, Measure.restrict_univ] using
            hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
        have hc1 := integral_add_compl hU_m hf
        have hc2 := integral_add_compl hU_m hg
        change ∫ ω in (Ψ ⁻¹' U)ᶜ, f ω ∂P = ∫ ω in (Ψ ⁻¹' U)ᶜ, g ω ∂P
        linarith
      · intro U hdisj hU ih
        rw [Set.preimage_iUnion,
          integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
            hf.integrableOn,
          integral_iUnion (fun i ↦ hΨ (hU i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ)
            hg.integrableOn]
        exact tsum_congr ih

private lemma setIntegral_eq_given_ZA_of_cylinder {Ω Z₀ A₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z₀] [MeasurableSpace A₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (Z_fn : Fin n → Ω → Z₀) (hZ : ∀ k, Measurable (Z_fn k))
    (A_aux : Ω → A₀) (hA : Measurable A_aux)
    (hindep_f : ∀ S : Set (Fin n → Z₀), MeasurableSet S →
      IndepFun (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator f) A_aux P)
    (hindep_g : ∀ S : Set (Fin n → Z₀), MeasurableSet S →
      IndepFun (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator g) A_aux P)
    (hrect : ∀ E : Fin n → Set Z₀, (∀ k, MeasurableSet (E k)) →
      ∫ ω in (⋂ k : Fin n, Z_fn k ⁻¹' E k), f ω ∂P =
        ∫ ω in (⋂ k : Fin n, Z_fn k ⁻¹' E k), g ω ∂P) :
    ∀ U : Set ((Fin n → Z₀) × A₀), MeasurableSet U →
      ∫ ω in (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω)) ⁻¹' U, f ω ∂P =
        ∫ ω in (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω)) ⁻¹' U, g ω ∂P := by
  let Ψ : Ω → (Fin n → Z₀) × A₀ := fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω)
  have hZvec : Measurable (fun ω (k : Fin n) ↦ Z_fn k ω) := Measurable.of_eval hZ
  have hΨ : Measurable Ψ := hZvec.prodMk hA
  intro U hU
  refine MeasurableSpace.induction_on_inter
    (C := fun V _ ↦ ∫ ω in Ψ ⁻¹' V, f ω ∂P = ∫ ω in Ψ ⁻¹' V, g ω ∂P)
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ U hU
  · rintro _ ⟨S, hS, B, hB, rfl⟩
    have hS_m : MeasurableSet ((fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S) := hZvec hS
    have hB_m : MeasurableSet (A_aux ⁻¹' B) := hA hB
    have hB_int : Integrable ((A_aux ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hB_m
    have hpre_eq : Ψ ⁻¹' (S ×ˢ B) = ((fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S) ∩ (A_aux ⁻¹' B) := rfl
    have hfac : ∀ (h : Ω → ℝ) (hh : Integrable h P)
        (hind : IndepFun (((fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S).indicator h) A_aux P),
        ∫ ω in Ψ ⁻¹' (S ×ˢ B), h ω ∂P =
          (∫ ω in (fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S, h ω ∂P) *
            ∫ ω, (A_aux ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun h hh hind ↦ by
      rw [hpre_eq, ← integral_indicator (hS_m.inter hB_m)]
      have hprod : ((((fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S) ∩ (A_aux ⁻¹' B)).indicator h) =
          fun ω ↦ (((fun ω' (k : Fin n) ↦ Z_fn k ω') ⁻¹' S).indicator h ω) *
            ((A_aux ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω
        by_cases hs : (fun k : Fin n ↦ Z_fn k ω) ∈ S <;> by_cases hb : A_aux ω ∈ B <;>
          simp [Set.mem_preimage, hs, hb]
      rw [hprod]
      have hind_ind : IndepFun (((fun ω (k : Fin n) ↦ Z_fn k ω) ⁻¹' S).indicator h)
          ((A_aux ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P := by
        have hr : ((A_aux ⁻¹' B).indicator fun _ : Ω ↦ (1 : ℝ)) =
            (B.indicator fun _ : A₀ ↦ (1 : ℝ)) ∘ A_aux := by
          ext ω; by_cases hb : A_aux ω ∈ B <;> simp [Set.mem_preimage, hb]
        rw [hr]; exact hind.comp measurable_id (measurable_const.indicator hB)
      simpa only [ContinuousLinearMap.mul_apply', integral_indicator hS_m] using
        hind_ind.integral_bilin (hh.indicator hS_m) hB_int (ContinuousLinearMap.mul ℝ ℝ)
    rw [hfac f hf (hindep_f S hS), hfac g hg (hindep_g S hS)]
    congr 1
    exact setIntegral_eq_of_forall_fin_cylinder_ZA hf hg Z_fn hZ hrect S hS
  · intro V hV ih
    have hV_m : MeasurableSet (Ψ ⁻¹' V) := hΨ hV
    have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
      have hi : (⋂ k : Fin n, Z_fn k ⁻¹' Set.univ) = Set.univ := by simp
      simpa only [hi, Measure.restrict_univ] using
        hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
    have hc1 := integral_add_compl hV_m hf
    have hc2 := integral_add_compl hV_m hg
    change ∫ ω in (Ψ ⁻¹' V)ᶜ, f ω ∂P = ∫ ω in (Ψ ⁻¹' V)ᶜ, g ω ∂P
    linarith
  · intro V hdisj hV ih
    rw [Set.preimage_iUnion,
      integral_iUnion (fun i ↦ hΨ (hV i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ) hf.integrableOn,
      integral_iUnion (fun i ↦ hΨ (hV i)) (hdisj.mono fun _ _ h ↦ h.preimage Ψ) hg.integrableOn]
    exact tsum_congr ih

private lemma condExp_norm_sq_given_sample_ZA {Ω Z₀ A₀ H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀] [MeasurableSpace A₀]
    [NormedAddCommGroup H_Y] [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_seq : ℕ → Ω → H_Y} {Z_seq : ℕ → Ω → Z₀} {A_aux : Ω → A₀}
    {g_P : Z₀ → H_Y} {v_P : Z₀ → ℝ}
    (hY : ∀ k, Measurable (Y_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hA : Measurable A_aux) (hgP : Measurable g_P) (hvP : Measurable v_P)
    (hindep_YZ : iIndepFun (fun k ω ↦ (Y_seq k ω, Z_seq k ω)) P)
    (hindep_aux : IndepFun (fun ω (k : ℕ) ↦ (Y_seq k ω, Z_seq k ω)) A_aux P)
    (hξ_lp2 : ∀ k, MemLp (fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) 2 P)
    (hv_ce : ∀ k, P[(fun ω ↦ ‖Y_seq k ω - g_P (Z_seq k ω)‖ ^ 2) | mZ.comap (Z_seq k)] =ᵐ[P]
      fun ω ↦ v_P (Z_seq k ω))
    (n : ℕ) (i : Fin n) :
    P[(fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2) |
        MeasurableSpace.comap (fun ω ↦ (fun k : Fin n ↦ Z_seq k ω, A_aux ω)) inferInstance] =ᵐ[P]
      fun ω ↦ v_P (Z_seq i ω) := by
  let Z_fn : Fin n → Ω → Z₀ := fun k ω ↦ Z_seq k ω
  have hZ_fn : ∀ k, Measurable (Z_fn k) := fun k ↦ hZ k
  have hmF : MeasurableSpace.comap (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω))
      inferInstance ≤ m₀ :=
    ((Measurable.of_eval hZ_fn).prodMk hA).comap_le
  have hξ2_int : Integrable (fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2) P :=
    (hξ_lp2 i).integrable_norm_pow (by norm_num)
  have hv_int : Integrable (fun ω ↦ v_P (Z_seq i ω)) P :=
    (integrable_condExp (μ := P) (m := mZ.comap (Z_seq i))
      (f := fun ω ↦ ‖Y_seq i ω - g_P (Z_seq i ω)‖ ^ 2)).congr (hv_ce i)
  have hv_sm :
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω)) inferInstance]
        (fun ω ↦ v_P (Z_seq i ω)) := by
    have hpi : Measurable (fun f : Fin n → Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun p : (Fin n → Z₀) × A₀ ↦ v_P (p.1 i)) :=
      hvP.comp (hpi.comp measurable_fst)
    exact (h1.comp (comap_measurable
      (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω)))).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmF hξ2_int (fun _ _ _ ↦ hv_int.integrableOn)
    ?_ hv_sm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨U, hU, rfl⟩
  have hind_mk : ∀ (γ : H_Y × Z₀ → ℝ) (_ : Measurable γ) (S : Set (Fin n → Z₀))
      (_ : MeasurableSet S),
      IndepFun (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator
        (fun ω ↦ γ (Y_seq i ω, Z_seq i ω))) A_aux P := fun γ hγ S hS ↦ by
    let φ_S : (ℕ → H_Y × Z₀) → ℝ :=
      {seq | (fun k : Fin n ↦ (seq k).2) ∈ S}.indicator (fun seq ↦ γ (seq i))
    have hφ_m : Measurable φ_S := by
      have hsZ : MeasurableSet {seq : ℕ → H_Y × Z₀ | (fun k : Fin n ↦ (seq k).2) ∈ S} :=
        (Measurable.of_eval fun k : Fin n ↦
          measurable_snd.comp (measurable_pi_apply (k : ℕ))) hS
      have hpi_i : Measurable (fun seq : ℕ → H_Y × Z₀ ↦ seq i) := measurable_pi_apply (i : ℕ)
      exact (hγ.comp hpi_i).indicator hsZ
    have heq : (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator (fun ω ↦ γ (Y_seq i ω, Z_seq i ω))) =
        φ_S ∘ (fun ω (k : ℕ) ↦ (Y_seq k ω, Z_seq k ω)) := by
      ext ω; dsimp only [φ_S, Function.comp_apply, Z_fn]
      by_cases hm : (fun k : Fin n ↦ Z_seq k ω) ∈ S <;> simp [Set.mem_preimage, hm]
    rw [heq]; exact hindep_aux.comp hφ_m measurable_id
  refine setIntegral_eq_given_ZA_of_cylinder hv_int hξ2_int Z_fn hZ_fn A_aux hA
    (hind_mk (fun p ↦ v_P p.2) (hvP.comp measurable_snd))
    (hind_mk (fun p ↦ ‖p.1 - g_P p.2‖ ^ 2)
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        (measurable_fst.sub (hgP.comp measurable_snd))))
    (fun E hE ↦ ?_) U hU
  let S₁ : Finset ℕ := {i.1}
  let S₂ : Finset ℕ := (Finset.range n).erase i.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
  have hind_split := hindep_YZ.indepFun_finset S₁ S₂ hdisj (fun k ↦ (hY k).prodMk (hZ k))
  let χ_rest : Ω → ℝ := fun ω ↦
    ∏ k ∈ Finset.univ.erase i, (Z_fn k ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hχ_eq : χ_rest = (fun w : (b : S₂) → H_Y × Z₀ ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2 else 1) ∘
      (fun ω (b : S₂) ↦ (Y_seq b.1 ω, Z_seq b.1 ω)) := by
    ext ω; dsimp only [χ_rest, Function.comp_apply, Z_fn]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_S₂ : k.1 ∈ S₂ := Finset.mem_erase.2
      ⟨fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h), Finset.mem_range.2 k.2⟩
    simp only [hk_S₂, ↓reduceDIte]
    by_cases hm : Z_seq k ω ∈ E k <;> simp [Set.mem_preimage, hm]
  have hχ_map_m : Measurable (fun w : (b : S₂) → H_Y × Z₀ ↦
      ∏ k ∈ Finset.univ.erase i,
        if hk : k.1 ∈ S₂ then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2
        else (1 : ℝ)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    by_cases hk : k.1 ∈ S₂
    · simp only [hk, ↓reduceDIte]
      have hp : Measurable (fun w : (b : S₂) → H_Y × Z₀ ↦ w ⟨k.1, hk⟩) :=
        measurable_pi_apply (⟨k.1, hk⟩ : S₂)
      exact (measurable_const.indicator (hE k)).comp (measurable_snd.comp hp)
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hχ_int : Integrable χ_rest P :=
    Integrable.of_bound
      (hχ_eq ▸ (hχ_map_m.comp
        (Measurable.of_eval fun b : S₂ ↦ (hY b.1).prodMk (hZ b.1))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [χ_rest]
        by_cases hall : ∀ k ∈ Finset.univ.erase i, Z_fn k ω ∈ E k
        · rw [Finset.prod_eq_one fun k hk ↦
            Set.indicator_of_mem (s := Z_fn k ⁻¹' E k) (hall k hk) _, abs_one]
        · push Not at hall; obtain ⟨k, hk, hnk⟩ := hall
          rw [Finset.prod_eq_zero hk (Set.indicator_of_notMem (s := Z_fn k ⁻¹' E k) hnk _),
            abs_zero]
          exact zero_le_one)
  have hfactor : ∀ (γ : H_Y × Z₀ → ℝ), Measurable γ →
      Integrable (fun ω ↦ γ (Y_seq i ω, Z_seq i ω)) P →
      ∫ ω in (⋂ k : Fin n, Z_fn k ⁻¹' E k), γ (Y_seq i ω, Z_seq i ω) ∂P =
        (∫ ω in Z_fn i ⁻¹' E i, γ (Y_seq i ω, Z_seq i ω) ∂P) * ∫ ω, χ_rest ω ∂P := by
    intro γ hγ hγ_i
    have hi_m : MeasurableSet (⋂ k : Fin n, Z_fn k ⁻¹' E k) :=
      MeasurableSet.iInter fun k ↦ hZ_fn k (hE k)
    rw [← integral_indicator hi_m]
    have hind_prod : ((⋂ k : Fin n, Z_fn k ⁻¹' E k).indicator
          fun ω ↦ γ (Y_seq i ω, Z_seq i ω)) =
        fun ω ↦ ((Z_fn i ⁻¹' E i).indicator (fun ω' ↦ γ (Y_seq i ω', Z_seq i ω')) ω) *
          χ_rest ω := by
      ext ω
      by_cases hall : ∀ k : Fin n, Z_fn k ω ∈ E k
      · have hmem : ω ∈ ⋂ k : Fin n, Z_fn k ⁻¹' E k := Set.mem_iInter.2 hall
        have hχ1 : χ_rest ω = 1 := Finset.prod_eq_one fun k _ ↦
          Set.indicator_of_mem (s := Z_fn k ⁻¹' E k) (hall k) _
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (s := Z_fn i ⁻¹' E i) (hall i),
          hχ1, mul_one]
      · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
        rw [Set.indicator_of_notMem (s := ⋂ k : Fin n, Z_fn k ⁻¹' E k)
          (fun h ↦ hk₀ (Set.mem_iInter.1 h k₀))]
        by_cases hki : k₀ = i
        · subst hki; rw [Set.indicator_of_notMem (s := Z_fn k₀ ⁻¹' E k₀) hk₀, zero_mul]
        · have hχ0 : χ_rest ω = 0 := Finset.prod_eq_zero
            (Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩)
            (Set.indicator_of_notMem (s := Z_fn k₀ ⁻¹' E k₀) hk₀ _)
          rw [hχ0, mul_zero]
    rw [hind_prod]
    have hind_γχ : IndepFun
        (fun ω ↦ (Z_fn i ⁻¹' E i).indicator (fun ω' ↦ γ (Y_seq i ω', Z_seq i ω')) ω)
        χ_rest P := by
      have hl_eq : (fun ω ↦ (Z_fn i ⁻¹' E i).indicator (fun ω' ↦ γ (Y_seq i ω', Z_seq i ω')) ω) =
          (fun u : (a : S₁) → H_Y × Z₀ ↦
            let p := u ⟨i.1, Finset.mem_singleton_self i.1⟩
            (E i).indicator (fun _ ↦ (1 : ℝ)) p.2 * γ p) ∘
          (fun ω (a : S₁) ↦ (Y_seq a.1 ω, Z_seq a.1 ω)) := by
        ext ω; dsimp only [Function.comp_apply, Z_fn]
        by_cases hm : Z_seq i ω ∈ E i <;> simp [Set.mem_preimage, hm]
      rw [hl_eq, hχ_eq]
      refine hind_split.comp ?_ hχ_map_m
      have hp : Measurable (fun u : (a : S₁) → H_Y × Z₀ ↦
          u ⟨i.1, Finset.mem_singleton_self i.1⟩) :=
        measurable_pi_apply (⟨i.1, Finset.mem_singleton_self i.1⟩ : S₁)
      exact ((measurable_const.indicator (hE i)).comp (measurable_snd.comp hp)).mul (hγ.comp hp)
    simpa only [ContinuousLinearMap.mul_apply', integral_indicator (hZ_fn i (hE i))] using
      hind_γχ.integral_bilin (hγ_i.indicator (hZ_fn i (hE i))) hχ_int
        (ContinuousLinearMap.mul ℝ ℝ)
  rw [hfactor (fun p ↦ v_P p.2) (hvP.comp measurable_snd) hv_int,
    hfactor (fun p ↦ ‖p.1 - g_P p.2‖ ^ 2)
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        (measurable_fst.sub (hgP.comp measurable_snd)))
      hξ2_int]
  congr 1
  rw [← setIntegral_condExp (hZ_fn i).comap_le hξ2_int ⟨E i, hE i, rfl⟩]
  exact setIntegral_congr_ae (hZ_fn i (hE i)) ((hv_ce i).symm.mono fun ω hω _ ↦ hω)

private lemma condExp_inner_ne_given_sample_ZA {Ω Z₀ A₀ H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀] [MeasurableSpace A₀]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_seq : ℕ → Ω → H_Y} {Z_seq : ℕ → Ω → Z₀} {A_aux : Ω → A₀} {g_P : Z₀ → H_Y}
    (hY : ∀ k, Measurable (Y_seq k)) (hZ : ∀ k, Measurable (Z_seq k))
    (hA : Measurable A_aux) (hgP : Measurable g_P)
    (hindep_YZ : iIndepFun (fun k ω ↦ (Y_seq k ω, Z_seq k ω)) P)
    (hindep_aux : IndepFun (fun ω (k : ℕ) ↦ (Y_seq k ω, Z_seq k ω)) A_aux P)
    (hξ_lp2 : ∀ k, MemLp (fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) 2 P)
    (hξ_ce : ∀ k, P[(fun ω ↦ Y_seq k ω - g_P (Z_seq k ω)) | mZ.comap (Z_seq k)] =ᵐ[P] 0)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P[(fun ω ↦ ⟪Y_seq i ω - g_P (Z_seq i ω), Y_seq j ω - g_P (Z_seq j ω)⟫_ℝ) |
        MeasurableSpace.comap (fun ω ↦ (fun k : Fin n ↦ Z_seq k ω, A_aux ω)) inferInstance] =ᵐ[P]
      0 := by
  let Z_fn : Fin n → Ω → Z₀ := fun k ω ↦ Z_seq k ω
  have hZ_fn : ∀ k, Measurable (Z_fn k) := fun k ↦ hZ k
  have hmF : MeasurableSpace.comap (fun ω ↦ (fun k : Fin n ↦ Z_fn k ω, A_aux ω))
      inferInstance ≤ m₀ :=
    ((Measurable.of_eval hZ_fn).prodMk hA).comap_le
  let ξ_k : ℕ → Ω → H_Y := fun k ω ↦ Y_seq k ω - g_P (Z_seq k ω)
  have hξij_int : Integrable (fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ) P := by
    have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      ((hξ_lp2 i).aestronglyMeasurable.prodMk (hξ_lp2 j).aestronglyMeasurable)
    exact ((hξ_lp2 i).norm.integrable_mul (hξ_lp2 j).norm).mono' hasm
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmF hξij_int
    (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨U, hU, rfl⟩
  have hind_zero : ∀ S : Set (Fin n → Z₀), MeasurableSet S →
      IndepFun (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator (0 : Ω → ℝ)) A_aux P := fun S _ ↦ by
    have h0 : (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator (0 : Ω → ℝ)) = fun _ ↦ 0 := by
      ext ω; simp
    rw [h0]; exact indepFun_const_left (0 : ℝ) A_aux
  have hind_inner : ∀ S : Set (Fin n → Z₀), MeasurableSet S →
      IndepFun (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator (fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ)) A_aux P :=
    fun S hS ↦ by
      let φ_S : (ℕ → H_Y × Z₀) → ℝ :=
        {seq | (fun k : Fin n ↦ (seq k).2) ∈ S}.indicator
          (fun seq ↦ ⟪(seq i).1 - g_P (seq i).2, (seq j).1 - g_P (seq j).2⟫_ℝ)
      have hφ_m : Measurable φ_S := by
        have hsZ : MeasurableSet {seq : ℕ → H_Y × Z₀ | (fun k : Fin n ↦ (seq k).2) ∈ S} :=
          (Measurable.of_eval fun k : Fin n ↦
            measurable_snd.comp (measurable_pi_apply (k : ℕ))) hS
        have hpi : Measurable (fun seq : ℕ → H_Y × Z₀ ↦ seq i) := measurable_pi_apply (i : ℕ)
        have hpj : Measurable (fun seq : ℕ → H_Y × Z₀ ↦ seq j) := measurable_pi_apply (j : ℕ)
        exact ((continuous_inner (𝕜 := ℝ)).measurable.comp
          (((measurable_fst.comp hpi).sub (hgP.comp (measurable_snd.comp hpi))).prodMk
            ((measurable_fst.comp hpj).sub (hgP.comp (measurable_snd.comp hpj))))).indicator hsZ
      have heq : (((fun ω k ↦ Z_fn k ω) ⁻¹' S).indicator (fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ)) =
          φ_S ∘ (fun ω (k : ℕ) ↦ (Y_seq k ω, Z_seq k ω)) := by
        ext ω; dsimp only [φ_S, Function.comp_apply, Z_fn, ξ_k]
        by_cases hm : (fun k : Fin n ↦ Z_seq k ω) ∈ S <;> simp [Set.mem_preimage, hm]
      rw [heq]; exact hindep_aux.comp hφ_m measurable_id
  refine setIntegral_eq_given_ZA_of_cylinder (integrable_zero _ _ _) hξij_int Z_fn hZ_fn A_aux hA
    hind_zero hind_inner (fun E hE ↦ ?_) U hU
  simp only [Pi.zero_apply, integral_zero]
  symm
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  let S₁₂ : Finset ℕ := {i.1, j.1}
  let S_rest : Finset ℕ := ((Finset.range n).erase i.1).erase j.1
  have hdisj_rest : Disjoint S₁₂ S_rest := by
    rw [Finset.disjoint_left]
    intro k hk hkr
    rcases Finset.mem_insert.1 hk with rfl | hkj
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hkr).2).1 rfl
    · rw [Finset.mem_singleton.1 hkj] at hkr; exact (Finset.mem_erase.1 hkr).1 rfl
  have hind_rest := hindep_YZ.indepFun_finset S₁₂ S_rest hdisj_rest
    (fun k ↦ (hY k).prodMk (hZ k))
  let U_i : Ω → H_Y := (Z_fn i ⁻¹' E i).indicator (ξ_k i)
  let U_j : Ω → H_Y := (Z_fn j ⁻¹' E j).indicator (ξ_k j)
  let χ_rest : Ω → ℝ := fun ω ↦
    ∏ k ∈ (Finset.univ.erase i).erase j, (Z_fn k ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hi_m : MeasurableSet (⋂ k : Fin n, Z_fn k ⁻¹' E k) :=
    MeasurableSet.iInter fun k ↦ hZ_fn k (hE k)
  rw [← integral_indicator hi_m]
  have hind_prod : ((⋂ k : Fin n, Z_fn k ⁻¹' E k).indicator fun ω ↦ ⟪ξ_k i ω, ξ_k j ω⟫_ℝ) =
      fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ * χ_rest ω := by
    ext ω
    by_cases hall : ∀ k : Fin n, Z_fn k ω ∈ E k
    · have hmem : ω ∈ ⋂ k : Fin n, Z_fn k ⁻¹' E k := Set.mem_iInter.2 hall
      have hχ1 : χ_rest ω = 1 := Finset.prod_eq_one fun k _ ↦
        Set.indicator_of_mem (s := Z_fn k ⁻¹' E k) (hall k) _
      rw [Set.indicator_of_mem hmem,
        show U_i ω = ξ_k i ω from Set.indicator_of_mem (s := Z_fn i ⁻¹' E i) (hall i) _,
        show U_j ω = ξ_k j ω from Set.indicator_of_mem (s := Z_fn j ⁻¹' E j) (hall j) _,
        hχ1, mul_one]
    · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
      rw [Set.indicator_of_notMem (s := ⋂ k : Fin n, Z_fn k ⁻¹' E k)
        (fun h ↦ hk₀ (Set.mem_iInter.1 h k₀))]
      by_cases hki : k₀ = i
      · subst hki
        rw [show U_i ω = 0 from Set.indicator_of_notMem (s := Z_fn k₀ ⁻¹' E k₀) hk₀ _,
          inner_zero_left, zero_mul]
      · by_cases hkj : k₀ = j
        · subst hkj
          rw [show U_j ω = 0 from Set.indicator_of_notMem (s := Z_fn k₀ ⁻¹' E k₀) hk₀ _,
            inner_zero_right, zero_mul]
        · have hk_mem : k₀ ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩⟩
          have hχ0 : χ_rest ω = 0 := Finset.prod_eq_zero hk_mem
            (Set.indicator_of_notMem (s := Z_fn k₀ ⁻¹' E k₀) hk₀ _)
          rw [hχ0, mul_zero]
  rw [hind_prod]
  have hχ_eq : χ_rest = (fun w : (b : S_rest) → H_Y × Z₀ ↦
      ∏ k ∈ (Finset.univ.erase i).erase j,
        if hk : k.1 ∈ S_rest then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2 else 1) ∘
      (fun ω (b : S_rest) ↦ (Y_seq b.1 ω, Z_seq b.1 ω)) := by
    ext ω; dsimp only [χ_rest, Function.comp_apply, Z_fn]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_j : k.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    have hk_i : k.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Fin.ext h)
    have hk_S : k.1 ∈ S_rest :=
      Finset.mem_erase.2 ⟨hk_j, Finset.mem_erase.2 ⟨hk_i, Finset.mem_range.2 k.2⟩⟩
    simp only [hk_S, ↓reduceDIte]
    by_cases hm : Z_seq k ω ∈ E k <;> simp [Set.mem_preimage, hm]
  have hχ_map_m : Measurable (fun w : (b : S_rest) → H_Y × Z₀ ↦
      ∏ k ∈ (Finset.univ.erase i).erase j,
        if hk : k.1 ∈ S_rest then (E k).indicator (fun _ ↦ (1 : ℝ)) (w ⟨k.1, hk⟩).2
        else (1 : ℝ)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    by_cases hk : k.1 ∈ S_rest
    · simp only [hk, ↓reduceDIte]
      have hp : Measurable (fun w : (b : S_rest) → H_Y × Z₀ ↦ w ⟨k.1, hk⟩) :=
        measurable_pi_apply (⟨k.1, hk⟩ : S_rest)
      exact (measurable_const.indicator (hE k)).comp (measurable_snd.comp hp)
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hχ_int : Integrable χ_rest P :=
    Integrable.of_bound
      (hχ_eq ▸ (hχ_map_m.comp
        (Measurable.of_eval fun b : S_rest ↦ (hY b.1).prodMk (hZ b.1))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [χ_rest]
        by_cases hall : ∀ k ∈ (Finset.univ.erase i).erase j, Z_fn k ω ∈ E k
        · rw [Finset.prod_eq_one fun k hk ↦
            Set.indicator_of_mem (s := Z_fn k ⁻¹' E k) (hall k hk) _, abs_one]
        · push Not at hall; obtain ⟨k, hk, hnk⟩ := hall
          rw [Finset.prod_eq_zero hk (Set.indicator_of_notMem (s := Z_fn k ⁻¹' E k) hnk _),
            abs_zero]
          exact zero_le_one)
  have hi_S₁₂ : i.1 ∈ S₁₂ := Finset.mem_insert_self _ _
  have hj_S₁₂ : j.1 ∈ S₁₂ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hind_pair_rest : IndepFun (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) χ_rest P := by
    have hl_eq : (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) =
        (fun u : (a : S₁₂) → H_Y × Z₀ ↦
          let pi := u ⟨i.1, hi_S₁₂⟩
          let pj := u ⟨j.1, hj_S₁₂⟩
          ⟪{p : H_Y × Z₀ | p.2 ∈ E i}.indicator (fun p ↦ p.1 - g_P p.2) pi,
            {p : H_Y × Z₀ | p.2 ∈ E j}.indicator (fun p ↦ p.1 - g_P p.2) pj⟫_ℝ) ∘
        (fun ω (a : S₁₂) ↦ (Y_seq a.1 ω, Z_seq a.1 ω)) := by
      ext ω; dsimp only [Function.comp_apply, U_i, U_j, Z_fn, ξ_k]
      by_cases h1 : Z_seq i ω ∈ E i <;> by_cases h2 : Z_seq j ω ∈ E j <;>
        simp [Set.mem_preimage, h1, h2]
    rw [hl_eq, hχ_eq]
    refine hind_rest.comp ?_ hχ_map_m
    have hpi : Measurable (fun u : (a : S₁₂) → H_Y × Z₀ ↦ u ⟨i.1, hi_S₁₂⟩) :=
      measurable_pi_apply (⟨i.1, hi_S₁₂⟩ : S₁₂)
    have hpj : Measurable (fun u : (a : S₁₂) → H_Y × Z₀ ↦ u ⟨j.1, hj_S₁₂⟩) :=
      measurable_pi_apply (⟨j.1, hj_S₁₂⟩ : S₁₂)
    have hmi := ((measurable_fst.sub (hgP.comp measurable_snd)).indicator
      (measurable_snd (hE i))).comp hpi
    have hmj := ((measurable_fst.sub (hgP.comp measurable_snd)).indicator
      (measurable_snd (hE j))).comp hpj
    exact (continuous_inner (𝕜 := ℝ)).measurable.comp (hmi.prodMk hmj)
  have hUi_lp2 : MemLp U_i 2 P := (hξ_lp2 i).indicator (hZ_fn i (hE i)).nullMeasurableSet
  have hUj_lp2 : MemLp U_j 2 P := (hξ_lp2 j).indicator (hZ_fn j (hE j)).nullMeasurableSet
  have hUij_int : Integrable (fun ω ↦ ⟪U_i ω, U_j ω⟫_ℝ) P := by
    have hasm := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hUi_lp2.aestronglyMeasurable.prodMk hUj_lp2.aestronglyMeasurable)
    exact (hUi_lp2.norm.integrable_mul hUj_lp2.norm).mono' hasm
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hfac1 := hind_pair_rest.integral_bilin hUij_int hχ_int (ContinuousLinearMap.mul ℝ ℝ)
  dsimp only [ContinuousLinearMap.mul_apply'] at hfac1
  rw [hfac1]
  have hind_Ui_Uj : IndepFun U_i U_j P := by
    let φ_U : Fin n → H_Y × Z₀ → H_Y := fun k ↦
      {p : H_Y × Z₀ | p.2 ∈ E k}.indicator (fun p ↦ p.1 - g_P p.2)
    have hm_U : ∀ k : Fin n, Measurable (φ_U k) := fun k ↦
      (measurable_fst.sub (hgP.comp measurable_snd)).indicator (measurable_snd (hE k))
    have hi_eq : U_i = fun ω ↦ φ_U i (Y_seq i ω, Z_seq i ω) := by
      ext ω; dsimp only [U_i, φ_U, Z_fn, ξ_k]
      by_cases hm : Z_seq i ω ∈ E i <;> simp [Set.mem_preimage, hm]
    have hj_eq : U_j = fun ω ↦ φ_U j (Y_seq j ω, Z_seq j ω) := by
      ext ω; dsimp only [U_j, φ_U, Z_fn, ξ_k]
      by_cases hm : Z_seq j ω ∈ E j <;> simp [Set.mem_preimage, hm]
    rw [hi_eq, hj_eq]
    exact (hindep_YZ.indepFun hij_val).comp (hm_U i) (hm_U j)
  have hfac2 := hind_Ui_Uj.integral_bilin (hUi_lp2.integrable one_le_two)
    (hUj_lp2.integrable one_le_two) (innerSL ℝ)
  have hUi_zero : ∫ ω, U_i ω ∂P = 0 := by
    dsimp only [U_i]
    rw [integral_indicator (hZ_fn i (hE i)),
      ← setIntegral_condExp (hZ_fn i).comap_le ((hξ_lp2 i).integrable one_le_two) ⟨E i, hE i, rfl⟩,
      setIntegral_congr_ae (hZ_fn i (hE i)) ((hξ_ce i).mono fun ω hω _ ↦ hω)]
    simp
  change (∫ ω, (innerSL ℝ) (U_i ω) (U_j ω) ∂P) * ∫ ω, χ_rest ω ∂P = 0
  rw [hfac2, innerSL_apply_apply, hUi_zero, inner_zero_left, zero_mul]

end SampleSplitConditioning

/-! ## 2. Uniform Local Power Engine and Theorem 4 (`article.tex:812–828, 3271–3316`) -/

section UniformPowerAndTheorem4

private lemma ghcm_uniform_power_of_asymptotic_normality_and_cov
    {Θ Ω ι_X ι_Y H_X H_Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    {ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hε_meas : ∀ θ, StronglyMeasurable (ε θ))
    (hξ_meas : ∀ θ, StronglyMeasurable (ξ θ))
    (hε_hat_meas : ∀ n θ i, Measurable (ε_hat n θ i))
    (hξ_hat_meas : ∀ n θ i, Measurable (ξ_hat n θ i))
    {η K_mom c_op : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom) (hc_op_pos : 0 < c_op)
    (hint_mom : ∀ θ, Integrable (fun ω ↦ ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    (heq14_cent : ∀ θ, c_op ≤ ‖(ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)).op‖)
    (hop_norm : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist
        ((P θ).map (fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
          (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i -
            ghcmExpCondCov (P θ) (ε θ) (ξ θ))))
        (hilbertGaussian 0 (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)).op))) atTop (𝓝 0))
    (hcov_cons : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)))
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, ∀ θ : Θ,
      c / Real.sqrt n < ‖ghcmExpCondCov (P θ) (ε θ) (ξ θ)‖ →
        β ≤ (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} := by
  have hα1 : α < 1 := hαβ.trans hβ1
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    let K_op : Θ → HSOp H_X H_Y := fun θ ↦ ghcmExpCondCov (P θ) (ε θ) (ξ θ)
    let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) := fun θ ↦ ghcmCenteredPopCov (P θ) (ε θ) (ξ θ)
    let T_tilde : (n : ℕ) → Θ → Ω → HSOp H_X H_Y := fun n θ ω ↦
      ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
        (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)
    have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
      memLp_hsOuter_of_rpow hη (hε_meas θ).aestronglyMeasurable (hξ_meas θ).aestronglyMeasurable
        (hint_mom θ)
    have hC_pos : ∀ θ, (C_cent θ).op.IsPositive := fun θ ↦ isPositive_ghcmCenteredPopCov (hW_lp2 θ)
    have hC_bd : ∀ θ, ‖C_cent θ‖ ≤ 1 + K_mom := fun θ ↦ by
      refine (norm_ghcmCenteredPopCov_le (hW_lp2 θ)).trans ?_
      have h1 : Integrable (fun ω ↦ ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2) (P θ) :=
        ((hW_lp2 θ).integrable_norm_pow (by norm_num)).congr
          (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
      have h2 : Integrable (fun ω ↦ 1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) (P θ) :=
        (integrable_const (1 : ℝ)).fun_add (hint_mom θ)
      calc (∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ)
          ≤ ∫ ω, (1 + ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η)) ∂P θ :=
            integral_mono h1 h2 fun ω ↦ by
              have hr := norm_sq_le_one_add_rpow (hsOuter (ε θ ω) (ξ θ ω)) (p :=
                2 + η) (by linarith)
              rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
        _ = 1 + ∫ ω, ‖ε θ ω‖ ^ (2 + η) * ‖ξ θ ω‖ ^ (2 + η) ∂P θ := by
            rw [integral_add (integrable_const (1 : ℝ)) (hint_mom θ), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ ≤ 1 + K_mom := by linarith [hmom_high θ]
    have hT_meas : ∀ n θ, Measurable (T_tilde n θ) := fun n θ ↦ by
      dsimp only [T_tilde, ghcmResidualOuter]
      have hm_sum : Measurable fun ω ↦
          ∑ i : Fin n, (hsOuter (ε_hat n θ i ω) (ξ_hat n θ i ω) - K_op θ) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ by
          have h0 := hsOuterCLM.isBoundedBilinearMap.continuous.measurable.comp
            ((hε_hat_meas n θ i).prodMk (hξ_hat_meas n θ i))
          have h1 : Measurable fun ω ↦ hsOuter (ε_hat n θ i ω) (ξ_hat n θ i ω) := by
            simpa only [Function.comp_def, hsOuterCLM_apply] using h0
          exact h1.sub measurable_const
      have hsm : Measurable fun x : HSOp H_X H_Y ↦ ((Real.sqrt (n : ℝ))⁻¹) • x :=
        (continuous_const_smul ((Real.sqrt (n : ℝ))⁻¹)).measurable
      simpa only [Function.comp_def] using hsm.comp hm_sum
    have hkol := uniform_kolmogorov_norm_of_boundedLipDist P hT_meas C_cent hC_pos hc_op_pos
      heq14_cent (by positivity : 0 < 1 + K_mom) hC_bd hop_norm
    have hq_conv := ghcm_quantile_uniform_prob_conv P emb_X b_X emb_Y b_Y hε_meas hξ_meas
      hη hK_mom hint_mom hmom_high hcond_iv hcov_cons hα0 hα1
    let η_pwr : ℝ := (1 - β) / 3
    have hη_pwr : 0 < η_pwr := by dsimp only [η_pwr]; linarith
    let R_g : ℝ := Real.sqrt ((1 + K_mom) / η_pwr) + 1
    have hRg_pos : 0 < R_g := by positivity
    let c : ℝ := R_g + Real.sqrt ((1 + K_mom) / α + 1) + 1
    have hc_pos : 0 < c := by positivity
    have hev_kol := (Metric.tendsto_nhds.1 hkol) η_pwr hη_pwr
    have hev_q := (Metric.tendsto_nhds.1 (hq_conv 1 zero_lt_one)) η_pwr hη_pwr
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev_kol.and (hev_q.and (eventually_ge_atTop 1)))
    refine ⟨c, N₀, hc_pos, fun n hn θ hK_gt ↦ ?_⟩
    obtain ⟨hn_kol, hn_q, hn1⟩ := hN₀ n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by
        rintro _ ⟨_, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)))]
      at hn_kol
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))] at hn_q
    have hrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn1)
    have hrtK_gt : c < Real.sqrt n * ‖K_op θ‖ := by
      rw [mul_comm]; exact (div_lt_iff₀ hrt_n_pos).1 hK_gt
    let q_θ := hilbertGaussianNormSqQuantile α (C_cent θ).op
    have hq_nn : 0 ≤ q_θ := by
      have hC_ne : (C_cent θ).op ≠ 0 := fun h0 ↦ by
        have := heq14_cent θ; rw [h0, norm_zero] at this; linarith
      by_contra hlt; push Not at hlt
      have htail := hilbertGaussianNormSqQuantile_tail_eq (hC_pos θ) hC_ne hα0 hα1
      have hm_sq : Measurable (fun z : HSOp H_X H_Y ↦ ‖z‖ ^ 2) :=
        ((continuous_pow 2).comp continuous_norm).measurable
      have h1 : (hilbertGaussianNormSqLaw (C_cent θ).op).real (Set.Ioi q_θ) = 1 := by
        rw [Measure.real_def, hilbertGaussianNormSqLaw,
          Measure.map_apply hm_sq measurableSet_Ioi, ← Measure.real_def]
        have hu : ((fun z : HSOp H_X H_Y ↦ ‖z‖ ^ 2) ⁻¹' Set.Ioi q_θ) = Set.univ :=
          Set.eq_univ_of_forall fun z ↦ hlt.trans_le (sq_nonneg _)
        rw [hu, probReal_univ]
      linarith
    have hq_le : q_θ ≤ (1 + K_mom) / α :=
      hilbertGaussianNormSqQuantile_le_bound (hC_pos θ) hα0 hα1 (by positivity) (hC_bd θ)
    let x_θ : ℝ := c - Real.sqrt (q_θ + 1) - 1
    have hRg_le_x : R_g ≤ x_θ := by
      have hs : Real.sqrt (q_θ + 1) ≤ Real.sqrt ((1 + K_mom) / α + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      dsimp only [x_θ, c]; linarith
    let q_hat : Ω → ℝ := fun ω ↦
      hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω)).op
    have hinc : {ω | ‖T_tilde n θ ω‖ ≤ x_θ} ⊆
        {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} ∪ {ω | 1 ≤ |q_hat ω - q_θ|} :=
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω
        by_cases hq : |q_hat ω - q_θ| < 1
        · left
          rw [Set.mem_ofPred_eq]; dsimp only [ghcmTest]
          have hop_decomp : ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω) =
              T_tilde n θ ω + (Real.sqrt n) • K_op θ := by
            dsimp only [ghcmOpStat, T_tilde]
            have hconst := sum_fin_const_smul_power n (K_op θ)
            rw [Finset.sum_sub_distrib, smul_sub, hconst, smul_smul]
            have hcancel : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
              have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
                (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
              nth_rw 2 [hsq]
              rw [← mul_assoc, inv_mul_cancel₀ hrt_n_pos.ne', one_mul]
            rw [hcancel, sub_add_cancel]
          have hrev : Real.sqrt n * ‖K_op θ‖ - ‖T_tilde n θ ω‖ ≤
              ‖ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)‖ := by
            have h1 := norm_sub_le (ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)) (T_tilde n θ ω)
            have h2 : ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω) - T_tilde n θ ω =
                (Real.sqrt n) • K_op θ := by rw [hop_decomp, add_sub_cancel_left]
            rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hrt_n_pos] at h1
            linarith
          have hnorm_gt : Real.sqrt (q_θ + 1) < ‖ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)‖ := by
            dsimp only [x_θ] at hω; linarith
          have hstat_gt : q_θ + 1 < ghcmStat (ε_hat n θ · ω) (ξ_hat n θ · ω) := by
            change q_θ + 1 < ‖ghcmOpStat (ε_hat n θ · ω) (ξ_hat n θ · ω)‖ ^ 2
            have hsq := pow_lt_pow_left₀ hnorm_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by linarith)] at hsq
          have hq_le_stat : q_hat ω ≤ ghcmStat (ε_hat n θ · ω) (ξ_hat n θ · ω) := by
            linarith [(abs_lt.1 hq).2]
          exact ite_eq_left hq_le_stat
        · right; exact not_lt.1 hq
    have hprob_inc : (P θ).real {ω | ‖T_tilde n θ ω‖ ≤ x_θ} ≤
        (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1} +
          (P θ).real {ω | 1 ≤ |q_hat ω - q_θ|} :=
      (measureReal_mono hinc).trans (measureReal_union_le _ _)
    have hbdd_q : BddAbove (Set.range fun θ' : Θ ↦ (P θ').real {ω | 1 ≤
        ‖hilbertGaussianNormSqQuantile α (ghcmEmpCov (ε_hat n θ' · ω) (ξ_hat n θ' · ω)).op -
          hilbertGaussianNormSqQuantile α (C_cent θ').op‖}) :=
      ⟨1, by
        rintro _ ⟨θ', rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hIII : (P θ).real {ω | 1 ≤ |q_hat ω - q_θ|} ≤ η_pwr := by
      have h1 := ((le_csSup hbdd_q ⟨θ, rfl⟩).trans_lt hn_q).le
      simpa only [Real.norm_eq_abs, q_hat, q_θ] using h1
    have houter_bdd : BddAbove (Set.range fun x : ℝ ↦ sSup (Set.range fun θ' : Θ ↦
        |(P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x} -
          (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x}|)) := by
      refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨θ', rfl⟩
      have h1 : 0 ≤ (P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x} ∧
          (P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have h2 : 0 ≤ (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x} ∧
          (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hinner_bdd : BddAbove (Set.range fun θ' : Θ ↦
        |(P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x_θ} -
          (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x_θ}|) :=
      ⟨1, by
        rintro _ ⟨θ', rfl⟩
        have h1 : 0 ≤ (P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x_θ} ∧
            (P θ').real {ω | ‖T_tilde n θ' ω‖ ≤ x_θ} ≤ 1 :=
          ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        have h2 : 0 ≤ (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x_θ} ∧
            (hilbertGaussian 0 (C_cent θ').op).real {z | ‖z‖ ≤ x_θ} ≤ 1 :=
          ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
    have hI : (hilbertGaussian 0 (C_cent θ).op).real {z | ‖z‖ ≤ x_θ} -
        (P θ).real {ω | ‖T_tilde n θ ω‖ ≤ x_θ} ≤ η_pwr := by
      have h1 := ((le_csSup hinner_bdd ⟨θ, rfl⟩).trans (le_csSup houter_bdd ⟨x_θ, rfl⟩)).trans
        hn_kol.le
      rw [← neg_sub]; exact (neg_le_abs _).trans h1
    have hII : 1 - η_pwr ≤ (hilbertGaussian 0 (C_cent θ).op).real {z | ‖z‖ ≤ x_θ} := by
      let μ_G := hilbertGaussian 0 (C_cent θ).op
      have hcompl : ({z : HSOp H_X H_Y | ‖z‖ ≤ x_θ})ᶜ = {z : HSOp H_X H_Y | x_θ < ‖z‖} := by
        ext z; simp
      have hsum1 : μ_G.real {z | ‖z‖ ≤ x_θ} = 1 - μ_G.real {z | x_θ < ‖z‖} := by
        have hc : μ_G.real {z | x_θ < ‖z‖} = 1 - μ_G.real {z | ‖z‖ ≤ x_θ} := by
          rw [← hcompl,
            measureReal_compl (measurableSet_le continuous_norm.measurable measurable_const),
            probReal_univ]
        linarith
      have hsub_G : {z : HSOp H_X H_Y | x_θ < ‖z‖} ⊆ {z : HSOp H_X H_Y | R_g ^ 2 < ‖z‖ ^ 2} :=
        fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          exact pow_lt_pow_left₀ (hRg_le_x.trans_lt hz) hRg_pos.le (by norm_num : 2 ≠ 0)
      have hm_G : MeasurableSet {z : HSOp H_X H_Y | R_g ^ 2 < ‖z‖ ^ 2} :=
        measurableSet_lt measurable_const (((continuous_pow 2).comp continuous_norm).measurable)
      have hint_G : Integrable (fun z : HSOp H_X H_Y ↦ ‖z‖ ^ 2) μ_G :=
        (IsGaussian.memLp_two_id (μ := μ_G)).integrable_norm_pow (by norm_num)
      have hmarkov : R_g ^ 2 * μ_G.real {z | R_g ^ 2 < ‖z‖ ^ 2} ≤ 1 + K_mom := by
        calc R_g ^ 2 * μ_G.real {z | R_g ^ 2 < ‖z‖ ^ 2}
            = ∫ z, R_g ^ 2 *
                ({z' : HSOp H_X H_Y | R_g ^ 2 < ‖z'‖ ^ 2}.indicator
                  (1 : HSOp H_X H_Y → ℝ) z) ∂μ_G := by
                rw [integral_const_mul, integral_indicator_one hm_G]
          _ ≤ ∫ z, ‖z‖ ^ 2 ∂μ_G := by
                refine integral_mono
                  (((integrable_const (1 : ℝ)).indicator hm_G).const_mul _) hint_G fun z ↦ ?_
                by_cases hz : R_g ^ 2 < ‖z‖ ^ 2
                · simp only [mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply, mul_one]
                  exact hz.le
                · simp only [mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem, mul_zero]
                  exact sq_nonneg _
          _ ≤ ‖C_cent θ‖ := integral_norm_sq_hilbertGaussian_le_trace (hC_pos θ)
          _ ≤ 1 + K_mom := hC_bd θ
      have hRg2_gt : (1 + K_mom) / η_pwr < R_g ^ 2 := by
        have hlt : Real.sqrt ((1 + K_mom) / η_pwr) < R_g := by dsimp only [R_g]; linarith
        have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have htail_le : μ_G.real {z | x_θ < ‖z‖} ≤ η_pwr := by
        have h1 : μ_G.real {z | x_θ < ‖z‖} ≤ μ_G.real {z | R_g ^ 2 < ‖z‖ ^ 2} :=
          measureReal_mono hsub_G
        have h2 : μ_G.real {z | R_g ^ 2 < ‖z‖ ^ 2} ≤ (1 + K_mom) / R_g ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos hRg_pos)).2 hmarkov
        have h3 : (1 + K_mom) / R_g ^ 2 ≤ η_pwr := by
          rw [div_le_iff₀ (sq_pos_of_pos hRg_pos)]
          have hm := (div_lt_iff₀ hη_pwr).1 hRg2_gt
          linarith
        exact h1.trans (h2.trans h3)
      rw [hsum1]; linarith
    have hsum_pwr : 1 - 3 * η_pwr = β := by dsimp only [η_pwr]; ring
    linarith
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    exact ⟨1, 0, zero_lt_one, fun _ _ θ ↦ isEmptyElim θ⟩

private lemma tsum_double_basis_le_one_add {Ω ι_X ι_Y H_X H_Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [MeasurableSpace H_Y] [BorelSpace H_Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Ω → H_X} {ξ : Ω → H_Y} (hε_m : Measurable ε) (hξ_m : Measurable ξ)
    (hW_lp2 : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P)
    {η K_mom : ℝ} (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hint_mom : Integrable (fun ω ↦ ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η)) P)
    (hmom_high : ∫ ω, ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η) ∂P ≤ K_mom)
    (K : ℕ) :
    (∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
      ∫ ω, ⟪b_X p.1.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ ω⟫_ℝ ^ 2 ∂P) ≤ 1 + K_mom := by
  have h1 : Integrable (fun ω ↦ ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2) P :=
    (hW_lp2.integrable_norm_pow (by norm_num)).congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_hsOuter, mul_pow])
  have h2 : Integrable (fun ω ↦ 1 + ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η)) P :=
    (integrable_const (1 : ℝ)).fun_add hint_mom
  have hM2_le : ∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P ≤ 1 + K_mom :=
    calc (∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P)
        ≤ ∫ ω, (1 + ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η)) ∂P :=
          integral_mono h1 h2 fun ω ↦ by
            have hr := norm_sq_le_one_add_rpow (hsOuter (ε ω) (ξ ω)) (p := 2 + η) (by linarith)
            rwa [norm_hsOuter, mul_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hr
      _ = 1 + ∫ ω, ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η) ∂P := by
          rw [integral_add (integrable_const (1 : ℝ)) hint_mom, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ 1 + K_mom := by linarith
  by_cases hsum : Summable (fun p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2} ↦
      ∫ ω, ⟪b_X p.1.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ ω⟫_ℝ ^ 2 ∂P)
  · refine (hsum.tsum_le_of_sum_le fun F ↦ ?_).trans hM2_le
    classical
    have hterm_i : ∀ p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        Integrable (fun ω ↦ ⟪b_X p.1.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ ω⟫_ℝ ^ 2) P := fun p ↦
      h1.mono'
        (((((continuous_pow 2).comp (innerSL ℝ (b_X p.1.1)).continuous).measurable.comp
          hε_m).mul
          (((continuous_pow 2).comp (innerSL ℝ (b_Y p.1.2)).continuous).measurable.comp
            hξ_m)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hx : ⟪b_X p.1.1, ε ω⟫_ℝ ^ 2 ≤ ‖ε ω‖ ^ 2 := by
            have hc := abs_real_inner_le_norm (b_X p.1.1) (ε ω)
            rw [b_X.orthonormal.1 p.1.1, one_mul] at hc
            nlinarith [abs_nonneg ⟪b_X p.1.1, ε ω⟫_ℝ, norm_nonneg (ε ω), sq_abs ⟪b_X p.1.1, ε ω⟫_ℝ]
          have hy : ⟪b_Y p.1.2, ξ ω⟫_ℝ ^ 2 ≤ ‖ξ ω‖ ^ 2 := by
            have hc := abs_real_inner_le_norm (b_Y p.1.2) (ξ ω)
            rw [b_Y.orthonormal.1 p.1.2, one_mul] at hc
            nlinarith [abs_nonneg ⟪b_Y p.1.2, ξ ω⟫_ℝ, norm_nonneg (ξ ω), sq_abs ⟪b_Y p.1.2, ξ ω⟫_ℝ]
          exact mul_le_mul hx hy (sq_nonneg _) (sq_nonneg _))
    rw [← integral_finsetSum F fun p _ ↦ hterm_i p]
    refine integral_mono (integrable_finsetSum F fun p _ ↦ hterm_i p) h1 fun ω ↦ ?_
    let FX := (F.image Subtype.val).image Prod.fst
    let FY := (F.image Subtype.val).image Prod.snd
    have hsub : F.image Subtype.val ⊆ FX ×ˢ FY := fun q hq ↦
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    have hX_le : (∑ i ∈ FX, ⟪b_X i, ε ω⟫_ℝ ^ 2) ≤ ‖ε ω‖ ^ 2 := by
      have hb : HasSum (fun i : ι_X ↦ ⟪b_X i, ε ω⟫_ℝ ^ 2) (‖ε ω‖ ^ 2) := by
        simpa only [real_inner_comm (ε ω) (b_X _), ← sq,
          real_inner_self_eq_norm_sq] using b_X.hasSum_inner_mul_inner (ε ω) (ε ω)
      exact (Summable.sum_le_tsum FX (fun _ _ ↦ sq_nonneg _) hb.summable).trans_eq hb.tsum_eq
    have hY_le : (∑ j ∈ FY, ⟪b_Y j, ξ ω⟫_ℝ ^ 2) ≤ ‖ξ ω‖ ^ 2 := by
      have hb : HasSum (fun j : ι_Y ↦ ⟪b_Y j, ξ ω⟫_ℝ ^ 2) (‖ξ ω‖ ^ 2) := by
        simpa only [real_inner_comm (ξ ω) (b_Y _), ← sq,
          real_inner_self_eq_norm_sq] using b_Y.hasSum_inner_mul_inner (ξ ω) (ξ ω)
      exact (Summable.sum_le_tsum FY (fun _ _ ↦ sq_nonneg _) hb.summable).trans_eq hb.tsum_eq
    calc (∑ p ∈ F, ⟪b_X p.1.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ ω⟫_ℝ ^ 2)
        = ∑ q ∈ F.image Subtype.val, ⟪b_X q.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y q.2, ξ ω⟫_ℝ ^ 2 :=
          (Finset.sum_image
            (f := fun q : ι_X × ι_Y ↦ ⟪b_X q.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y q.2, ξ ω⟫_ℝ ^ 2)
            (g := Subtype.val) fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ ∑ q ∈ FX ×ˢ FY, ⟪b_X q.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y q.2, ξ ω⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (∑ i ∈ FX, ⟪b_X i, ε ω⟫_ℝ ^ 2) * (∑ j ∈ FY, ⟪b_Y j, ξ ω⟫_ℝ ^ 2) := by
          rw [Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦
            (Finset.mul_sum FY (fun j ↦ ⟪b_Y j, ξ ω⟫_ℝ ^ 2) (⟪b_X i, ε ω⟫_ℝ ^ 2)).symm
      _ ≤ ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 :=
          mul_le_mul hX_le hY_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  · rw [tsum_eq_zero_of_not_summable hsum]; positivity

/-- **Theorem 4 (`thm: consistency of test`, `article.tex:812–828, 3250–3316`)**: sample-split
GHCM consistency and uniform power against $n^{-1/2}$-local alternatives where $\hat{f}$ and
$\hat{g}$ are constructed on an auxiliary dataset $A_\theta$ independent of the main i.i.d. sample
$((X_{k, \theta}, Y_{k, \theta}, Z_{k, \theta}))_{k \in \mathbb{N}}$. Under Conditions (i)–(iv) of
Theorem 2 and **Equation (14)** on the **centered** population covariance operator
$\mathscr{C}_\theta^{\mathrm{cent}} = \mathrm{Cov}_\theta(\varepsilon_\theta \otimes \xi_\theta)$
(`ghcmCenteredPopCov`, which coincides with $\mathscr{C}_\theta$ under the null $\mathscr{K}_\theta
= 0$; see `thm4_uncentered_cov_counterexample`):
1. $\tilde{\mathscr{T}}_n := \frac{1}{\sqrt{n}} \sum_{i=1}^n (\mathscr{R}_i - \mathscr{K}_\theta)
   \overset{\mathcal{D}}{\rightrightarrows} \mathcal{N}(0, \mathscr{C}_\theta^{\mathrm{cent}})$
   and $\lVert \hat{\mathscr{C}} - \mathscr{C}_\theta^{\mathrm{cent}} \rVert_{\mathrm{TR}}
   \overset{P}{\rightrightarrows} 0$ uniformly over $\Theta$;
2. **Part (i)** (uniform size over the null subfamily $\tilde{\mathcal{P}}_0 := \{\theta \in \Theta
   : (X_\theta \perp\!\!\!\perp Y_\theta \mid Z_\theta)\}$):
   $\lim_{n \to \infty} \sup_{\theta \in \tilde{\mathcal{P}}_0} |\mathbb{P}_\theta(\psi_n = 1) -
   \alpha| = 0$;
3. **Part (ii)** (uniform local power): for every $0 < \alpha < \beta < 1$, there exist $c > 0$
   and $N \in \mathbb{N}$ such that for all $n \ge N$ and every $\theta \in \Theta$ in
   $\mathcal{Q}_{c, n} := \{\theta \in \Theta : \lVert \mathscr{K}_\theta \rVert_{\mathrm{HS}} >
   c / \sqrt{n}\}$, $\mathbb{P}_\theta(\psi_n = 1) \ge \beta$. -/
theorem thm4_sample_split_ghcm_power {Θ Ω Z₀ A₀ ι_X ι_Y H_X H_Y : Type*}
    [m₀ : MeasurableSpace Ω] [mZ : MeasurableSpace Z₀] [MeasurableSpace A₀]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]
    [SecondCountableTopology H_Y] [MeasurableSpace H_Y] [BorelSpace H_Y]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {X : Θ → Ω → H_X} {Y : Θ → Ω → H_Y} {Z : Θ → Ω → Z₀}
    {X_seq : ℕ → Θ → Ω → H_X} {Y_seq : ℕ → Θ → Ω → H_Y} {Z_seq : ℕ → Θ → Ω → Z₀}
    {A_aux : Θ → Ω → A₀}
    {f_P : Θ → Z₀ → H_X} {g_P : Θ → Z₀ → H_Y}
    {u_P : Θ → Z₀ → ℝ} {v_P : Θ → Z₀ → ℝ}
    {f_hat : (n : ℕ) → Θ → Fin n → Ω → H_X}
    {g_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y}
    (hX_meas : ∀ θ, Measurable (X θ)) (hY_meas : ∀ θ, Measurable (Y θ))
    (hZ_meas : ∀ θ, Measurable (Z θ))
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hY_seq_meas : ∀ k θ, Measurable (Y_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (hA_meas : ∀ θ, Measurable (A_aux θ))
    (hfP_meas : ∀ θ, Measurable (f_P θ)) (hgP_meas : ∀ θ, Measurable (g_P θ))
    (huP_meas : ∀ θ, Measurable (u_P θ)) (hvP_meas : ∀ θ, Measurable (v_P θ))
    (hindep_sample : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hident_sample : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Y θ ω, Z θ ω)) (P θ) (P θ))
    (hindep_aux : ∀ θ, IndepFun
      (fun ω (k : ℕ) ↦ (X_seq k θ ω, Y_seq k θ ω, Z_seq k θ ω)) (A_aux θ) (P θ))
    (hε_lp2 : ∀ θ, MemLp (fun ω ↦ X θ ω - f_P θ (Z θ ω)) 2 (P θ))
    (hξ_lp2 : ∀ θ, MemLp (fun ω ↦ Y θ ω - g_P θ (Z θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hξ_ce : ∀ k θ,
      (P θ)[(fun ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hu_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - f_P θ (Z_seq k θ ω)‖ ^ 2) | mZ.comap (Z_seq k θ)] =ᵐ[P θ]
        fun ω ↦ u_P θ (Z_seq k θ ω))
    (hv_ce : ∀ k θ,
      (P θ)[(fun ω ↦ ‖Y_seq k θ ω - g_P θ (Z_seq k θ ω)‖ ^ 2) | mZ.comap (Z_seq k θ)] =ᵐ[P θ]
        fun ω ↦ v_P θ (Z_seq k θ ω))
    (hf_hat_meas : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance] (f_hat n θ i))
    (hg_hat_meas : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance] (g_hat n θ i))
    (hcond_i : UniformlyConvergesInProb P
      (fun n θ ω ↦ (n : ℝ) *
        ghcmMSPE (fun i ↦ f_P θ (Z_seq i θ ω)) (fun i ↦ f_hat n θ i ω) *
        ghcmMSPE (fun i ↦ g_P θ (Z_seq i θ ω)) (fun i ↦ g_hat n θ i ω))
      (fun _ _ ↦ 0))
    (hcond_ii_f : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ f_P θ (Z_seq i θ ω))
        (fun i ↦ f_hat n θ i ω) (fun i ↦ v_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    (hcond_ii_g : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmWeightedMSPE (fun i ↦ g_P θ (Z_seq i θ ω))
        (fun i ↦ g_hat n θ i ω) (fun i ↦ u_P θ (Z_seq i θ ω)))
      (fun _ _ ↦ 0))
    {c_var η K_mom c_op : ℝ} (_hc_var : 0 < c_var) (hη : 0 < η) (hK_mom : 0 < K_mom)
    (hc_op_pos : 0 < c_op)
    (_hmom_low : ∀ θ, c_var ≤ ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ 2 * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ 2 ∂P θ)
    (hint_mom : ∀ θ, Integrable (fun ω ↦
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η)) (P θ))
    (hmom_high : ∀ θ, ∫ ω,
      ‖X θ ω - f_P θ (Z θ ω)‖ ^ (2 + η) * ‖Y θ ω - g_P θ (Z θ ω)‖ ^ (2 + η) ∂P θ ≤ K_mom)
    (hcond_iv : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, X θ ω - f_P θ (Z θ ω)⟫_ℝ ^ 2 *
          ⟪b_Y p.1.2, Y θ ω - g_P θ (Z θ ω)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0))
    (heq14_cent : ∀ θ, c_op ≤
      ‖(ghcmCenteredPopCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω))
        (fun ω ↦ Y θ ω - g_P θ (Z θ ω))).op‖) :
    let ε_hat : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ X_seq i θ ω - f_hat n θ i ω
    let ξ_hat : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ Y_seq i θ ω - g_hat n θ i ω
    let K_op : Θ → HSOp H_X H_Y := fun θ ↦
      ghcmExpCondCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω)) (fun ω ↦ Y θ ω - g_P θ (Z θ ω))
    let C_cent : Θ → TraceClassOp (HSOp H_X H_Y) := fun θ ↦
      ghcmCenteredPopCov (P θ) (fun ω ↦ X θ ω - f_P θ (Z θ ω)) (fun ω ↦ Y θ ω - g_P θ (Z θ ω))
    let T_tilde : (n : ℕ) → Θ → Ω → HSOp H_X H_Y := fun n θ ω ↦
      ((Real.sqrt n)⁻¹) • ∑ i : Fin n,
        (ghcmResidualOuter (ε_hat n θ · ω) (ξ_hat n θ · ω) i - K_op θ)
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist ((P θ).map (T_tilde n θ))
        (hilbertGaussian 0 (C_cent θ).op))) atTop (𝓝 0) ∧
    UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ C_cent θ) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      let Θ₀ := {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)}
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ₀ ↦
        |(P θ.1).real {ω | ghcmTest α (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω) = 1} - α|))
        atTop (𝓝 0)) ∧
    (∀ {α β : ℝ}, 0 < α → α < β → β < 1 →
      ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, ∀ θ : Θ,
        c / Real.sqrt n < ‖K_op θ‖ →
          β ≤ (P θ).real {ω | ghcmTest α (ε_hat n θ · ω) (ξ_hat n θ · ω) = 1}) := by
  intro ε_hat ξ_hat K_op C_cent T_tilde
  let ε : Θ → Ω → H_X := fun θ ω ↦ X θ ω - f_P θ (Z θ ω)
  let ξ : Θ → Ω → H_Y := fun θ ω ↦ Y θ ω - g_P θ (Z θ ω)
  let ε_seq : ℕ → Θ → Ω → H_X := fun k θ ω ↦ X_seq k θ ω - f_P θ (Z_seq k θ ω)
  let ξ_seq : ℕ → Θ → Ω → H_Y := fun k θ ω ↦ Y_seq k θ ω - g_P θ (Z_seq k θ ω)
  let Δf : (n : ℕ) → Θ → Fin n → Ω → H_X := fun n θ i ω ↦ f_P θ (Z_seq i θ ω) - f_hat n θ i ω
  let Δg : (n : ℕ) → Θ → Fin n → Ω → H_Y := fun n θ i ω ↦ g_P θ (Z_seq i θ ω) - g_hat n θ i ω
  have hε_m : ∀ θ, Measurable (ε θ) := fun θ ↦ (hX_meas θ).sub ((hfP_meas θ).comp (hZ_meas θ))
  have hξ_m : ∀ θ, Measurable (ξ θ) := fun θ ↦ (hY_meas θ).sub ((hgP_meas θ).comp (hZ_meas θ))
  have hε_seq_m : ∀ k θ, Measurable (ε_seq k θ) := fun k θ ↦
    (hX_seq_meas k θ).sub ((hfP_meas θ).comp (hZ_seq_meas k θ))
  have hξ_seq_m : ∀ k θ, Measurable (ξ_seq k θ) := fun k θ ↦
    (hY_seq_meas k θ).sub ((hgP_meas θ).comp (hZ_seq_meas k θ))
  have hres_map : ∀ θ, Measurable (fun p : H_X × H_Y × Z₀ ↦
      (p.1 - f_P θ p.2.2, p.2.1 - g_P θ p.2.2)) := fun θ ↦
    (measurable_fst.sub ((hfP_meas θ).comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fst.comp measurable_snd).sub
        ((hgP_meas θ).comp (measurable_snd.comp measurable_snd)))
  have hindep_εξ : ∀ θ, iIndepFun (fun k ω ↦ (ε_seq k θ ω, ξ_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp _ (fun _ ↦ hres_map θ)
  have hident_εξ : ∀ k θ, IdentDistrib (fun ω ↦ (ε_seq k θ ω, ξ_seq k θ ω))
      (fun ω ↦ (ε θ ω, ξ θ ω)) (P θ) (P θ) := fun k θ ↦ (hident_sample k θ).comp (hres_map θ)
  have hε_seq_lp2 : ∀ k θ, MemLp (ε_seq k θ) 2 (P θ) := fun k θ ↦
    ((hident_εξ k θ).comp measurable_fst).memLp_iff.2 (hε_lp2 θ)
  have hξ_seq_lp2 : ∀ k θ, MemLp (ξ_seq k θ) 2 (P θ) := fun k θ ↦
    ((hident_εξ k θ).comp measurable_snd).memLp_iff.2 (hξ_lp2 θ)
  have hindep_YZ : ∀ θ, iIndepFun (fun k ω ↦ (Y_seq k θ ω, Z_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp _ (fun _ ↦ measurable_snd)
  have hindep_XZ : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ) := fun θ ↦
    (hindep_sample θ).comp _
      (fun _ ↦ measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hindep_aux_YZ : ∀ θ, IndepFun (fun ω (k : ℕ) ↦ (Y_seq k θ ω, Z_seq k θ ω))
      (A_aux θ) (P θ) := fun θ ↦
    (hindep_aux θ).comp (Measurable.of_eval fun k : ℕ ↦
      measurable_snd.comp (measurable_pi_apply k)) measurable_id
  have hindep_aux_XZ : ∀ θ, IndepFun (fun ω (k : ℕ) ↦ (X_seq k θ ω, Z_seq k θ ω))
      (A_aux θ) (P θ) := fun θ ↦
    (hindep_aux θ).comp (Measurable.of_eval fun k : ℕ ↦
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply k))
      measurable_id
  have hmF_split : ∀ n θ,
      MeasurableSpace.comap (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω))
        inferInstance ≤ m₀ :=
    fun n θ ↦ ((Measurable.of_eval fun k : Fin n ↦ hZ_seq_meas k θ).prodMk (hA_meas θ)).comap_le
  have hΔf_sm : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance] (Δf n θ i) :=
    fun n θ i ↦ by
      have hpi : Measurable (fun f : Fin n → Z₀ ↦ f i) := measurable_pi_apply i
      have h1 : Measurable (fun p : (Fin n → Z₀) × A₀ ↦ f_P θ (p.1 i)) :=
        (hfP_meas θ).comp (hpi.comp measurable_fst)
      exact ((h1.comp (comap_measurable
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)))).stronglyMeasurable).sub
        (hf_hat_meas n θ i)
  have hΔg_sm : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance] (Δg n θ i) :=
    fun n θ i ↦ by
      have hpi : Measurable (fun f : Fin n → Z₀ ↦ f i) := measurable_pi_apply i
      have h1 : Measurable (fun p : (Fin n → Z₀) × A₀ ↦ g_P θ (p.1 i)) :=
        (hgP_meas θ).comp (hpi.comp measurable_fst)
      exact ((h1.comp (comap_measurable
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)))).stronglyMeasurable).sub
        (hg_hat_meas n θ i)
  have hwf_sm : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance]
        (fun ω ↦ v_P θ (Z_seq i θ ω)) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun p : (Fin n → Z₀) × A₀ ↦ v_P θ (p.1 i)) :=
      (hvP_meas θ).comp (hpi.comp measurable_fst)
    exact (h1.comp (comap_measurable
      (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)))).stronglyMeasurable
  have hwg_sm : ∀ n θ (i : Fin n),
      StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)) inferInstance]
        (fun ω ↦ u_P θ (Z_seq i θ ω)) := fun n θ i ↦ by
    have hpi : Measurable (fun f : Fin n → Z₀ ↦ f i) := measurable_pi_apply i
    have h1 : Measurable (fun p : (Fin n → Z₀) × A₀ ↦ u_P θ (p.1 i)) :=
      (huP_meas θ).comp (hpi.comp measurable_fst)
    exact (h1.comp (comap_measurable
      (fun ω ↦ (fun k : Fin n ↦ Z_seq k θ ω, A_aux θ ω)))).stronglyMeasurable
  have ⟨hop_raw, hcov_raw⟩ := ghcm_general_asymptotic_normality_and_cov P emb_X b_X emb_Y b_Y
    hmF_split hmF_split
    (fun θ ↦ (hε_m θ).stronglyMeasurable) (fun θ ↦ (hξ_m θ).stronglyMeasurable)
    (fun k θ ↦ (hε_seq_m k θ).stronglyMeasurable) (fun k θ ↦ (hξ_seq_m k θ).stronglyMeasurable)
    hε_lp2 hξ_lp2 hindep_εξ hident_εξ hΔf_sm hΔg_sm hwf_sm hwg_sm
    (fun n θ _ _ hij ↦ condExp_inner_ne_given_sample_ZA (fun k ↦ hY_seq_meas k θ)
      (fun k ↦ hZ_seq_meas k θ) (hA_meas θ) (hgP_meas θ) (hindep_YZ θ) (hindep_aux_YZ θ)
      (fun k ↦ hξ_seq_lp2 k θ) (fun k ↦ hξ_ce k θ) n hij)
    (fun n θ i ↦ condExp_norm_sq_given_sample_ZA (fun k ↦ hY_seq_meas k θ)
      (fun k ↦ hZ_seq_meas k θ) (hA_meas θ) (hgP_meas θ) (hvP_meas θ) (hindep_YZ θ)
      (hindep_aux_YZ θ) (fun k ↦ hξ_seq_lp2 k θ) (fun k ↦ hv_ce k θ) n i)
    (fun n θ _ _ hij ↦ condExp_inner_ne_given_sample_ZA (fun k ↦ hX_seq_meas k θ)
      (fun k ↦ hZ_seq_meas k θ) (hA_meas θ) (hfP_meas θ) (hindep_XZ θ) (hindep_aux_XZ θ)
      (fun k ↦ hε_seq_lp2 k θ) (fun k ↦ hε_ce k θ) n hij)
    (fun n θ i ↦ condExp_norm_sq_given_sample_ZA (fun k ↦ hX_seq_meas k θ)
      (fun k ↦ hZ_seq_meas k θ) (hA_meas θ) (hfP_meas θ) (huP_meas θ) (hindep_XZ θ)
      (hindep_aux_XZ θ) (fun k ↦ hε_seq_lp2 k θ) (fun k ↦ hu_ce k θ) n i)
    hcond_i hcond_ii_f hcond_ii_g hη hK_mom hint_mom hmom_high hcond_iv
  have hε_hat_eq : ∀ n θ (i : Fin n) ω, ε_seq i θ ω + Δf n θ i ω = ε_hat n θ i ω :=
    fun _ _ _ _ ↦ sub_add_sub_cancel _ _ _
  have hξ_hat_eq : ∀ n θ (i : Fin n) ω, ξ_seq i θ ω + Δg n θ i ω = ξ_hat n θ i ω :=
    fun _ _ _ _ ↦ sub_add_sub_cancel _ _ _
  have hop_norm : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      MeasureTheory.boundedLipDist ((P θ).map (T_tilde n θ))
        (hilbertGaussian 0 (C_cent θ).op))) atTop (𝓝 0) := by
    refine hop_raw.congr fun n ↦ ?_
    congr 1; congr 1; funext θ; dsimp only [T_tilde, C_cent, K_op]
    congr 1; congr 1; funext ω
    have he : (fun x : Fin n ↦ ε_seq x θ ω + Δf n θ x ω) = fun x ↦ ε_hat n θ x ω :=
      funext fun x ↦ hε_hat_eq n θ x ω
    have hx : (fun x : Fin n ↦ ξ_seq x θ ω + Δg n θ x ω) = fun x ↦ ξ_hat n θ x ω :=
      funext fun x ↦ hξ_hat_eq n θ x ω
    simp only [he, hx, ε, ξ]
  have hcov_cons : UniformlyConvergesInProb P
      (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ · ω) (ξ_hat n θ · ω))
      (fun θ _ ↦ C_cent θ) := by
    intro ε_p hε_p
    refine (hcov_raw ε_p hε_p).congr fun n ↦ ?_
    congr 1; congr 1; funext θ; dsimp only [C_cent]
    congr 1; ext ω
    have he : (fun x : Fin n ↦ ε_seq x θ ω + Δf n θ x ω) = fun x ↦ ε_hat n θ x ω :=
      funext fun x ↦ hε_hat_eq n θ x ω
    have hx : (fun x : Fin n ↦ ξ_seq x θ ω + Δg n θ x ω) = fun x ↦ ξ_hat n θ x ω :=
      funext fun x ↦ hξ_hat_eq n θ x ω
    simp only [Set.mem_ofPred_eq, he, hx, ε, ξ]
  have hε_hat_m : ∀ n θ i, Measurable (ε_hat n θ i) := fun n θ i ↦
    (hX_seq_meas i θ).sub (((hf_hat_meas n θ i).mono (hmF_split n θ)).measurable)
  have hξ_hat_m : ∀ n θ i, Measurable (ξ_hat n θ i) := fun n θ i ↦
    (hY_seq_meas i θ).sub (((hg_hat_meas n θ i).mono (hmF_split n θ)).measurable)
  have hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ) := fun θ ↦
    memLp_hsOuter_of_rpow hη (hε_m θ).aestronglyMeasurable (hξ_m θ).aestronglyMeasurable
      (hint_mom θ)
  have hpart_i : ∀ {α : ℝ}, 0 < α → α < 1 →
      let Θ₀ := {θ : Θ // CondIndepRV (P θ) (X θ) (Y θ) (Z θ)}
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ₀ ↦
        |(P θ.1).real {ω | ghcmTest α (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω) = 1} - α|))
        atTop (𝓝 0) := by
    intro α hα0 hα1 Θ₀
    have hK_zero : ∀ θ : Θ₀, K_op θ.1 = 0 := fun θ ↦ by
      have hid_YZ : IdentDistrib (fun ω ↦ (Y_seq 0 θ.1 ω, Z_seq 0 θ.1 ω))
          (fun ω ↦ (Y θ.1 ω, Z θ.1 ω)) (P θ.1) (P θ.1) :=
        (hident_sample 0 θ.1).comp measurable_snd
      have hξ0_ce : (P θ.1)[ξ θ.1 | mZ.comap (Z θ.1)] =ᵐ[P θ.1] 0 := by
        symm
        refine ae_eq_condExp_of_forall_setIntegral_eq (hZ_meas θ.1).comap_le
          ((hξ_lp2 θ.1).integrable one_le_two) (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn)
          ?_ stronglyMeasurable_zero.aestronglyMeasurable
        intro s hs _; rcases hs with ⟨B, hB, rfl⟩
        simp only [Pi.zero_apply, integral_zero]; symm
        let φ_B : H_Y × Z₀ → H_Y := {p : H_Y × Z₀ | p.2 ∈ B}.indicator (fun p ↦ p.1 - g_P θ.1 p.2)
        have hφ_m : Measurable φ_B :=
          (measurable_fst.sub ((hgP_meas θ.1).comp measurable_snd)).indicator (measurable_snd hB)
        have hid_eq : ∫ ω, φ_B (Y_seq 0 θ.1 ω, Z_seq 0 θ.1 ω) ∂P θ.1 =
            ∫ ω, φ_B (Y θ.1 ω, Z θ.1 ω) ∂P θ.1 := (hid_YZ.comp hφ_m).integral_eq
        have h1 : ∫ ω in Z θ.1 ⁻¹' B, ξ θ.1 ω ∂P θ.1 = ∫ ω, φ_B (Y θ.1 ω, Z θ.1 ω) ∂P θ.1 := by
          rw [← integral_indicator ((hZ_meas θ.1) hB)]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          by_cases hz : Z θ.1 ω ∈ B <;> simp [Set.mem_preimage, φ_B, ξ, hz]
        have h2 : ∫ ω in Z_seq 0 θ.1 ⁻¹' B, ξ_seq 0 θ.1 ω ∂P θ.1 =
            ∫ ω, φ_B (Y_seq 0 θ.1 ω, Z_seq 0 θ.1 ω) ∂P θ.1 := by
          rw [← integral_indicator ((hZ_seq_meas 0 θ.1) hB)]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          by_cases hz : Z_seq 0 θ.1 ω ∈ B <;> simp [Set.mem_preimage, φ_B, ξ_seq, hz]
        rw [h1, ← hid_eq, ← h2,
          ← setIntegral_condExp (hZ_seq_meas 0 θ.1).comap_le ((hξ_seq_lp2 0 θ.1).integrable
            one_le_two) ⟨B, hB, rfl⟩,
          setIntegral_congr_ae ((hZ_seq_meas 0 θ.1) hB) ((hξ_ce 0 θ.1).mono fun ω hω _ ↦ hω)]
        simp
      exact ghcmExpCondCov_eq_zero_of_condIndep (hX_meas θ.1) (hY_meas θ.1) (hZ_meas θ.1)
        (hfP_meas θ.1) (hgP_meas θ.1) θ.2 ((hξ_lp2 θ.1).integrable one_le_two) hξ0_ce
        ((hW_lp2 θ.1).integrable one_le_two)
    have hC0_eq : ∀ θ : Θ₀, C_cent θ.1 = ghcmPopCov (P θ.1) (ε θ.1) (ξ θ.1) :=
      fun θ ↦ ghcmCenteredPopCov_eq_popCov_of_expCondCov_zero (hK_zero θ)
    have hT0_eq : ∀ n (θ : Θ₀) ω, T_tilde n θ.1 ω =
        ghcmOpStat (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω) := fun n θ ω ↦ by
      simp [T_tilde, ghcmOpStat, hK_zero θ]
    by_cases hΘ₀ : Nonempty Θ₀
    · have : Nonempty Θ₀ := hΘ₀
      have : Nonempty Θ := ⟨hΘ₀.some.1⟩
      have hop0 : Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ₀ ↦
          MeasureTheory.boundedLipDist
            ((P θ.1).map (fun ω ↦ ghcmOpStat (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω)))
            (hilbertGaussian 0 (ghcmPopCov (P θ.1) (ε θ.1) (ξ θ.1)).op))) atTop (𝓝 0) := by
        refine squeeze_zero
          (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact boundedLipDist_nonneg _ _))
          (fun n ↦ csSup_le (Set.range_nonempty _) ?_) hop_norm
        rintro _ ⟨θ, rfl⟩
        have hbdd : BddAbove (Set.range fun θ' : Θ ↦
            MeasureTheory.boundedLipDist ((P θ').map (T_tilde n θ'))
              (hilbertGaussian 0 (C_cent θ').op)) :=
          ⟨2, by
            rintro _ ⟨θ', rfl⟩
            have hprob1 : IsProbabilityMeasure ((P θ').map (T_tilde n θ')) :=
              isProbabilityMeasure_map_any _ _
            exact boundedLipDist_le_two ⟨_, hprob1⟩ ⟨_, inferInstance⟩⟩
        have hT0_fn : T_tilde n θ.1 =
            fun ω ↦ ghcmOpStat (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω) :=
          funext (hT0_eq n θ)
        simpa only [hT0_fn, hC0_eq θ] using le_csSup hbdd ⟨θ.1, rfl⟩
      have hcov0 : UniformlyConvergesInProb (fun θ : Θ₀ ↦ P θ.1)
          (fun n θ ω ↦ ghcmEmpCov (ε_hat n θ.1 · ω) (ξ_hat n θ.1 · ω))
          (fun θ _ ↦ ghcmPopCov (P θ.1) (ε θ.1) (ξ θ.1)) := by
        rw [prop8_uniform_conv_prob_seq_iff] at hcov_cons ⊢
        intro θ_seq ε_p hε_p
        simpa only [hC0_eq] using hcov_cons (fun n ↦ (θ_seq n).1) ε_p hε_p
      have htail0 : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ₀ ↦
          ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
            ∫ ω, ⟪b_X p.1.1, ε θ.1 ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ.1 ω⟫_ℝ ^ 2 ∂P θ.1))
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ Real.sSup_nonneg (by
            rintro _ ⟨_, rfl⟩
            exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
              (sq_nonneg _)))
          (fun K ↦ csSup_le (Set.range_nonempty _) ?_) hcond_iv
        rintro _ ⟨θ, rfl⟩
        have hb : BddAbove (Set.range fun θ' : Θ ↦
            ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
              ∫ ω, ⟪b_X p.1.1, ε θ' ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ' ω⟫_ℝ ^ 2 ∂P θ') := by
          refine ⟨1 + K_mom, ?_⟩
          rintro _ ⟨θ', rfl⟩
          exact tsum_double_basis_le_one_add emb_X b_X emb_Y b_Y (hε_m θ') (hξ_m θ') (hW_lp2 θ')
            hη hK_mom (hint_mom θ') (hmom_high θ') K
        exact le_csSup hb ⟨θ.1, rfl⟩
      exact ghcm_uniform_level_of_asymptotic_normality_and_cov (fun θ : Θ₀ ↦ P θ.1)
        emb_X b_X emb_Y b_Y (fun θ ↦ (hε_m θ.1).stronglyMeasurable)
        (fun θ ↦ (hξ_m θ.1).stronglyMeasurable) (fun n θ i ↦ hε_hat_m n θ.1 i)
        (fun n θ i ↦ hξ_hat_m n θ.1 i) hK_zero hη hK_mom hc_op_pos (fun θ ↦ hint_mom θ.1)
        (fun θ ↦ hmom_high θ.1) htail0 (fun θ ↦ by rw [← hC0_eq θ]; exact heq14_cent θ.1)
        hop0 hcov0 hα0 hα1
    · have : IsEmpty Θ₀ := not_nonempty_iff.mp hΘ₀
      simp [Set.range_eq_empty]
  exact ⟨hop_norm, hcov_cons, hpart_i, fun hα0 hαβ hβ1 ↦
    ghcm_uniform_power_of_asymptotic_normality_and_cov P emb_X b_X emb_Y b_Y
      (fun θ ↦ (hε_m θ).stronglyMeasurable) (fun θ ↦ (hξ_m θ).stronglyMeasurable)
      hε_hat_m hξ_hat_m hη hK_mom hc_op_pos hint_mom hmom_high hcond_iv heq14_cent
      hop_norm hcov_cons hα0 hαβ hβ1⟩

end UniformPowerAndTheorem4

end Papers.arxiv_2101_07108
