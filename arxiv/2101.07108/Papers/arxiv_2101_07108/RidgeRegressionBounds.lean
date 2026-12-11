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

public import Papers.arxiv_2101_07108.RidgeRegressionConditionalMSPE

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import PaperLib.Analysis.Matrix.WielandtMirsky
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Koltchinskii's Truncated Eigenvalue Bound and GCV Ridge MSPE Bound (§C.4: Lemmas 18–19)

Formalization of **Lemma 18 (`lem:koltchinskii`, `article.tex:3455–3559`)** and **Lemma 19
(`lem:regression-gamma-hat-upper-bound`, `article.tex:3564–3597`)** of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Lemma 18: Koltchinskii's Expected Truncated Eigenvalue Bound (`article.tex:3455–3559`) -/

section Lemma18

private lemma multiset_sum_map_eq_filter {L : Multiset ℝ} {g : ℝ → ℝ} (p : ℝ → Prop)
    [DecidablePred p] (hp : ∀ x, ¬ p x → g x = 0) :
    (L.map g).sum = ((L.filter p).map g).sum := by
  refine Multiset.induction_on L (by simp) fun a s ih ↦ ?_
  by_cases ha : p a
  · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos _ ha,
      Multiset.map_cons, Multiset.sum_cons, ih]
  · rw [Multiset.map_cons, Multiset.sum_cons, hp a ha, zero_add,
      Multiset.filter_cons_of_neg _ ha, ih]

theorem sum_min_gramEig_mul_transpose_eq {n d : ℕ} (Φ : Matrix (Fin n) (Fin d) ℝ)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ∑ i : Fin n, min (gramEig (c • (Φ * Φᵀ)) i) r =
      ∑ j : Fin d, min (gramEig (c • (Φᵀ * Φ)) j) r := by
  open Classical in
  let M : Matrix (Fin n) (Fin d) ℝ := Real.sqrt c • Φ
  have hΦ_ct : Φᴴ = Φᵀ := by ext i j; simp
  have hMMt : M * Mᴴ = c • (Φ * Φᵀ) := by
    dsimp only [M]
    rw [conjTranspose_smul, star_trivial, hΦ_ct, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hc]
  have hMtM : Mᴴ * M = c • (Φᵀ * Φ) := by
    dsimp only [M]
    rw [conjTranspose_smul, star_trivial, hΦ_ct, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hc]
  have h1_psd : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have h2_psd : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  rw [← hMMt, ← hMtM]
  let g : ℝ → ℝ := fun x ↦ min (max x 0) r
  have hg0 : ∀ x : ℝ, ¬ (x ≠ 0) → g x = 0 := fun x hx ↦ by
    rw [not_not.1 hx]; simp [g, hr]
  have hlhs : (∑ i : Fin n, min (gramEig (M * Mᴴ) i) r) =
      ∑ i : Fin n, g ((isHermitian_mul_conjTranspose_self M).eigenvalues i) := by
    simp_rw [gramEig_eq_eigenvalues₀ h1_psd]
    have h1 := (sum_eigenvalues_eq_sum_eigenvalues₀ h1_psd.isHermitian g).symm
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    dsimp only [g]
    rw [max_eq_left (h1_psd.eigenvalues₀_nonneg _)]
  have hrhs : (∑ j : Fin d, min (gramEig (Mᴴ * M) j) r) =
      ∑ j : Fin d, g ((isHermitian_conjTranspose_mul_self M).eigenvalues j) := by
    simp_rw [gramEig_eq_eigenvalues₀ h2_psd]
    have h2 := (sum_eigenvalues_eq_sum_eigenvalues₀ h2_psd.isHermitian g).symm
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h2
    dsimp only [g]
    rw [max_eq_left (h2_psd.eigenvalues₀_nonneg _)]
  have hmap1 : Finset.univ.val.map
        (fun i ↦ g ((isHermitian_mul_conjTranspose_self M).eigenvalues i)) =
      (Finset.univ.val.map (isHermitian_mul_conjTranspose_self M).eigenvalues).map g := by
    simp [Function.comp_def]
  have hmap2 : Finset.univ.val.map
        (fun j ↦ g ((isHermitian_conjTranspose_mul_self M).eigenvalues j)) =
      (Finset.univ.val.map (isHermitian_conjTranspose_mul_self M).eigenvalues).map g := by
    simp [Function.comp_def]
  rw [hlhs, hrhs, Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, hmap1, hmap2,
    multiset_sum_map_eq_filter (· ≠ 0) hg0,
    multiset_sum_map_eq_filter (L := Finset.univ.val.map
      (isHermitian_conjTranspose_mul_self M).eigenvalues) (· ≠ 0) hg0,
    Matrix.filter_map_eigenvalues_conjTranspose_mul_self M]

private lemma sum_gramEig_diagonal {d : ℕ} {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) (φ : ℝ → ℝ) :
    ∑ i : Fin d, φ (gramEig (Matrix.diagonal v) i) = ∑ j : Fin d, φ (v j) := by
  have hD : (Matrix.diagonal v).PosSemidef := PosSemidef.diagonal hv
  let σ : Fin d ≃ Fin d := Tuple.sort (fun j ↦ OrderDual.toDual (v j))
  let e_card : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let hsymD := isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian
  let b0 : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  let w : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)) :=
    b0.reindex (e_card.trans σ).symm
  have hb0_eig : ∀ j : Fin d,
      (Matrix.diagonal v).toEuclideanLin (b0 j) = (v j) • b0 j := fun j ↦ by
    apply PiLp.ext; intro l
    by_cases hlj : l = j
    · subst hlj
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    · have h0 : (b0 j).ofLp l = 0 := by
        simp [b0, EuclideanSpace.basisFun_apply, hlj]
      change ((Matrix.diagonal v) *ᵥ (b0 j).ofLp) l = v j * (b0 j).ofLp l
      rw [Matrix.mulVec_diagonal, h0, mul_zero, mul_zero]
  have hwc : ∀ idx : Fin (Fintype.card (Fin d)),
      (Matrix.diagonal v).toEuclideanLin (w idx) =
        ((v (σ (e_card idx)) : ℝ) : ℝ) • w idx := fun idx ↦ by
    have hw_apply : w idx = b0 (σ (e_card idx)) := by
      dsimp only [w]
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply]
    rw [hw_apply, hb0_eig]
  have hant : Antitone (fun idx : Fin (Fintype.card (Fin d)) ↦ v (σ (e_card idx))) := by
    intro a b hab
    have h1 : e_card a ≤ e_card b := hab
    exact Tuple.monotone_sort (fun j ↦ OrderDual.toDual (v j)) h1
  have heq := hsymD.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hant hwc
  have hpt : ∀ i : Fin d, gramEig (Matrix.diagonal v) i = v (σ i) := fun i ↦ by
    rw [gramEig_eq_eigenvalues₀ hD i]
    have h2 := congrFun heq (Fin.cast (Fintype.card_fin d).symm i)
    dsimp only [e_card] at h2
    exact h2
  simp_rw [hpt]
  exact σ.sum_comp (fun j ↦ φ (v j))

private lemma concaveOn_psd_sum_min_gramEig (d : ℕ) (r : ℝ) :
    ConcaveOn ℝ {A : Fin d → Fin d → ℝ | (Matrix.of A).PosSemidef}
      (fun A ↦ ∑ k : Fin d, min (gramEig (Matrix.of A) k) r) := by
  let S_psd : Set (Fin d → Fin d → ℝ) := {A | (Matrix.of A).PosSemidef}
  have hconv : Convex ℝ S_psd := fun A hA B hB a b ha hb _ ↦ by
    change (a • Matrix.of A + b • Matrix.of B).PosSemidef
    exact (hA.smul ha).add (hB.smul hb)
  refine ⟨hconv, fun A hA B hB a b ha hb hab ↦ ?_⟩
  let MA : Matrix (Fin d) (Fin d) ℝ := a • Matrix.of A
  let MB : Matrix (Fin d) (Fin d) ℝ := b • Matrix.of B
  have hMA : MA.PosSemidef := hA.smul ha
  have hMB : MB.PosSemidef := hB.smul hb
  have hMC : (MA + MB).PosSemidef := hMA.add hMB
  have hmin_id : ∀ x : ℝ, min x r = x - max (x - r) 0 := fun x ↦ by
    rcases le_total x r with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.2 hle), sub_zero]
    · rw [min_eq_right hge, max_eq_left (sub_nonneg.2 hge)]; ring
  have hsum_eig_trace : ∀ {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef),
      ∑ k : Fin d, gramEig M k = M.trace := fun {M} hM ↦ by
    simp_rw [gramEig_eq_eigenvalues₀ hM]
    have h1 := sum_eigenvalues_eq_sum_eigenvalues₀ hM.isHermitian id
    dsimp only [id_eq] at h1
    rw [← h1]
    have htr := hM.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using htr.symm
  have hlidskii_pos_part :
      (∑ k : Fin d, max (gramEig (MA + MB) k - r) 0) ≤
        a * (∑ k : Fin d, max (gramEig (Matrix.of A) k - r) 0) +
          b * (∑ k : Fin d, max (gramEig (Matrix.of B) k - r) 0) := by
    let S_pos := Finset.univ.filter (fun k : Fin d ↦ r < gramEig (MA + MB) k)
    let m := S_pos.card
    have hm_le : m ≤ d := (Finset.card_le_univ S_pos).trans_eq (Fintype.card_fin d)
    have hS_eq : S_pos = Finset.univ.filter (fun k : Fin d ↦ k.1 < m) :=
      antitone_filter_gt_eq_lt_card (gramEig_antitone (MA + MB)) r
    have hlhs_eq : (∑ k : Fin d, max (gramEig (MA + MB) k - r) 0) =
        (∑ k ∈ S_pos, gramEig (MA + MB) k) - (m : ℝ) * r := by
      have h1 : (∑ k : Fin d, max (gramEig (MA + MB) k - r) 0) =
          ∑ k ∈ S_pos, (gramEig (MA + MB) k - r) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin d ↦ r < gramEig (MA + MB) k)]
        have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ r < gramEig (MA + MB) k),
            max (gramEig (MA + MB) k - r) 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            max_eq_right (sub_nonpos.2 (not_lt.1 (Finset.mem_filter.1 hk).2))
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦
          max_eq_left (sub_nonneg.2 (Finset.mem_filter.1 hk).2.le)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    let idx : Fin m → Fin (Fintype.card (Fin d)) :=
      fun u ↦ ⟨u.1, u.2.trans_le (hm_le.trans_eq (Fintype.card_fin d).symm)⟩
    have hidx_strict : StrictMono idx := fun u₁ u₂ h ↦ h
    have hlid := hMA.isHermitian.sum_eigenvalues₀_add_le_sum_add hMB.isHermitian hidx_strict
    have hsum_idx_eq : ∀ {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef),
        ∑ u : Fin m, hM.isHermitian.eigenvalues₀ (idx u) = ∑ k ∈ S_pos, gramEig M k :=
      fun {M} hM ↦ by
        rw [hS_eq]
        let f : Fin m → Fin d := fun u ↦ ⟨u.1, u.2.trans_le hm_le⟩
        have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
          Fin.ext (congrArg (fun v : Fin d ↦ v.1) h)
        have himg : Finset.univ.image f = Finset.univ.filter (fun k : Fin d ↦ k.1 < m) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩⟩
        rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [gramEig_eq_eigenvalues₀ hM]
        rfl
    have hsum_j_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ (j : ℕ) < m),
          hMB.isHermitian.eigenvalues₀ j) = ∑ k ∈ S_pos, gramEig MB k := by
      rw [← hsum_idx_eq hMB]
      have himg : Finset.univ.image idx =
          Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ (j : ℕ) < m) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩
      rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ hidx_strict.injective h]
    rw [hsum_idx_eq hMC, hsum_idx_eq hMA, hsum_j_eq] at hlid
    have ha_max : (∑ k ∈ S_pos, (gramEig MA k - a * r)) ≤
        a * ∑ k : Fin d, max (gramEig (Matrix.of A) k - r) 0 := by
      calc (∑ k ∈ S_pos, (gramEig MA k - a * r))
          ≤ ∑ k : Fin d, max (gramEig MA k - a * r) 0 :=
            (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _)
        _ = a * ∑ k : Fin d, max (gramEig (Matrix.of A) k - r) 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc max (gramEig MA k - a * r) 0
                = max (a * (gramEig (Matrix.of A) k - r)) (a * 0) := by
                  rw [gramEig_smul_of_posSemidef hA ha k]; congr 1 <;> ring
              _ = a * max (gramEig (Matrix.of A) k - r) 0 :=
                  (mul_max_of_nonneg _ _ ha).symm
    have hb_max : (∑ k ∈ S_pos, (gramEig MB k - b * r)) ≤
        b * ∑ k : Fin d, max (gramEig (Matrix.of B) k - r) 0 := by
      calc (∑ k ∈ S_pos, (gramEig MB k - b * r))
          ≤ ∑ k : Fin d, max (gramEig MB k - b * r) 0 :=
            (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _)
        _ = b * ∑ k : Fin d, max (gramEig (Matrix.of B) k - r) 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc max (gramEig MB k - b * r) 0
                = max (b * (gramEig (Matrix.of B) k - r)) (b * 0) := by
                  rw [gramEig_smul_of_posSemidef hB hb k]; congr 1 <;> ring
              _ = b * max (gramEig (Matrix.of B) k - r) 0 :=
                  (mul_max_of_nonneg _ _ hb).symm
    have hsub_A : (∑ k ∈ S_pos, (gramEig MA k - a * r)) =
        (∑ k ∈ S_pos, gramEig MA k) - (m : ℝ) * (a * r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsub_B : (∑ k ∈ S_pos, (gramEig MB k - b * r)) =
        (∑ k ∈ S_pos, gramEig MB k) - (m : ℝ) * (b * r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hab_r : (m : ℝ) * (a * r) + (m : ℝ) * (b * r) = (m : ℝ) * r := by
      calc (m : ℝ) * (a * r) + (m : ℝ) * (b * r) = (m : ℝ) * ((a + b) * r) := by ring
        _ = (m : ℝ) * r := by rw [hab, one_mul]
    linarith
  have hrewrite : ∀ {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef),
      ∑ k : Fin d, min (gramEig M k) r = M.trace - ∑ k : Fin d, max (gramEig M k - r) 0 :=
    fun {M} hM ↦ by
      simp_rw [hmin_id]
      rw [Finset.sum_sub_distrib, hsum_eig_trace hM]
  change a * (∑ k : Fin d, min (gramEig (Matrix.of A) k) r) +
      b * (∑ k : Fin d, min (gramEig (Matrix.of B) k) r) ≤
    ∑ k : Fin d, min (gramEig (MA + MB) k) r
  rw [hrewrite hA, hrewrite hB, hrewrite hMC]
  have htr_lin : (MA + MB).trace = a * (Matrix.of A).trace + b * (Matrix.of B).trace := by
    dsimp only [MA, MB]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  linarith

private lemma isClosed_psd_pi (d : ℕ) :
    IsClosed {A : Fin d → Fin d → ℝ | (Matrix.of A).PosSemidef} := by
  have heq : {A : Fin d → Fin d → ℝ | (Matrix.of A).PosSemidef} =
      (⋂ j : Fin d, ⋂ l : Fin d, {A : Fin d → Fin d → ℝ | A l j = A j l}) ∩
        (⋂ v : Fin d → ℝ,
          {A : Fin d → Fin d → ℝ | 0 ≤ ∑ j : Fin d, v j * ∑ l : Fin d, A j l * v l}) := by
    ext A
    simp only [Set.mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec, IsHermitian,
      Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j l ↦ ?_, fun v ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, fun v ↦ ?_⟩⟩
    · have h := congrFun (congrFun h1 j) l
      simpa [Matrix.of_apply] using h
    · simpa [star_trivial, dotProduct, mulVec] using h2 v
    · ext j l; simpa [Matrix.of_apply] using h1 j l
    · simpa [star_trivial, dotProduct, mulVec] using h2 v
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_iInter fun l ↦ ?_)
    (isClosed_iInter fun v ↦ ?_)
  · exact isClosed_eq ((continuous_apply j).comp (continuous_apply l))
      ((continuous_apply l).comp (continuous_apply j))
  · refine isClosed_le continuous_const (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_finsetSum _ fun l _ ↦ ?_))
    have hjc : Continuous (fun A : Fin d → Fin d → ℝ ↦ A j) := continuous_apply j
    exact ((continuous_apply l).comp hjc).mul continuous_const

open Classical in
private lemma covOp_eigenvalues_nonneg_and_hasSum {Ω κ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX_lp2 : MemLp X 2 P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (b : HilbertBasis κ ℝ H) {μ : κ → ℝ}
    (hcoveig : ∀ k : κ, covOp P X (b k) = (μ k) • b k) :
    (∀ k l : κ, ∫ ω, ⟪X ω, b k⟫_ℝ * ⟪X ω, b l⟫_ℝ ∂P = if k = l then μ k else 0) ∧
    (∀ k : κ, 0 ≤ μ k) ∧
    HasSum μ (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  have : Countable κ := countable_hilbertBasis_index b
  have hinner_cov : ∀ k l : κ,
      ∫ ω, ⟪X ω, b k⟫_ℝ * ⟪X ω, b l⟫_ℝ ∂P = if k = l then μ k else 0 := fun k l ↦ by
    have h1 := inner_crossCovOp hX_lp2 hX_lp2 (b l) (b k)
    rw [hX_mean] at h1
    simp only [sub_zero] at h1
    have hcomm : (∫ ω, ⟪X ω, b l⟫_ℝ * ⟪X ω, b k⟫_ℝ ∂P) =
        ∫ ω, ⟪X ω, b k⟫_ℝ * ⟪X ω, b l⟫_ℝ ∂P :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← hcomm, ← h1]
    change ⟪covOp P X (b k), b l⟫_ℝ = if k = l then μ k else 0
    rw [hcoveig k, inner_smul_left, RCLike.conj_to_real]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
    · simp only [hkl, ↓reduceIte, orthonormal_iff_ite.1 b.orthonormal k l, mul_zero]
  have hμ_nn : ∀ k : κ, 0 ≤ μ k := fun k ↦ by
    have hdiag := hinner_cov k k
    simp only [↓reduceIte, ← sq] at hdiag
    rw [← hdiag]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hparseval : ∀ ω, HasSum (fun k : κ ↦ ⟪X ω, b k⟫_ℝ ^ 2) (‖X ω‖ ^ 2) := fun ω ↦ by
    simpa only [real_inner_comm (X ω) (b _), ← sq, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner (X ω) (X ω)
  have hX2_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX_lp2.integrable_norm_pow (by norm_num)
  have hk_int : ∀ k : κ, Integrable (fun ω ↦ ⟪X ω, b k⟫_ℝ ^ 2) P := fun k ↦
    ((innerSLFlip ℝ (b k)).comp_memLp' hX_lp2).integrable_sq
  have henn_eq : (∑' k : κ, ENNReal.ofReal (μ k)) = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
    have hlin_k : ∀ k : κ, ENNReal.ofReal (μ k) = ∫⁻ ω, ENNReal.ofReal (⟪X ω, b k⟫_ℝ ^ 2) ∂P :=
      fun k ↦ by
        have hdiag := hinner_cov k k
        simp only [↓reduceIte, ← sq] at hdiag
        rw [← hdiag, ofReal_integral_eq_lintegral_ofReal (hk_int k)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    simp_rw [hlin_k]
    rw [← lintegral_tsum fun k ↦ (hk_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hX2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← (hparseval ω).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hparseval ω).summable]
  have hsum_μ : Summable μ := by
    have hs := ENNReal.summable_toReal (henn_eq.symm ▸ ENNReal.ofReal_ne_top)
    exact hs.congr fun k ↦ ENNReal.toReal_ofReal (hμ_nn k)
  have htsum_eq : (∑' k : κ, μ k) = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    have h1 : ENNReal.ofReal (∑' k : κ, μ k) = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hμ_nn hsum_μ, henn_eq]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hμ_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
  exact ⟨hinner_cov, hμ_nn, htsum_eq ▸ hsum_μ.hasSum⟩

private noncomputable def finsetBasisVec {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis κ ℝ H) (s : Finset κ) (j : Fin s.card) : H :=
  b ((Finset.equivFin s).symm j)

private def projCoordMat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n d : ℕ} (v : Fin d → H) (x : Fin n → H) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ⟪x i, v j⟫_ℝ

private noncomputable def orthComplProj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ∑ j : Fin d, InnerProductSpace.rankOne ℝ (v j) (v j)

private lemma koltchinskii_proj_weyl_le {Ω κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis κ ℝ H) (s : Finset κ)
    {n : ℕ} (hn_pos : 0 < n) (X_seq : Fin n → Ω → H)
    {r : ℝ} (hr : 0 ≤ r) :
    (∀ x : H, ‖orthComplProj (finsetBasisVec b s) x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j : Fin s.card, ⟪x, finsetBasisVec b s j⟫_ℝ ^ 2) ∧
    (∀ ω : Ω,
      (∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r) ≤
        (∑ j : Fin s.card,
          min (gramEig ((n : ℝ)⁻¹ •
            ((projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))ᵀ *
              projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))) j) r) +
          ∑ i : Fin n, ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2) := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  let e_s : Fin s.card ≃ s := (Finset.equivFin s).symm
  let v : Fin s.card → H := finsetBasisVec b s
  let P_s : H →L[ℝ] H := ∑ j : Fin s.card, InnerProductSpace.rankOne ℝ (v j) (v j)
  have hQ_def : orthComplProj v = ContinuousLinearMap.id ℝ H - P_s := rfl
  have hv_norm : ∀ j : Fin s.card, ‖v j‖ = 1 := fun j ↦ b.orthonormal.1 (e_s j)
  have hv_orth : ∀ {l j : Fin s.card}, l ≠ j → ⟪v l, v j⟫_ℝ = 0 := fun {l j} hlj ↦
    b.orthonormal.2 fun h ↦ hlj (e_s.injective (Subtype.ext h))
  have hPs_inner : ∀ x y : H,
      ⟪P_s x, P_s y⟫_ℝ = ∑ j : Fin s.card, ⟪x, v j⟫_ℝ * ⟪y, v j⟫_ℝ := fun x y ↦ by
    dsimp only [P_s]
    simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, hv_norm j, one_pow, mul_one,
        real_inner_comm x (v j), real_inner_comm y (v j), mul_comm]
    · intro l _ hlj; simp [hv_orth hlj]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  have hQs_orth : ∀ x y : H,
      ⟪x, y⟫_ℝ = ⟪P_s x, P_s y⟫_ℝ + ⟪orthComplProj v x, orthComplProj v y⟫_ℝ := fun x y ↦ by
    have hQP : ∀ u w : H, ⟪orthComplProj v u, P_s w⟫_ℝ = 0 := fun u w ↦ by
      rw [hQ_def, sub_apply, id_apply, inner_sub_left, hPs_inner]
      have huP : ⟪u, P_s w⟫_ℝ = ∑ j : Fin s.card, ⟪u, v j⟫_ℝ * ⟪w, v j⟫_ℝ := by
        dsimp only [P_s]
        simp only [FunLike.coe_sum, Finset.sum_apply,
          InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm (v j) w, mul_comm]
      rw [huP, sub_self]
    have hx_split : x = P_s x + orthComplProj v x := by rw [hQ_def]; simp
    have hy_split : y = P_s y + orthComplProj v y := by rw [hQ_def]; simp
    nth_rw 1 [hx_split, hy_split]
    rw [inner_add_left, inner_add_right, inner_add_right, hQP x y,
      real_inner_comm (orthComplProj v y) (P_s x), hQP y x]
    ring
  have hpyth : ∀ x : H, ‖orthComplProj v x‖ ^ 2 = ‖x‖ ^ 2 - ∑ j : Fin s.card, ⟪x, v j⟫_ℝ ^ 2 :=
    fun x ↦ by
      have h1 := hQs_orth x x
      simp only [real_inner_self_eq_norm_sq, hPs_inner x x, ← sq] at h1
      linarith
  have hgram_split : ∀ ω,
      normGramMatrix (fun i ↦ X_seq i ω) =
        (n : ℝ)⁻¹ •
          (projCoordMat v (fun i ↦ X_seq i ω) * (projCoordMat v (fun i ↦ X_seq i ω))ᵀ) +
          normGramMatrix (fun i ↦ orthComplProj v (X_seq i ω)) := fun ω ↦ by
    ext p q
    simp only [normGramMatrix, projCoordMat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hQs_orth (X_seq p ω) (X_seq q ω), hPs_inner, mul_add]
  refine ⟨hpyth, fun ω ↦ ?_⟩
  let Φ_ω := projCoordMat v (fun i ↦ X_seq i ω)
  let A_ω : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • (Φ_ω * Φ_ωᵀ)
  let R_ω : Matrix (Fin n) (Fin n) ℝ := normGramMatrix (fun i ↦ orthComplProj v (X_seq i ω))
  have hA_psd : A_ω.PosSemidef :=
    (posSemidef_self_mul_conjTranspose Φ_ω).smul (by positivity)
  have hR_psd : R_ω.PosSemidef := normGramMatrix_posSemidef _
  have htr_R : R_ω.trace = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖orthComplProj v (X_seq i ω)‖ ^ 2 := by
    simp only [R_ω, Matrix.trace, Matrix.diag, normGramMatrix, real_inner_self_eq_norm_sq,
      div_eq_inv_mul, ← Finset.mul_sum]
  have hR0_le : gramEig R_ω ⟨0, hn_pos⟩ ≤ R_ω.trace := by
    have htr_sum : ∑ i : Fin n, gramEig R_ω i = R_ω.trace := by
      simp_rw [gramEig_eq_eigenvalues₀ hR_psd]
      have h1 := sum_eigenvalues_eq_sum_eigenvalues₀ hR_psd.isHermitian id
      dsimp only [id_eq] at h1
      rw [← h1]
      simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using
        (hR_psd.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1).symm
    rw [← htr_sum]
    exact Finset.single_le_sum (fun i _ ↦ gramEig_nonneg R_ω i)
      (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))
  have heig_weyl : ∀ i : Fin n,
      min (gramEig (A_ω + R_ω) i) r ≤ min (gramEig A_ω i) r + R_ω.trace := fun i ↦ by
    let k_i := Fin.cast (Fintype.card_fin n).symm i
    let z_0 := Fin.cast (Fintype.card_fin n).symm ⟨0, hn_pos⟩
    have hk0 : (k_i : ℕ) + (z_0 : ℕ) ≤ (k_i : ℕ) := by simp [z_0]
    have hw := hA_psd.isHermitian.eigenvalues₀_add_le hR_psd.isHermitian hk0
    have h1 : gramEig (A_ω + R_ω) i ≤ gramEig A_ω i + gramEig R_ω ⟨0, hn_pos⟩ := by
      rw [gramEig_eq_eigenvalues₀ (hA_psd.add hR_psd), gramEig_eq_eigenvalues₀ hA_psd,
        gramEig_eq_eigenvalues₀ hR_psd]
      exact hw
    have h2 : gramEig (A_ω + R_ω) i ≤ gramEig A_ω i + R_ω.trace := by linarith
    rcases le_total (gramEig A_ω i) r with hle | hge
    · exact (min_le_left _ _).trans (by rw [min_eq_left hle]; exact h2)
    · exact (min_le_right _ _).trans (by rw [min_eq_right hge]; linarith [hR_psd.trace_nonneg])
  calc (∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r)
      = ∑ i : Fin n, min (gramEig (A_ω + R_ω) i) r := by simp_rw [hgram_split ω]; rfl
    _ ≤ ∑ i : Fin n, (min (gramEig A_ω i) r + R_ω.trace) :=
        Finset.sum_le_sum fun i _ ↦ heig_weyl i
    _ = (∑ i : Fin n, min (gramEig A_ω i) r) + (n : ℝ) * R_ω.trace := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (∑ j : Fin s.card, min (gramEig ((n : ℝ)⁻¹ • (Φ_ωᵀ * Φ_ω)) j) r) +
          ∑ i : Fin n, ‖orthComplProj v (X_seq i ω)‖ ^ 2 := by
        rw [sum_min_gramEig_mul_transpose_eq Φ_ω (by positivity) hr, htr_R,
          mul_inv_cancel_left₀ hn_real.ne']

open Classical in
private lemma koltchinskii_finite_proj_jensen_le {Ω κ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (b : HilbertBasis κ ℝ H) {μ : κ → ℝ}
    (hinner_cov : ∀ k l : κ, ∫ ω, ⟪X ω, b k⟫_ℝ * ⟪X ω, b l⟫_ℝ ∂P = if k = l then μ k else 0)
    (hμ_nn : ∀ k : κ, 0 ≤ μ k)
    {n : ℕ} (hn_pos : 0 < n) {X_seq : Fin n → Ω → H}
    (hXi_lp2 : ∀ i : Fin n, MemLp (X_seq i) 2 P)
    (hident : ∀ i : Fin n, IdentDistrib (X_seq i) X P P)
    {r : ℝ} (hr : 0 ≤ r) (hsum_min : Summable (fun k : κ ↦ min (μ k) r))
    (s : Finset κ) :
    Integrable (fun ω ↦ ∑ j : Fin s.card,
      min (gramEig ((n : ℝ)⁻¹ •
        ((projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))ᵀ *
          projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))) j) r) P ∧
    (∫ ω, (∑ j : Fin s.card,
      min (gramEig ((n : ℝ)⁻¹ •
        ((projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))ᵀ *
          projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))) j) r) ∂P) ≤
      ∑' k : κ, min (μ k) r := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  let d := s.card
  let e_s : Fin d ≃ s := (Finset.equivFin s).symm
  let F : Ω → (Fin d → Fin d → ℝ) := fun ω j l ↦
    ((n : ℝ)⁻¹ •
      ((projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))ᵀ *
        projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω))) j l
  let g_r : (Fin d → Fin d → ℝ) → ℝ :=
    fun A ↦ ∑ k : Fin d, min (gramEig (Matrix.of A) k) r
  have hg_cont : Continuous g_r :=
    continuous_finsetSum _ fun k _ ↦
      ((continuous_gramEig k).comp
        (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))).min
        continuous_const
  have hi_prod_int : ∀ (i : Fin n) (j l : Fin d),
      Integrable (fun ω ↦ ⟪X_seq i ω, b (e_s j)⟫_ℝ * ⟪X_seq i ω, b (e_s l)⟫_ℝ) P :=
    fun i j l ↦
      (((innerSLFlip ℝ (b (e_s j))).comp_memLp' (hXi_lp2 i)).integrable_mul
        ((innerSLFlip ℝ (b (e_s l))).comp_memLp' (hXi_lp2 i)))
  have hF_fn : ∀ j l : Fin d, (fun ω ↦ F ω j l) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X_seq i ω, b (e_s j)⟫_ℝ * ⟪X_seq i ω, b (e_s l)⟫_ℝ :=
    fun j l ↦ by
      ext ω
      simp only [F, projCoordMat, finsetBasisVec, e_s, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hF_entry_int : ∀ j l : Fin d, Integrable (fun ω ↦ F ω j l) P := fun j l ↦ by
    rw [hF_fn j l]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hi_prod_int i j l).const_mul _
  have hF_int : Integrable F P := by
    let basisMat : Fin d → Fin d → (Fin d → Fin d → ℝ) :=
      fun j l j' l' ↦ if j' = j ∧ l' = l then 1 else 0
    have hF_sum : F = fun ω ↦ ∑ j : Fin d, ∑ l : Fin d, (F ω j l) • basisMat j l := by
      ext ω j' l'
      simp only [Finset.sum_apply, Pi.smul_apply, basisMat, smul_eq_mul]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single l']
        · simp
        · intro l _ hll'; simp [hll'.symm]
        · intro hnot; exact (hnot (Finset.mem_univ l')).elim
      · intro j _ hjj'
        exact Finset.sum_eq_zero fun l _ ↦ by simp [hjj'.symm]
      · intro hnot; exact (hnot (Finset.mem_univ j')).elim
    rw [hF_sum]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ (hF_entry_int j l).smul_const (basisMat j l)
  have hgF_int : Integrable (g_r ∘ F) P := by
    refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hF_int.aestronglyMeasurable)
      ((d : ℝ) * r) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, g_r]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      le_min (gramEig_nonneg _ k) hr)]
    calc (∑ k : Fin d, min (gramEig (Matrix.of (F ω)) k) r)
        ≤ ∑ _k : Fin d, r := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (d : ℝ) * r := by simp
  have hF_psd : ∀ᵐ ω ∂P, F ω ∈ {A : Fin d → Fin d → ℝ | (Matrix.of A).PosSemidef} :=
    Eventually.of_forall fun ω ↦ by
      let M_ω := projCoordMat (finsetBasisVec b s) (fun i ↦ X_seq i ω)
      have hct : M_ωᵀ = M_ωᴴ := by ext i j; simp
      change ((n : ℝ)⁻¹ • (M_ωᵀ * M_ω)).PosSemidef
      rw [hct]
      exact (posSemidef_conjTranspose_mul_self M_ω).smul (by positivity)
  have hjensen : (∫ ω, g_r (F ω) ∂P) ≤ g_r (∫ ω, F ω ∂P) := by
    have hav := (concaveOn_psd_sum_min_gramEig d r).le_map_average hg_cont.continuousOn
      (isClosed_psd_pi d) hF_psd hF_int hgF_int
    simpa only [average_eq_integral] using hav
  have hint_F_fn : (∫ ω, F ω ∂P) = fun j l : Fin d ↦ if j = l then μ (e_s j) else 0 := by
    funext j l
    let proj_j : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj j
    let proj_l : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj l
    let proj_jl : (Fin d → Fin d → ℝ) →L[ℝ] ℝ := proj_l.comp proj_j
    have hproj : (∫ ω, F ω ∂P) j l = ∫ ω, F ω j l ∂P := by
      simpa [proj_jl, proj_j, proj_l] using (proj_jl.integral_comp_comm hF_int).symm
    rw [hproj, hF_fn j l, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hi_prod_int i j l]
    have hi_eq : ∀ i : Fin n,
        (∫ ω, ⟪X_seq i ω, b (e_s j)⟫_ℝ * ⟪X_seq i ω, b (e_s l)⟫_ℝ ∂P) =
          if j = l then μ (e_s j) else 0 := fun i ↦ by
      have hid_eq :
          (∫ x, ⟪X_seq i x, b (e_s j)⟫_ℝ * ⟪X_seq i x, b (e_s l)⟫_ℝ ∂P) =
            ∫ x, ⟪X x, b (e_s j)⟫_ℝ * ⟪X x, b (e_s l)⟫_ℝ ∂P :=
        ((hident i).comp
          (((innerSLFlip ℝ (b (e_s j))).continuous.mul
            (innerSLFlip ℝ (b (e_s l))).continuous).measurable)).integral_eq
      rw [hid_eq, hinner_cov (e_s j) (e_s l)]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hne : (e_s j : κ) ≠ (e_s l : κ) :=
          fun h ↦ hjl (e_s.injective (Subtype.ext h))
        simp [hjl, hne]
    simp_rw [hi_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_real.ne']
  have hint_F_eq : Matrix.of (∫ ω, F ω ∂P) = Matrix.diagonal (fun j : Fin d ↦ μ (e_s j)) := by
    rw [hint_F_fn]; rfl
  have hg_diag : g_r (∫ ω, F ω ∂P) ≤ ∑' k : κ, min (μ k) r := by
    dsimp only [g_r]
    rw [hint_F_eq, sum_gramEig_diagonal (fun j ↦ hμ_nn (e_s j)) (fun t ↦ min t r)]
    have hsum_s : (∑ j : Fin d, min (μ (e_s j)) r) = ∑ k ∈ s, min (μ k) r := by
      rw [← Finset.sum_coe_sort s (fun k ↦ min (μ k) r)]
      exact e_s.sum_comp (fun x : s ↦ min (μ x.1) r)
    rw [hsum_s]
    exact hsum_min.sum_le_tsum s fun k _ ↦ le_min (hμ_nn k) hr
  exact ⟨hgF_int, hjensen.trans hg_diag⟩

private lemma normGramMatrix_sum_min_integrable {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X_seq : Fin n → Ω → H} (hX_seq_meas : ∀ i, Measurable (X_seq i))
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable
      (fun ω ↦ ∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r) P := by
  have hm : Measurable
      (fun ω ↦ ∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((continuous_gramEig i).comp continuous_normGramMatrix).measurable.comp
        (Measurable.of_eval hX_seq_meas)).min measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * r)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
    le_min (gramEig_nonneg _ i) hr)]
  calc (∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r)
      ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = (n : ℝ) * r := by simp

private lemma exists_finset_tsum_sub_sum_le {κ : Type*} {μ : κ → ℝ} {S_val : ℝ}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_hasSum : HasSum μ S_val) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset κ, (∑' k : κ, μ k) - (∑ k ∈ s, μ k) ≤ δ := by
  have hev : ∀ᶠ s : Finset κ in atTop, dist (∑ k ∈ s, μ k) S_val < δ :=
    Metric.tendsto_nhds.1 hμ_hasSum δ hδ
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨s, ?_⟩
  rw [Real.dist_eq, ← hμ_hasSum.tsum_eq] at hs
  have hle : ∑ k ∈ s, μ k ≤ ∑' k : κ, μ k :=
    hμ_hasSum.summable.sum_le_tsum s (fun k _ ↦ hμ_nn k)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hs
  exact hs.le

open Classical in
private lemma koltchinskii_tail_proj_expect_le {Ω κ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω}
    {X : Ω → H} (hX_lp2 : MemLp X 2 P)
    (b : HilbertBasis κ ℝ H) {μ : κ → ℝ}
    (hinner_cov : ∀ k l : κ, ∫ ω, ⟪X ω, b k⟫_ℝ * ⟪X ω, b l⟫_ℝ ∂P = if k = l then μ k else 0)
    (hμ_hasSum : HasSum μ (∫ ω, ‖X ω‖ ^ 2 ∂P))
    {n : ℕ} (hn_pos : 0 < n) {X_seq : Fin n → Ω → H}
    (hXi_lp2 : ∀ i : Fin n, MemLp (X_seq i) 2 P)
    (hident : ∀ i : Fin n, IdentDistrib (X_seq i) X P P)
    (s : Finset κ)
    (hpyth : ∀ x : H, ‖orthComplProj (finsetBasisVec b s) x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j : Fin s.card, ⟪x, finsetBasisVec b s j⟫_ℝ ^ 2)
    {ε : ℝ} (hs_close : (∑' k : κ, μ k) - (∑ k ∈ s, μ k) ≤ ε / (n : ℝ)) :
    Integrable (fun ω ↦ ∑ i : Fin n, ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2) P ∧
    (∫ ω, (∑ i : Fin n, ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2) ∂P) ≤ ε := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hQ_int_i : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2) P := fun i ↦
    ((orthComplProj (finsetBasisVec b s)).comp_memLp' (hXi_lp2 i)).integrable_norm_pow (by norm_num)
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hQ_int_i i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hQ_int_i i]
  have hi_Q : ∀ i : Fin n,
      (∫ ω, ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2 ∂P) =
        (∑' k : κ, μ k) - (∑ k ∈ s, μ k) := fun i ↦ by
    have hQ_m : Measurable (fun y : H ↦ ‖orthComplProj (finsetBasisVec b s) y‖ ^ 2) :=
      ((continuous_pow 2).comp
        (continuous_norm.comp (orthComplProj (finsetBasisVec b s)).continuous)).measurable
    have hid_Q :
        (∫ ω, ‖orthComplProj (finsetBasisVec b s) (X_seq i ω)‖ ^ 2 ∂P) =
          ∫ ω, ‖orthComplProj (finsetBasisVec b s) (X ω)‖ ^ 2 ∂P :=
      ((hident i).comp hQ_m).integral_eq
    rw [hid_Q]
    simp_rw [hpyth]
    have hXj_sq_int : ∀ j : Fin s.card,
        Integrable (fun ω ↦ ⟪X ω, finsetBasisVec b s j⟫_ℝ ^ 2) P := fun j ↦
      ((innerSLFlip ℝ (finsetBasisVec b s j)).comp_memLp' hX_lp2).integrable_sq
    have hP_int : Integrable (fun ω ↦ ∑ j : Fin s.card, ⟪X ω, finsetBasisVec b s j⟫_ℝ ^ 2) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ hXj_sq_int j
    rw [integral_sub (hX_lp2.integrable_norm_pow (by norm_num)) hP_int,
      ← hμ_hasSum.tsum_eq,
      integral_finsetSum Finset.univ fun j _ ↦ hXj_sq_int j]
    congr 1
    have hj_eq : ∀ j : Fin s.card,
        (∫ ω, ⟪X ω, finsetBasisVec b s j⟫_ℝ ^ 2 ∂P) = μ ((Finset.equivFin s).symm j) :=
      fun j ↦ by
        simpa only [finsetBasisVec, ↓reduceIte, ← sq] using
          hinner_cov ((Finset.equivFin s).symm j) ((Finset.equivFin s).symm j)
    simp_rw [hj_eq]
    rw [← Finset.sum_coe_sort s μ]
    exact ((Finset.equivFin s).symm).sum_comp (fun x : s ↦ μ x.1)
  simp_rw [hi_Q, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hs_close hn_real.le).trans_eq
    (mul_div_cancel₀ ε hn_real.ne')

/-- **Lemma 18 (`lem:koltchinskii`, `article.tex:3455–3559`)**: let $X_1, \dots, X_n$ be
identically distributed (in particular i.i.d.) observations of a centred Hilbertian random variable
$X$ with $\mathbb{E}\lVert X \rVert^2 < \infty$, and let $\mathscr{C} = \mathrm{Cov}_P(X)$ have
orthonormal eigenbasis $(e_k)_{k \in \kappa}$ with eigenvalues $(\mu_k)_{k \in \kappa}$. Denote by
$\hat{\mu}_1 \ge \dots \ge \hat{\mu}_n \ge 0$ the ordered eigenvalues of the normalized Gram matrix
$K / n$ with $(K / n)_{ij} = \langle X_i, X_j \rangle / n$. Then for all $r > 0$ (and $r \ge 0$),
\[
  \mathbb{E}\left[\sum_{i=1}^n \min(\hat{\mu}_i, r)\right] \le \sum_{k \in \kappa} \min(\mu_k, r).
\] -/
theorem lemma18_koltchinskii_expected_min_eigenvalues {Ω κ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX_lp2 : MemLp X 2 P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (b : HilbertBasis κ ℝ H) {μ : κ → ℝ}
    (hcoveig : ∀ k : κ, covOp P X (b k) = (μ k) • b k)
    {n : ℕ} {X_seq : Fin n → Ω → H} (hX_seq_meas : ∀ i, Measurable (X_seq i))
    (hident : ∀ i : Fin n, IdentDistrib (X_seq i) X P P)
    {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k : κ ↦ min (μ k) r) ∧
    (∫ ω, (∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r) ∂P) ≤
      ∑' k : κ, min (μ k) r := by
  obtain ⟨hinner_cov, hμ_nn, hμ_hasSum⟩ :=
    covOp_eigenvalues_nonneg_and_hasSum hX_lp2 hX_mean b hcoveig
  have hsum_min : Summable (fun k : κ ↦ min (μ k) r) :=
    Summable.of_nonneg_of_le (fun k ↦ le_min (hμ_nn k) hr) (fun _ ↦ min_le_left _ _)
      hμ_hasSum.summable
  refine ⟨hsum_min, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    exact tsum_nonneg fun k ↦ le_min (hμ_nn k) hr
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hXi_lp2 : ∀ i : Fin n, MemLp (X_seq i) 2 P := fun i ↦ (hident i).memLp_iff.2 hX_lp2
  have hlhs_int := normGramMatrix_sum_min_integrable (P := P) hX_seq_meas hr
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs_close⟩ := exists_finset_tsum_sub_sum_le hμ_nn hμ_hasSum (div_pos hε hn_real)
  obtain ⟨hpyth, hpt_weyl⟩ := koltchinskii_proj_weyl_le b s hn_pos X_seq hr
  obtain ⟨hgF_int, hjensen_le⟩ :=
    koltchinskii_finite_proj_jensen_le b hinner_cov hμ_nn hn_pos hXi_lp2 hident hr hsum_min s
  obtain ⟨hQ_sum_int, hQ_expect⟩ := koltchinskii_tail_proj_expect_le hX_lp2 b hinner_cov
    hμ_hasSum hn_pos hXi_lp2 hident s hpyth hs_close
  have hmono := integral_mono hlhs_int (hgF_int.add hQ_sum_int) hpt_weyl
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hgF_int hQ_sum_int] at hmono
  exact hmono.trans (add_le_add hjensen_le hQ_expect)

/-- **Equation (23) & Lemma 18, $\mathbb{N}$-Indexed Mercer Expansion Form (`eq:Mercer`,
`article.tex:3455–3466`)**: specialization of `lemma18_koltchinskii_expected_min_eigenvalues` to an
orthonormal basis $(e_k)_{k \in \mathbb{N}}$ with ordered eigenvalues $\mu_0 \ge \mu_1 \ge \dots
\ge 0$. -/
theorem lemma18_koltchinskii_mercer_nat {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX_lp2 : MemLp X 2 P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (e : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hcoveig : ∀ k : ℕ, covOp P X (e k) = (μ k) • e k)
    {n : ℕ} {X_seq : Fin n → Ω → H} (hX_seq_meas : ∀ i, Measurable (X_seq i))
    (hident : ∀ i : Fin n, IdentDistrib (X_seq i) X P P)
    {r : ℝ} (hr : 0 < r) :
    (∫ ω, (∑ i : Fin n, min (gramEig (normGramMatrix (fun j ↦ X_seq j ω)) i) r) ∂P) ≤
      ∑' k : ℕ, min (μ k) r :=
  (lemma18_koltchinskii_expected_min_eigenvalues hX_lp2 hX_mean e hcoveig hX_seq_meas hident
    hr.le).2

end Lemma18

/-! ## 2. Lemma 19: Unconditional Fixed-$\gamma$ and GCV Ridge MSPE Upper Bounds
    (`article.tex:3564–3597`) -/

section Lemma19

theorem ridgeFitted_mspe_integrable {Ω H_Z H_X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {P : Measure Ω}
    {X_seq : ℕ → Ω → H_X} {Z_seq : ℕ → Ω → H_Z} (S : HSOp H_Z H_X)
    (hZ : ∀ k, Measurable (Z_seq k))
    (hZ_lp2 : ∀ k, MemLp (Z_seq k) 2 P)
    (hε_lp2 : ∀ k, MemLp (fun ω ↦ X_seq k ω - S.op (Z_seq k ω)) 2 P)
    {n : ℕ} {γ_sel : (Fin n → H_Z) → ℝ} (hγ_meas : Measurable γ_sel) :
    Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖S.op (Z_seq i ω) -
        ridgeFitted (fun k ↦ Z_seq k ω) (fun k ↦ X_seq k ω)
          (γ_sel (fun k ↦ Z_seq k ω)) i‖ ^ 2) P := by
  have hZ_vec : Measurable (fun ω (k : Fin n) ↦ Z_seq k ω) :=
    Measurable.of_eval fun k ↦ hZ k
  have hH_m : ∀ i j : Fin n,
      Measurable (fun ω ↦ ridgeHatMatrix (normGramMatrix (fun k : Fin n ↦ Z_seq k ω))
        (γ_sel (fun k : Fin n ↦ Z_seq k ω)) i j) := fun i j ↦
    ((measurable_ridgeHatMatrix_normGram_entry i j).comp (measurable_id.prodMk hγ_meas)).comp
      hZ_vec
  have hX_lp2 : ∀ j : Fin n, MemLp (X_seq j) 2 P := fun j ↦ by
    have hsum : X_seq j = fun ω ↦ (X_seq j ω - S.op (Z_seq j ω)) + S.op (Z_seq j ω) := by
      ext ω; abel
    rw [hsum]
    exact (hε_lp2 j).add (S.op.comp_memLp' (hZ_lp2 j))
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
  have hdiff_lp2 : MemLp (fun ω ↦ S.op (Z_seq i ω) -
      ridgeFitted (fun k ↦ Z_seq k ω) (fun k ↦ X_seq k ω)
        (γ_sel (fun k ↦ Z_seq k ω)) i) 2 P := by
    refine (S.op.comp_memLp' (hZ_lp2 i)).sub (memLp_finsetSum Finset.univ fun j _ ↦ ?_)
    have hasm := (hH_m i j).aestronglyMeasurable.smul (hX_lp2 j).aestronglyMeasurable
    refine MemLp.mono' (hX_lp2 j).norm hasm (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (ridgeHatMatrix_entry_abs_le_one (normGramMatrix_posSemidef _) _ i j)
  exact hdiff_lp2.integrable_norm_pow (by norm_num)

theorem bddAbove_ridge_gcv_inf_of_l2_bound {Θ Ω H_Z : Type*} [MeasurableSpace Ω]
    {κ : Θ → Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {Z : Θ → Ω → H_Z} (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    (b_Z : (θ : Θ) → HilbertBasis (κ θ) ℝ H_Z) {μ : (θ : Θ) → κ θ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    {M_Z : ℝ} (hMZ : ∀ θ, ∫ ω, ‖Z θ ω‖ ^ 2 ∂P θ ≤ M_Z) (n : ℕ) (hn : 1 ≤ n) :
    BddAbove (Set.range fun θ : Θ ↦
      sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hMZ_nn : 0 ≤ max M_Z 0 := le_max_right _ _
  refine ⟨(n : ℝ)⁻¹ * max M_Z 0 + 1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  obtain ⟨_, hμ_nn, hμ_hasSum⟩ :=
    covOp_eigenvalues_nonneg_and_hasSum (hZ_lp2 θ) (hZ_mean θ) (b_Z θ) (hcoveig θ)
  have hsum_min1 : Summable (fun k : κ θ ↦ min (μ θ k) 1) :=
    Summable.of_nonneg_of_le (fun k ↦ le_min (hμ_nn k) zero_le_one)
      (fun _ ↦ min_le_left _ _) hμ_hasSum.summable
  have hbdd_inf : BddBelow
      ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) :=
    ⟨0, by
      rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
      have hts : 0 ≤ ∑' k : κ θ, min (μ θ k) γ :=
        tsum_nonneg fun k ↦ le_min (hμ_nn k) hγ.le
      positivity⟩
  refine (csInf_le hbdd_inf ⟨1, zero_lt_one, rfl⟩).trans ?_
  dsimp only
  rw [one_mul]
  have hle_MZ : (∑' k : κ θ, min (μ θ k) 1) ≤ max M_Z 0 :=
    (Summable.tsum_le_tsum (fun _ ↦ min_le_left _ _) hsum_min1 hμ_hasSum.summable).trans
      (hμ_hasSum.tsum_eq.trans_le ((hMZ θ).trans (le_max_left M_Z 0)))
  have hm := mul_le_mul_of_nonneg_left hle_MZ (inv_nonneg.2 hn_pos.le)
  linarith

/-- **Lemma 19 (`lem:regression-gamma-hat-upper-bound`, `article.tex:3564–3597`, Eqs. 24–25)**:
under the Hilbertian linear model $X_\theta = \mathscr{S}_\theta Z_\theta + \varepsilon_\theta$
with $\lVert \mathscr{S}_\theta \rVert_{\mathrm{HS}} \le C$, $\mathbb{E}_\theta[\varepsilon_\theta
\mid Z_\theta] =^{\mathrm{a.s.}} 0$, $\mathbb{E}_\theta[\lVert \varepsilon_\theta \rVert^2 \mid
Z_\theta] \le^{\mathrm{a.s.}} \sigma^2$, centred $L^2$ predictors $Z_\theta$ whose covariance
operator $\mathrm{Cov}_\theta(Z_\theta)$ has eigenvalues $(\mu_{\theta, k})_{k \in \kappa_\theta}$
(correcting the `article.tex:3570` typo $\mathrm{Cov}_P(\varepsilon_P) \mapsto \mathrm{Cov}_P(Z)$
and `article.tex:3580` $\max(\sigma^2, C) \mapsto \max(\sigma^2, C^2)$), and $n \ge 1$ i.i.d.
observations $(X_{i, \theta}, Z_{i, \theta})_{i=1}^n$:
1. (**Fixed tuning parameter**, Eq. 24 / `eq:gamma_res`): for every $\theta \in \Theta$ and
   normalized $\gamma > 0$,
   $\mathbb{E}_\theta[\frac{1}{n} \sum_{i=1}^n \lVert \mathscr{S}_\theta(Z_{i, \theta}) -
   \hat{f}_\gamma(Z_{i, \theta}) \rVert^2] \le \frac{\sigma^2}{\gamma n} \sum_k \min(\mu_{\theta,
   k} / 4, \gamma) + \lVert \mathscr{S}_\theta \rVert_{\mathrm{HS}}^2 \frac{\gamma}{4}$.
2. (**Closed-ray GCV selector $\hat{\gamma}$, per-$\theta$ and uniform supremum**, Eq. 25 /
   `eq:gamma_hat_res`): for every $\theta \in \Theta$,
   $\mathbb{E}_\theta[\frac{1}{n} \sum_{i=1}^n \lVert \mathscr{S}_\theta(Z_{i, \theta}) -
   \hat{f}_{\hat{\gamma}}(Z_{i, \theta}) \rVert^2] \le \max(\sigma^2, C^2) \inf_{\gamma > 0}
   (\frac{1}{\gamma n} \sum_k \min(\mu_{\theta, k}, \gamma) + \gamma)$, and uniformly over
   $\theta \in \Theta$ whenever the RHS infimum family is bounded above (in particular whenever
   $\sup_\theta \mathbb{E}_\theta \lVert Z_\theta \rVert^2 < \infty$). -/
theorem lemma19_ridge_gcv_mspe_upper_bound {Θ Ω H_Z H_X : Type*} [m₀ : MeasurableSpace Ω]
    {κ : Θ → Type*}
    [NormedAddCommGroup H_Z] [InnerProductSpace ℝ H_Z] [CompleteSpace H_Z]
    [SecondCountableTopology H_Z] [mZ : MeasurableSpace H_Z] [BorelSpace H_Z]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [SecondCountableTopology H_X] [MeasurableSpace H_X] [BorelSpace H_X]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : Θ → Ω → H_X} {Z : Θ → Ω → H_Z}
    {X_seq : ℕ → Θ → Ω → H_X} {Z_seq : ℕ → Θ → Ω → H_Z}
    (S : Θ → HSOp H_Z H_X)
    {C σ_sq : ℝ} (_hC_pos : 0 < C) (hσ_pos : 0 < σ_sq)
    (hS_le : ∀ θ, ‖S θ‖ ≤ C)
    (hX_seq_meas : ∀ k θ, Measurable (X_seq k θ))
    (hZ_seq_meas : ∀ k θ, Measurable (Z_seq k θ))
    (hindep : ∀ θ, iIndepFun (fun k ω ↦ (X_seq k θ ω, Z_seq k θ ω)) (P θ))
    (hident : ∀ k θ, IdentDistrib (fun ω ↦ (X_seq k θ ω, Z_seq k θ ω))
      (fun ω ↦ (X θ ω, Z θ ω)) (P θ) (P θ))
    (hZ_lp2 : ∀ θ, MemLp (Z θ) 2 (P θ))
    (hZ_mean : ∀ θ, ∫ ω, Z θ ω ∂P θ = 0)
    (b_Z : (θ : Θ) → HilbertBasis (κ θ) ℝ H_Z) {μ : (θ : Θ) → κ θ → ℝ}
    (hcoveig : ∀ θ k, covOp (P θ) (Z θ) (b_Z θ k) = (μ θ k) • b_Z θ k)
    (hε_lp2 : ∀ k θ, MemLp (fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) 2 (P θ))
    (hε_ce : ∀ k θ,
      (P θ)[(fun ω ↦ X_seq k θ ω - (S θ).op (Z_seq k θ ω)) | mZ.comap (Z_seq k θ)] =ᵐ[P θ] 0)
    (hε_var : ∀ k θ,
      (P θ)[(fun ω ↦ ‖X_seq k θ ω - (S θ).op (Z_seq k θ ω)‖ ^ 2) |
        mZ.comap (Z_seq k θ)] ≤ᵐ[P θ] fun _ ↦ σ_sq)
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ (θ : Θ) {γ : ℝ}, 0 < γ →
      (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) γ i‖ ^ 2) ∂P θ) ≤
        (σ_sq / γ) * ((n : ℝ)⁻¹ * ∑' k : κ θ, min (μ θ k / 4) γ) + ‖S θ‖ ^ 2 * (γ / 4)) ∧
    (∀ θ : Θ,
      (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
        max σ_sq (C ^ 2) *
          sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0)) ∧
    (BddAbove (Set.range fun θ : Θ ↦
        sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0)) →
      sSup (Set.range fun θ : Θ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
        max σ_sq (C ^ 2) *
          sSup (Set.range fun θ : Θ ↦
            sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) ''
              Set.Ioi 0))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hZk_lp2 : ∀ k θ, MemLp (Z_seq k θ) 2 (P θ) := fun k θ ↦
    ((hident k θ).comp measurable_snd).memLp_iff.2 (hZ_lp2 θ)
  have hZ_ident : ∀ θ (i : Fin n), IdentDistrib (Z_seq i θ) (Z θ) (P θ) (P θ) := fun θ i ↦
    (hident i θ).comp measurable_snd
  have hmax_pos : 0 < max σ_sq (C ^ 2) := lt_max_of_lt_left hσ_pos
  have hpart1 : ∀ (θ : Θ) {γ : ℝ}, 0 < γ →
      (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) γ i‖ ^ 2) ∂P θ) ≤
        (σ_sq / γ) * ((n : ℝ)⁻¹ * ∑' k : κ θ, min (μ θ k / 4) γ) + ‖S θ‖ ^ 2 * (γ / 4) := by
    intro θ γ hγ
    have hmZn : MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k θ ω) inferInstance ≤ m₀ :=
      (Measurable.of_eval fun k : Fin n ↦ hZ_seq_meas k θ).comap_le
    have hce := lemma17_ridge_conditional_mspe_data_driven (S θ) hσ_pos.le (hX_seq_meas · θ)
      (hZ_seq_meas · θ) (hindep θ) (hZk_lp2 · θ) (hε_lp2 · θ) (hε_ce · θ) (hε_var · θ)
      (n := n) (γ_sel := fun _ : Fin n → H_Z ↦ γ) measurable_const (fun _ ↦ hγ.le)
    have hsum_eig_int : Integrable (fun ω ↦
        ∑ i : Fin n, min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i / 4) γ)
        (P θ) := by
      have hm : Measurable (fun ω ↦
          ∑ i : Fin n, min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i / 4) γ) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          ((((continuous_gramEig i).comp continuous_normGramMatrix).measurable.comp
            (Measurable.of_eval fun k : Fin n ↦ hZ_seq_meas k θ)).div_const 4).min
            measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * γ)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        le_min (div_nonneg (gramEig_nonneg _ i) (by norm_num)) hγ.le)]
      calc (∑ i : Fin n, min (gramEig (normGramMatrix (fun k ↦ Z_seq k θ ω)) i / 4) γ)
          ≤ ∑ _i : Fin n, γ := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = (n : ℝ) * γ := by simp
    have hrhs_int : Integrable (fun ω ↦
        (σ_sq / γ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i / 4) γ) +
          ‖S θ‖ ^ 2 * (γ / 4)) (P θ) :=
      (((hsum_eig_int.const_mul (n : ℝ)⁻¹).const_mul (σ_sq / γ)).add (integrable_const _))
    rw [← integral_condExp hmZn]
    have hint_le : (∫ ω, (P θ)[(fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(S θ).op (Z_seq i θ ω') -
              ridgeFitted (fun k ↦ Z_seq k θ ω') (fun k ↦ X_seq k θ ω') γ i‖ ^ 2) |
            MeasurableSpace.comap (fun ω' (k : Fin n) ↦ Z_seq k θ ω') inferInstance] ω ∂P θ) ≤
        ∫ ω, ((σ_sq / γ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i / 4) γ) +
          ‖S θ‖ ^ 2 * (γ / 4)) ∂P θ := by
      refine integral_mono_ae integrable_condExp hrhs_int ?_
      filter_upwards [hce] with ω hω
      simpa only [not_le.2 hγ, ↓reduceIte] using hω
    refine hint_le.trans ?_
    rw [integral_add ((hsum_eig_int.const_mul (n : ℝ)⁻¹).const_mul (σ_sq / γ))
        (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]
    have hmin_div4 : ∀ a : ℝ, min (a / 4) γ = 4⁻¹ * min a (4 * γ) := fun a ↦ by
      have h1 : a / 4 = 4⁻¹ * a := by ring
      have h2 : γ = 4⁻¹ * (4 * γ) := by ring
      nth_rw 1 [h1, h2]
      rw [mul_min_of_nonneg _ _ (by norm_num)]
    have hkol := (lemma18_koltchinskii_expected_min_eigenvalues (hZ_lp2 θ) (hZ_mean θ) (b_Z θ)
      (hcoveig θ) (fun i ↦ hZ_seq_meas i θ) (hZ_ident θ) (r := 4 * γ) (by positivity)).2
    have hlhs_4 : (∫ ω, (∑ i : Fin n,
          min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i / 4) γ) ∂P θ) ≤
        ∑' k : κ θ, min (μ θ k / 4) γ := by
      simp_rw [hmin_div4, ← Finset.mul_sum, integral_const_mul, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hkol (by norm_num)
    have hm1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlhs_4 (inv_nonneg.2 hn_pos.le)) (by positivity : 0 ≤ σ_sq / γ)
    linarith
  have hpart2 : ∀ θ : Θ,
      (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(S θ).op (Z_seq i θ ω) -
            ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
        max σ_sq (C ^ 2) *
          sInf ((fun γ : ℝ ↦ (γ * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ) + γ) '' Set.Ioi 0) :=
    fun θ ↦ by
      have hmZn : MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k θ ω) inferInstance ≤ m₀ :=
        (Measurable.of_eval fun k : Fin n ↦ hZ_seq_meas k θ).comap_le
      let γ_gcv : (Fin n → H_Z) → ℝ := fun z ↦ ridgeGCVGamma (normGramMatrix z)
      have hγ_gcv_m : Measurable γ_gcv := measurable_ridgeGCVGamma_normGram
      have hce := lemma17_ridge_conditional_mspe_data_driven (S θ) hσ_pos.le (hX_seq_meas · θ)
        (hZ_seq_meas · θ) (hindep θ) (hZk_lp2 · θ) (hε_lp2 · θ) (hε_ce · θ) (hε_var · θ)
        hγ_gcv_m (fun z ↦ ridgeGCVGamma_nonneg (normGramMatrix z))
      have hS_sq_le : ‖S θ‖ ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hS_le θ) 2
      have hpt_every_γ : ∀ γ' : ℝ, 0 < γ' →
          (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖(S θ).op (Z_seq i θ ω) -
                ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) ∂P θ) ≤
            max σ_sq (C ^ 2) *
              ((γ' * (n : ℝ))⁻¹ * (∑' k : κ θ, min (μ θ k) γ') + γ') := fun γ' hγ' ↦ by
        let γ0 : ℝ := γ' / 4
        have hγ0 : 0 < γ0 := by positivity
        have hsum_eig_int : Integrable (fun ω ↦
            ∑ i : Fin n, min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i) γ')
            (P θ) := by
          have hm : Measurable (fun ω ↦
              ∑ i : Fin n, min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i) γ') :=
            Finset.measurable_sum Finset.univ fun i _ ↦
              (((continuous_gramEig i).comp continuous_normGramMatrix).measurable.comp
                (Measurable.of_eval fun k : Fin n ↦ hZ_seq_meas k θ)).min measurable_const
          refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * γ')
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
            le_min (gramEig_nonneg _ i) hγ'.le)]
          calc (∑ i : Fin n, min (gramEig (normGramMatrix (fun k ↦ Z_seq k θ ω)) i) γ')
              ≤ ∑ _i : Fin n, γ' := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
            _ = (n : ℝ) * γ' := by simp
        have hce_le_γ' :
            (P θ)[(fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖(S θ).op (Z_seq i θ ω) -
                  ridgeGCVFitted (fun k ↦ Z_seq k θ ω) (fun k ↦ X_seq k θ ω) i‖ ^ 2) |
              MeasurableSpace.comap (fun ω (k : Fin n) ↦ Z_seq k θ ω) inferInstance] ≤ᵐ[P θ]
            fun ω ↦ max σ_sq (C ^ 2) *
              ((γ' * (n : ℝ))⁻¹ *
                (∑ i : Fin n,
                  min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i) γ') + γ') := by
          filter_upwards [hce] with ω hω
          let K_ω := normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)
          let γ_hat := γ_gcv (fun k : Fin n ↦ Z_seq k θ ω)
          have h1 :
              (if γ_hat ≤ 0 then
                σ_sq * (((Finset.univ.filter fun i : Fin n ↦ 0 < gramEig K_ω i).card : ℝ) / (n : ℝ))
              else
                (σ_sq / γ_hat) * ((n : ℝ)⁻¹ * ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat) +
                  ‖S θ‖ ^ 2 * (γ_hat / 4)) ≤
              max σ_sq (C ^ 2) * ridgeGCVObj K_ω γ_hat := by
            have hσ_le_max : σ_sq ≤ max σ_sq (C ^ 2) := le_max_left _ _
            have hS_le_max : ‖S θ‖ ^ 2 ≤ max σ_sq (C ^ 2) := hS_sq_le.trans (le_max_right _ _)
            by_cases hle0 : γ_hat ≤ 0
            · simp only [ridgeGCVObj, hle0, ↓reduceIte]
              exact mul_le_mul_of_nonneg_right hσ_le_max (by positivity)
            · have hpos : 0 < γ_hat := not_le.1 hle0
              simp only [ridgeGCVObj, hle0, ↓reduceIte]
              have hsum_nn : 0 ≤ ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat :=
                Finset.sum_nonneg fun i _ ↦
                  le_min (div_nonneg (gramEig_nonneg K_ω i) (by norm_num)) hpos.le
              have ha1 : (σ_sq / γ_hat) * ((n : ℝ)⁻¹ * ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat) ≤
                  max σ_sq (C ^ 2) *
                    ((γ_hat * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat) := by
                have hrw : (σ_sq / γ_hat) *
                    ((n : ℝ)⁻¹ * ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat) =
                    σ_sq * ((γ_hat * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K_ω i / 4) γ_hat) := by
                  field_simp [hpos.ne', hn_pos.ne']
                rw [hrw]
                exact mul_le_mul_of_nonneg_right hσ_le_max (by positivity)
              have ha2 : ‖S θ‖ ^ 2 * (γ_hat / 4) ≤ max σ_sq (C ^ 2) * (γ_hat / 4) :=
                mul_le_mul_of_nonneg_right hS_le_max (by positivity)
              linarith
          have h2 : ridgeGCVObj K_ω γ_hat ≤
              ((γ' * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K_ω i) γ') + γ' := by
            have hg0 := ridgeGCVObj_gamma_le_of_pos K_ω hγ0
            have hmin4 : ∀ i : Fin n, min (gramEig K_ω i / 4) γ0 =
                4⁻¹ * min (gramEig K_ω i) γ' := fun i ↦ by
              dsimp only [γ0]
              have hr1 : gramEig K_ω i / 4 = 4⁻¹ * gramEig K_ω i := by ring
              have hr2 : γ' / 4 = 4⁻¹ * γ' := by ring
              rw [hr1, hr2, mul_min_of_nonneg _ _ (by norm_num)]
            simp_rw [hmin4, ← Finset.mul_sum] at hg0
            have hsimp : (γ0 * (n : ℝ))⁻¹ * (4⁻¹ * ∑ i : Fin n, min (gramEig K_ω i) γ') =
                (γ' * (n : ℝ))⁻¹ * ∑ i : Fin n, min (gramEig K_ω i) γ' := by
              dsimp only [γ0]
              field_simp [hγ'.ne', hn_pos.ne']
            rw [hsimp] at hg0
            dsimp only [γ0] at hg0
            linarith
          dsimp only [ridgeGCVFitted]
          exact hω.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hmax_pos.le))
        have hrhs_int : Integrable (fun ω ↦ max σ_sq (C ^ 2) *
            ((γ' * (n : ℝ))⁻¹ *
              (∑ i : Fin n,
                min (gramEig (normGramMatrix (fun k : Fin n ↦ Z_seq k θ ω)) i) γ') + γ')) (P θ) :=
          (((hsum_eig_int.const_mul (γ' * (n : ℝ))⁻¹).add (integrable_const γ')).const_mul _)
        rw [← integral_condExp hmZn]
        refine (integral_mono_ae integrable_condExp hrhs_int hce_le_γ').trans ?_
        rw [integral_const_mul,
          integral_add (hsum_eig_int.const_mul (γ' * (n : ℝ))⁻¹) (integrable_const γ'),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hkol := (lemma18_koltchinskii_expected_min_eigenvalues (hZ_lp2 θ) (hZ_mean θ)
          (b_Z θ) (hcoveig θ) (fun i ↦ hZ_seq_meas i θ) (hZ_ident θ) hγ'.le).2
        refine mul_le_mul_of_nonneg_left ?_ hmax_pos.le
        have hm := mul_le_mul_of_nonneg_left hkol (by positivity : 0 ≤ (γ' * (n : ℝ))⁻¹)
        linarith
      rw [← div_le_iff₀' hmax_pos]
      refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro _ ⟨γ', hγ' : 0 < γ', rfl⟩
      exact (div_le_iff₀' hmax_pos).2 (hpt_every_γ γ' hγ')
  refine ⟨hpart1, hpart2, fun hbdd ↦ ?_⟩
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    exact (hpart2 θ).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨θ, rfl⟩) hmax_pos.le)
  · have : IsEmpty Θ := not_nonempty_iff.1 hΘ
    simp [Set.range_eq_empty, Real.sSup_empty]

end Lemma19

end Papers.arxiv_2101_07108
