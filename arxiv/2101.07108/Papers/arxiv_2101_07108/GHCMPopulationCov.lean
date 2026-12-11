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

public import Papers.arxiv_2101_07108.GHCMAuxiliaryLemmas

/-!
# GHCM Isometric `SeqL2` Embeddings, Equations (12)–(13), and Population Covariance Operators

Infrastructure for **Sections 4.1–4.2** and **Appendix C.2.2–C.2.3** of Lundborg, Shah, and Peters
(2021/2022), *Conditional Independence Testing in Hilbert Spaces with Applications to Functional
Data Analysis* (`arXiv:2101.07108v3`):

- **Isometric embedding `hsConjIsometry : HSOp H_X H_Y →ₗᵢ[ℝ] HSOp SeqL2 SeqL2`, contractive
  retraction `hsRetrCLM`, and general trace-class isometry conjugation `tcConjByIsometry`**,
  handling finite and infinite dimensions $d_X, d_Y$ uniformly (`article.tex:692, 726–730`).
- **Equations (12)–(13) (`eq:unweighted_err`, `eq:weighted_err`, `article.tex:701–706`)**:
  `ghcmMSPE` ($M_{n, P}^f, M_{n, P}^g$) and `ghcmWeightedMSPE` ($\tilde{M}_{n, P}^f,
  \tilde{M}_{n, P}^g$).
- **Population operators**: `ghcmExpCondCov` ($\mathscr{K}_P = \mathbb{E}_P[\varepsilon_P \otimes
  \xi_P]$), `ghcmPopCov` ($\mathscr{C}_P = \mathbb{E}_P[(\varepsilon_P \otimes \xi_P)^{\otimes
  2}]$), `ghcmCenteredPopCov` ($\mathrm{Cov}_P(\varepsilon_P \otimes \xi_P)$), and
  `tendsto_seqHSBasis_tail_of_double_tail` (Condition (iv) basis-tail reduction).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Isometric Embedding of `HSOp H_X H_Y` into `HSOp SeqL2 SeqL2` (`article.tex:692, 726`) -/

section HSOpSeqL2Embedding

variable {ι_X ι_Y H_X H_Y : Type*}
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]

private lemma adjoint_embedToSeqL2_seqL2Basis_emb
    (emb : ι_X ↪ ℕ) (b : HilbertBasis ι_X ℝ H_X) (i : ι_X) :
    ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap
      (seqL2Basis (emb i)) = b i := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [adjoint_inner_right]
  exact inner_embedToSeqL2_seqL2Basis_emb emb b x i

private lemma adjoint_embedToSeqL2_seqL2Basis_of_notMem
    (emb : ι_X ↪ ℕ) (b : HilbertBasis ι_X ℝ H_X) {m : ℕ} (hm : m ∉ Set.range emb) :
    ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap
      (seqL2Basis m) = 0 := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [adjoint_inner_right, inner_zero_right]
  exact inner_embedToSeqL2_seqL2Basis_of_notMem emb b x hm

omit [CompleteSpace H_Y] in
private lemma hsEnergy_conj_embedToSeqL2
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    (A : H_X →L[ℝ] H_Y) :
    ContinuousLinearMap.hilbertSchmidtEnergy
      ((embedToSeqL2 emb_Y b_Y).toContinuousLinearMap ∘L A ∘L
        ContinuousLinearMap.adjoint (embedToSeqL2 emb_X b_X).toContinuousLinearMap)
      seqL2Basis = A.hilbertSchmidtEnergy b_X := by
  classical
  let J_X := (embedToSeqL2 emb_X b_X).toContinuousLinearMap
  let J_Y := (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap
  let B := J_Y ∘L A ∘L ContinuousLinearMap.adjoint J_X
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def]
  have hterm_emb : ∀ i : ι_X, ‖B (seqL2Basis (emb_X i))‖ₑ ^ 2 = ‖A (b_X i)‖ₑ ^ 2 := fun i ↦ by
    have h1 : ‖B (seqL2Basis (emb_X i))‖ = ‖A (b_X i)‖ := by
      dsimp only [B, J_X, J_Y]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        adjoint_embedToSeqL2_seqL2Basis_emb emb_X b_X i]
      exact (embedToSeqL2 emb_Y b_Y).norm_map (A (b_X i))
    rw [← ofReal_norm, ← ofReal_norm, h1]
  have hterm_not : ∀ m : ℕ, m ∉ Set.range emb_X → ‖B (seqL2Basis m)‖ₑ ^ 2 = 0 := fun m hm ↦ by
    have h0 : B (seqL2Basis m) = 0 := by
      dsimp only [B, J_X]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        adjoint_embedToSeqL2_seqL2Basis_of_notMem emb_X b_X hm, map_zero, map_zero]
    simp [h0]
  rw [← emb_X.injective.tsum_eq (fun m hm ↦ by
    by_contra hnot
    exact hm (hterm_not m hnot))]
  exact tsum_congr fun i ↦ hterm_emb i

/-- Isometric conjugation `T ↦ J_Y ∘L T ∘L J_X†` embedding `HSOp H_X H_Y` into `HSOp SeqL2 SeqL2`
along orthonormal bases `(emb_X, b_X)` and `(emb_Y, b_Y)`. -/
noncomputable def hsConjIsometry
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y) :
    HSOp H_X H_Y →ₗᵢ[ℝ] HSOp SeqL2 SeqL2 where
  toFun T := HSOp.ofIsHS
    ((embedToSeqL2 emb_Y b_Y).toContinuousLinearMap ∘L T.op ∘L
      ContinuousLinearMap.adjoint (embedToSeqL2 emb_X b_X).toContinuousLinearMap)
    (by
      rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ seqL2Basis,
        hsEnergy_conj_embedToSeqL2 emb_X b_X emb_Y b_Y T.op]
      exact (isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T.op b_X).1 T.isHS)
  map_add' S T := by
    apply HSOp.ext_op; ext u
    simp only [HSOp.op_ofIsHS, HSOp.op_add, ContinuousLinearMap.comp_apply, add_apply, map_add]
  map_smul' c T := by
    apply HSOp.ext_op; ext u
    simp only [HSOp.op_ofIsHS, HSOp.op_smul, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      RingHom.id_apply]
  norm_map' T := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, HSOp.norm_eq_hilbertSchmidtNorm, HSOp.op_ofIsHS]
    rw [hilbertSchmidtNorm_eq_sqrt _ seqL2Basis, T.op.hilbertSchmidtNorm_eq_sqrt b_X,
      hsEnergy_conj_embedToSeqL2 emb_X b_X emb_Y b_Y T.op]

@[simp]
theorem hsConjIsometry_op
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    (T : HSOp H_X H_Y) :
    (hsConjIsometry emb_X b_X emb_Y b_Y T).op =
      (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap ∘L T.op ∘L
        ContinuousLinearMap.adjoint (embedToSeqL2 emb_X b_X).toContinuousLinearMap := by rfl

@[simp]
theorem hsConjIsometry_hsOuter
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    (x : H_X) (y : H_Y) :
    hsConjIsometry emb_X b_X emb_Y b_Y (hsOuter x y) =
      hsOuter (embedToSeqL2 emb_X b_X x) (embedToSeqL2 emb_Y b_Y y) := by
  apply HSOp.ext_op; ext u
  simp [adjoint_inner_right]

omit [CompleteSpace H_X] in
private lemma hsEnergy_retr_embedToSeqL2_le
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    (B : SeqL2 →L[ℝ] SeqL2) :
    (ContinuousLinearMap.adjoint (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap ∘L B ∘L
      (embedToSeqL2 emb_X b_X).toContinuousLinearMap).hilbertSchmidtEnergy b_X ≤
      B.hilbertSchmidtEnergy seqL2Basis := by
  classical
  let J_X := (embedToSeqL2 emb_X b_X).toContinuousLinearMap
  let J_Y := (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap
  have hJY_le : ‖ContinuousLinearMap.adjoint J_Y‖ₑ ≤ 1 := by
    have h1 : ‖ContinuousLinearMap.adjoint J_Y‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [one_mul]; exact ((embedToSeqL2 emb_Y b_Y).norm_map y).le
    rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1
  have hJX_basis : ∀ i : ι_X, J_X (b_X i) = seqL2Basis (emb_X i) := fun i ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    have hsum := seqL2Basis.hasSum_inner_mul_inner (J_X (b_X i)) u
    have hsingle : HasSum (fun m : ℕ ↦ ⟪J_X (b_X i), seqL2Basis m⟫_ℝ * ⟪seqL2Basis m, u⟫_ℝ)
        ⟪seqL2Basis (emb_X i), u⟫_ℝ := by
      have h1 : ⟪J_X (b_X i), seqL2Basis (emb_X i)⟫_ℝ * ⟪seqL2Basis (emb_X i), u⟫_ℝ =
          ⟪seqL2Basis (emb_X i), u⟫_ℝ := by
        rw [show J_X (b_X i) = embedToSeqL2 emb_X b_X (b_X i) from rfl,
          inner_embedToSeqL2_seqL2Basis_emb, real_inner_self_eq_norm_sq,
          b_X.orthonormal.1 i, one_pow, one_mul]
      rw [← h1]
      refine hasSum_single (emb_X i) fun m hm ↦ ?_
      by_cases hmem : m ∈ Set.range emb_X
      · rcases hmem with ⟨i', rfl⟩
        have hne : i ≠ i' := fun h ↦ hm (congrArg emb_X h).symm
        rw [show J_X (b_X i) = embedToSeqL2 emb_X b_X (b_X i) from rfl,
          inner_embedToSeqL2_seqL2Basis_emb, orthonormal_iff_ite.1 b_X.orthonormal]
        simp [hne]
      · rw [show J_X (b_X i) = embedToSeqL2 emb_X b_X (b_X i) from rfl,
          inner_embedToSeqL2_seqL2Basis_of_notMem emb_X b_X (b_X i) hmem, zero_mul]
    exact hsum.unique hsingle
  calc (ContinuousLinearMap.adjoint J_Y ∘L B ∘L J_X).hilbertSchmidtEnergy b_X
      ≤ ‖ContinuousLinearMap.adjoint J_Y‖ₑ ^ 2 * (B ∘L J_X).hilbertSchmidtEnergy b_X :=
        hilbertSchmidtEnergy_comp_le_left _ _ _
    _ ≤ 1 ^ 2 * (B ∘L J_X).hilbertSchmidtEnergy b_X := by gcongr
    _ = ∑' i : ι_X, ‖B (seqL2Basis (emb_X i))‖ₑ ^ 2 := by
        rw [one_pow, one_mul, hilbertSchmidtEnergy_def]
        exact tsum_congr fun i ↦ by rw [ContinuousLinearMap.comp_apply, hJX_basis i]
    _ ≤ ∑' m : ℕ, ‖B (seqL2Basis m)‖ₑ ^ 2 :=
        tsum_comp_le_tsum_of_injective emb_X.injective (fun m : ℕ ↦ ‖B (seqL2Basis m)‖ₑ ^ 2)
    _ = B.hilbertSchmidtEnergy seqL2Basis := (hilbertSchmidtEnergy_def B seqL2Basis).symm

/-- Contractive left-inverse retraction `S ↦ J_Y† ∘L S ∘L J_X` from `HSOp SeqL2 SeqL2` onto
`HSOp H_X H_Y`. -/
noncomputable def hsRetrCLM
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y) :
    HSOp SeqL2 SeqL2 →L[ℝ] HSOp H_X H_Y :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ HSOp.ofIsHS
        (ContinuousLinearMap.adjoint (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap ∘L S.op ∘L
          (embedToSeqL2 emb_X b_X).toContinuousLinearMap)
        (by
          rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b_X]
          exact ((hsEnergy_retr_embedToSeqL2_le emb_X b_X emb_Y b_Y S.op).trans_lt
            ((isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S.op
              seqL2Basis).1 S.isHS).lt_top).ne)
      map_add' := fun S T ↦ by
        apply HSOp.ext_op; ext x
        simp only [HSOp.op_ofIsHS, HSOp.op_add, ContinuousLinearMap.comp_apply, add_apply, map_add]
      map_smul' := fun c S ↦ by
        apply HSOp.ext_op; ext x
        simp only [HSOp.op_ofIsHS, HSOp.op_smul, ContinuousLinearMap.comp_apply, smul_apply,
          map_smul, RingHom.id_apply] }
    1 (fun S ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, HSOp.norm_eq_hilbertSchmidtNorm,
        HSOp.op_ofIsHS]
      rw [hilbertSchmidtNorm_eq_sqrt _ b_X, S.op.hilbertSchmidtNorm_eq_sqrt seqL2Basis]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_mono
        ((isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S.op seqL2Basis).1 S.isHS)
        (hsEnergy_retr_embedToSeqL2_le emb_X b_X emb_Y b_Y S.op)))

theorem norm_hsRetrCLM_le
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y) :
    ‖hsRetrCLM emb_X b_X emb_Y b_Y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem hsRetrCLM_conj
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    (T : HSOp H_X H_Y) :
    hsRetrCLM emb_X b_X emb_Y b_Y (hsConjIsometry emb_X b_X emb_Y b_Y T) = T := by
  apply HSOp.ext_op
  have hidX := adjoint_embedToSeqL2_comp_self emb_X b_X
  have hidY := adjoint_embedToSeqL2_comp_self emb_Y b_Y
  let J_X := (embedToSeqL2 emb_X b_X).toContinuousLinearMap
  let J_Y := (embedToSeqL2 emb_Y b_Y).toContinuousLinearMap
  have hleftX : ∀ x : H_X, ContinuousLinearMap.adjoint J_X (J_X x) = x := fun x ↦ by
    simpa only [ContinuousLinearMap.comp_apply, id_apply] using
      congrArg (fun L : H_X →L[ℝ] H_X ↦ L x) hidX
  have hleftY : ∀ y : H_Y, ContinuousLinearMap.adjoint J_Y (J_Y y) = y := fun y ↦ by
    simpa only [ContinuousLinearMap.comp_apply, id_apply] using
      congrArg (fun L : H_Y →L[ℝ] H_Y ↦ L y) hidY
  ext x
  simp only [hsRetrCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    HSOp.op_ofIsHS, hsConjIsometry_op, ContinuousLinearMap.comp_apply]
  change ContinuousLinearMap.adjoint J_Y (J_Y (T.op (ContinuousLinearMap.adjoint J_X (J_X x)))) =
    T.op x
  rw [hleftX x, hleftY (T.op x)]

private def hsSquareEquiv : ℕ ≃ ℕ × ℕ where
  toFun k :=
    let m := Nat.sqrt k
    let r := k - m * m
    if r < m then (r, m) else (m, r - m)
  invFun p := if p.1 < p.2 then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2
  left_inv k := by
    have hle : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have hlt : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
    have hsucc : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) =
        Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by ring
    dsimp only
    by_cases hrm : k - Nat.sqrt k * Nat.sqrt k < Nat.sqrt k
    · simp only [hrm, ↓reduceIte]; omega
    · have hnot : ¬ (Nat.sqrt k < k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k) := by omega
      simp only [hrm, ↓reduceIte, hnot]; omega
  right_inv p := by
    rcases p with ⟨i, j⟩
    dsimp only
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hm1 : j ≤ Nat.sqrt (j * j + i) := Nat.le_sqrt.2 (by omega)
      have hm2 : ¬ (j + 1 ≤ Nat.sqrt (j * j + i)) := by
        rw [Nat.le_sqrt]
        have hsucc : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
        omega
      have hm : Nat.sqrt (j * j + i) = j := by omega
      simp only [hm]
      have hr : j * j + i - j * j = i := by omega
      simp [hr, hij]
    · simp only [hij, ↓reduceIte]
      have hji : j ≤ i := not_lt.mp hij
      have hm1 : i ≤ Nat.sqrt (i * i + i + j) := Nat.le_sqrt.2 (by omega)
      have hm2 : ¬ (i + 1 ≤ Nat.sqrt (i * i + i + j)) := by
        rw [Nat.le_sqrt]
        have hsucc : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
        omega
      have hm : Nat.sqrt (i * i + i + j) = i := by omega
      simp only [hm]
      have hr : i * i + i + j - i * i = i + j := by omega
      have hnot : ¬ (i + j < i) := by omega
      simp only [hr, hnot, ↓reduceIte]
      have hsub : i + j - i = j := by omega
      rw [hsub]

/-- Canonical `ℕ`-indexed orthonormal basis of `HSOp SeqL2 SeqL2` enumerated by square shells. -/
noncomputable def seqHSBasis : HilbertBasis ℕ ℝ (HSOp SeqL2 SeqL2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k : ℕ ↦ (hsHilbertBasis seqL2Basis seqL2Basis) (hsSquareEquiv k))
    ((hsHilbertBasis seqL2Basis seqL2Basis).orthonormal.comp _ hsSquareEquiv.injective)
    (by
      have hr : Set.range (fun k : ℕ ↦
          (hsHilbertBasis seqL2Basis seqL2Basis) (hsSquareEquiv k)) =
          Set.range (hsHilbertBasis seqL2Basis seqL2Basis) :=
        hsSquareEquiv.surjective.range_comp _
      rw [hr, Submodule.eq_bot_iff]
      intro T hT
      refine (hsHilbertBasis seqL2Basis seqL2Basis).repr.injective ?_
      ext p
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ T).1 hT _ (Submodule.subset_span ⟨p, rfl⟩))

private theorem seqHSBasis_apply (k : ℕ) :
    seqHSBasis k =
      hsOuter (seqL2Basis (hsSquareEquiv k).1) (seqL2Basis (hsSquareEquiv k).2) := by
  simp [seqHSBasis]

private theorem sqrt_le_add_hsSquareEquiv (k : ℕ) :
    Nat.sqrt k ≤ (hsSquareEquiv k).1 + (hsSquareEquiv k).2 := by
  dsimp only [hsSquareEquiv, Equiv.coe_fn_mk]
  by_cases h : k - Nat.sqrt k * Nat.sqrt k < Nat.sqrt k
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

end HSOpSeqL2Embedding

/-! ### General Trace-Class Conjugation Along Any Linear Isometry -/

section TCConjByIsometry

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

private lemma adjoint_isometry_comp_self (Φ : H →ₗᵢ[ℝ] H') :
    ContinuousLinearMap.adjoint Φ.toContinuousLinearMap ∘L Φ.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ H := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, id_apply, adjoint_inner_left]
  exact Φ.inner_map_map x y

private lemma nuclearENorm_conj_isometry (Φ : H →ₗᵢ[ℝ] H') (A : H →L[ℝ] H) :
    (Φ.toContinuousLinearMap ∘L A ∘L
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap).nuclearENorm = A.nuclearENorm := by
  let J := Φ.toContinuousLinearMap
  let J_adj := ContinuousLinearMap.adjoint J
  have hJ_le : ‖J‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact (Φ.norm_map x).le
  have hJ_e : ‖J‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hJ_le
  have hJa_e : ‖J_adj‖ₑ ≤ 1 := by
    have h1 : ‖J_adj‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
    rw [← ENNReal.ofReal_one, ← ofReal_norm, h1]; exact ENNReal.ofReal_le_ofReal hJ_le
  refine le_antisymm ?_ ?_
  · calc (J ∘L A ∘L J_adj).nuclearENorm
        ≤ ‖J‖ₑ * A.nuclearENorm * ‖J_adj‖ₑ := nuclearENorm_comp_comp_le J A J_adj
      _ ≤ 1 * A.nuclearENorm * 1 := by gcongr
      _ = A.nuclearENorm := by simp
  · have hid := adjoint_isometry_comp_self Φ
    have hleft : ∀ u : H, J_adj (J u) = u := fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, id_apply] using
        congrArg (fun L : H →L[ℝ] H ↦ L u) hid
    have hA_eq : A = J_adj ∘L (J ∘L A ∘L J_adj) ∘L J := by
      ext x; simp only [ContinuousLinearMap.comp_apply, hleft]
    calc A.nuclearENorm
        = (J_adj ∘L (J ∘L A ∘L J_adj) ∘L J).nuclearENorm := congrArg _ hA_eq
      _ ≤ ‖J_adj‖ₑ * (J ∘L A ∘L J_adj).nuclearENorm * ‖J‖ₑ :=
          nuclearENorm_comp_comp_le J_adj _ J
      _ ≤ 1 * (J ∘L A ∘L J_adj).nuclearENorm * 1 := by gcongr
      _ = (J ∘L A ∘L J_adj).nuclearENorm := by simp

/-- Isometric conjugation `T ↦ Φ ∘L T ∘L Φ†` of trace-class operators along any linear isometry
`Φ : H →ₗᵢ[ℝ] H'`. -/
noncomputable def tcConjByIsometry (Φ : H →ₗᵢ[ℝ] H') :
    TraceClassOp H →ₗᵢ[ℝ] TraceClassOp H' where
  toFun T := TraceClassOp.ofMem
    (Φ.toContinuousLinearMap ∘L T.op ∘L ContinuousLinearMap.adjoint Φ.toContinuousLinearMap)
    (by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass,
        nuclearENorm_conj_isometry Φ T.op]
      exact T.nuclearENorm_lt_top)
  map_add' S T := by
    apply TraceClassOp.ext_op; ext y
    simp only [TraceClassOp.op_ofMem, TraceClassOp.op_add, ContinuousLinearMap.comp_apply,
      add_apply, map_add]
  map_smul' c T := by
    apply TraceClassOp.ext_op; ext y
    simp only [TraceClassOp.op_ofMem, TraceClassOp.op_smul, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul, RingHom.id_apply]
  norm_map' T := by
    change ‖TraceClassOp.ofMem _ _‖ = ‖T‖
    rw [TraceClassOp.norm_eq_nuclearENorm, TraceClassOp.norm_eq_nuclearENorm,
      TraceClassOp.op_ofMem, nuclearENorm_conj_isometry Φ T.op]

@[simp]
theorem tcConjByIsometry_op (Φ : H →ₗᵢ[ℝ] H') (T : TraceClassOp H) :
    (tcConjByIsometry Φ T).op =
      Φ.toContinuousLinearMap ∘L T.op ∘L ContinuousLinearMap.adjoint Φ.toContinuousLinearMap := by
  rfl

@[simp]
theorem tcConjByIsometry_tcOuter (Φ : H →ₗᵢ[ℝ] H') (u v : H) :
    tcConjByIsometry Φ (tcOuter u v) = tcOuter (Φ u) (Φ v) := by
  apply TraceClassOp.ext_op; ext y
  simp [adjoint_inner_right]

/-- Contractive left-inverse retraction `S ↦ Φ† ∘L S ∘L Φ` from `TraceClassOp H'` onto
`TraceClassOp H`. -/
noncomputable def tcRetrByIsometry (Φ : H →ₗᵢ[ℝ] H') :
    TraceClassOp H' →L[ℝ] TraceClassOp H :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ TraceClassOp.ofMem
        (ContinuousLinearMap.adjoint Φ.toContinuousLinearMap ∘L S.op ∘L Φ.toContinuousLinearMap)
        (by
          let J := Φ.toContinuousLinearMap
          let J_adj := ContinuousLinearMap.adjoint J
          have hJ_le : ‖J‖ ≤ 1 :=
            opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact (Φ.norm_map x).le
          have hJ_e : ‖J‖ₑ ≤ 1 := by
            rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hJ_le
          have hJa_e : ‖J_adj‖ₑ ≤ 1 := by
            have h1 : ‖J_adj‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
            rw [← ENNReal.ofReal_one, ← ofReal_norm, h1]; exact ENNReal.ofReal_le_ofReal hJ_le
          have hle : (J_adj ∘L S.op ∘L J).nuclearENorm ≤ S.op.nuclearENorm := by
            calc (J_adj ∘L S.op ∘L J).nuclearENorm
                ≤ ‖J_adj‖ₑ * S.op.nuclearENorm * ‖J‖ₑ := nuclearENorm_comp_comp_le J_adj S.op J
              _ ≤ 1 * S.op.nuclearENorm * 1 := by gcongr
              _ = S.op.nuclearENorm := by simp
          rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
            TauCeti.OperatorIdealFamily.operatorGauge_apply,
            TauCeti.OperatorIdealFamily.gauge_traceClass]
          exact hle.trans_lt S.nuclearENorm_lt_top)
      map_add' := fun S T ↦ by
        apply TraceClassOp.ext_op; ext x
        simp only [TraceClassOp.op_ofMem, TraceClassOp.op_add, ContinuousLinearMap.comp_apply,
          add_apply, map_add]
      map_smul' := fun c S ↦ by
        apply TraceClassOp.ext_op; ext x
        simp only [TraceClassOp.op_ofMem, TraceClassOp.op_smul, ContinuousLinearMap.comp_apply,
          smul_apply, map_smul, RingHom.id_apply] }
    1 (fun S ↦ by
      let J := Φ.toContinuousLinearMap
      let J_adj := ContinuousLinearMap.adjoint J
      have hJ_le : ‖J‖ ≤ 1 :=
        opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact (Φ.norm_map x).le
      have hJ_e : ‖J‖ₑ ≤ 1 := by
        rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hJ_le
      have hJa_e : ‖J_adj‖ₑ ≤ 1 := by
        have h1 : ‖J_adj‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
        rw [← ENNReal.ofReal_one, ← ofReal_norm, h1]; exact ENNReal.ofReal_le_ofReal hJ_le
      have hle : (J_adj ∘L S.op ∘L J).nuclearENorm ≤ S.op.nuclearENorm := by
        calc (J_adj ∘L S.op ∘L J).nuclearENorm
            ≤ ‖J_adj‖ₑ * S.op.nuclearENorm * ‖J‖ₑ := nuclearENorm_comp_comp_le J_adj S.op J
          _ ≤ 1 * S.op.nuclearENorm * 1 := by gcongr
          _ = S.op.nuclearENorm := by simp
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, TraceClassOp.norm_eq_nuclearENorm,
        TraceClassOp.op_ofMem]
      exact ENNReal.toReal_mono S.nuclearENorm_lt_top.ne hle)

@[simp]
theorem tcRetrByIsometry_conj (Φ : H →ₗᵢ[ℝ] H') (T : TraceClassOp H) :
    tcRetrByIsometry Φ (tcConjByIsometry Φ T) = T := by
  apply TraceClassOp.ext_op
  have hid := adjoint_isometry_comp_self Φ
  let J := Φ.toContinuousLinearMap
  let J_adj := ContinuousLinearMap.adjoint J
  have hleft : ∀ u : H, J_adj (J u) = u := fun u ↦ by
    simpa only [ContinuousLinearMap.comp_apply, id_apply] using
      congrArg (fun L : H →L[ℝ] H ↦ L u) hid
  ext x
  simp only [tcRetrByIsometry, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    TraceClassOp.op_ofMem, tcConjByIsometry_op, ContinuousLinearMap.comp_apply]
  change J_adj (J (T.op (J_adj (J x)))) = T.op x
  rw [hleft x, hleft (T.op x)]

theorem norm_tcRetrByIsometry_le (Φ : H →ₗᵢ[ℝ] H') :
    ‖tcRetrByIsometry Φ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem hilbertGaussian_map_isometry
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H']
    (Φ : H →ₗᵢ[ℝ] H') {C : TraceClassOp H} (hC_pos : C.op.IsPositive) :
    (hilbertGaussian (0 : H) C.op).map Φ.toContinuousLinearMap =
      hilbertGaussian (0 : H') (tcConjByIsometry Φ C).op := by
  let J := Φ.toContinuousLinearMap
  have hC'_pos : (tcConjByIsometry Φ C).op.IsPositive := by
    rw [tcConjByIsometry_op]
    exact hC_pos.conj_adjoint J
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_hilbertGaussian 0 hC'_pos (tcConjByIsometry Φ C).mem_traceClass t]
  have hcf_map : charFun ((hilbertGaussian (0 : H) C.op).map J) t =
      charFun (hilbertGaussian (0 : H) C.op) (ContinuousLinearMap.adjoint J t) := by
    rw [charFun_apply, charFun_apply, integral_map J.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← adjoint_inner_right J z t]
  rw [hcf_map, charFun_hilbertGaussian 0 hC_pos C.mem_traceClass]
  simp only [tcConjByIsometry_op, ContinuousLinearMap.comp_apply, inner_zero_right]
  rw [← adjoint_inner_right J (C.op (ContinuousLinearMap.adjoint J t)) t]

theorem hilbertGaussianNormSqLaw_tcConjByIsometry
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H']
    (Φ : H →ₗᵢ[ℝ] H') {C : TraceClassOp H} (hC_pos : C.op.IsPositive) :
    hilbertGaussianNormSqLaw (tcConjByIsometry Φ C).op = hilbertGaussianNormSqLaw C.op := by
  have hmeas_sq : Measurable (fun z : H' ↦ ‖z‖ ^ 2) := by fun_prop
  rw [hilbertGaussianNormSqLaw, ← hilbertGaussian_map_isometry Φ hC_pos,
    Measure.map_map hmeas_sq Φ.toContinuousLinearMap.measurable, hilbertGaussianNormSqLaw]
  congr 1; ext z
  change ‖Φ z‖ ^ 2 = ‖z‖ ^ 2
  rw [Φ.norm_map z]

end TCConjByIsometry

/-! ## 2. Equations (12)–(13), Expected Conditional Covariance $\mathscr{K}_P$, and Population
    Covariance Operators $\mathscr{C}_P$ (`article.tex:701–706, 738, 814`) -/

section GHCMPopCovAndMSPE

/-- **Equation (12) (`eq:unweighted_err`, `article.tex:702–703`)**: in-sample unweighted mean
squared prediction error $M_{n, P}^f := \frac{1}{n} \sum_{i=1}^n \lVert f_P(z_i) -
\hat{f}^{(n)}(z_i) \rVert^2$ (and analogously $M_{n, P}^g$). -/
@[expose]
noncomputable def ghcmMSPE {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (fz f_hat : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖fz i - f_hat i‖ ^ 2

/-- **Equation (13) (`eq:weighted_err`, `article.tex:704–705`)**: in-sample weighted mean squared
prediction error $\tilde{M}_{n, P}^f := \frac{1}{n} \sum_{i=1}^n \lVert f_P(z_i) -
\hat{f}^{(n)}(z_i) \rVert^2 v_P(z_i)$ (and analogously $\tilde{M}_{n, P}^g$ with $u_P(z_i)$). -/
@[expose]
noncomputable def ghcmWeightedMSPE {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (fz f_hat : Fin n → H) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖fz i - f_hat i‖ ^ 2 * w i

section PopOperators

variable {Ω H_X H_Y : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]

/-- Expected conditional covariance operator $\mathscr{K}_P := \mathbb{E}_P(\varepsilon_P \otimes
\xi_P)$ (`article.tex:814`). -/
@[expose]
noncomputable def ghcmExpCondCov (P : Measure Ω) (ε : Ω → H_X) (ξ : Ω → H_Y) : HSOp H_X H_Y :=
  ∫ ω, hsOuter (ε ω) (ξ ω) ∂P

/-- Uncentered population outer-product operator $\mathscr{C}_P := \mathbb{E}_P[(\varepsilon_P
\otimes \xi_P) \otimes_{\mathrm{HS}} (\varepsilon_P \otimes \xi_P)]$ (`article.tex:738`), which
coincides with the centered covariance operator whenever $\mathscr{K}_P = 0$ (in particular on
$\mathcal{P}_0$). -/
@[expose]
noncomputable def ghcmPopCov (P : Measure Ω) (ε : Ω → H_X) (ξ : Ω → H_Y) :
    TraceClassOp (HSOp H_X H_Y) :=
  ∫ ω, tcOuter (hsOuter (ε ω) (ξ ω)) (hsOuter (ε ω) (ξ ω)) ∂P

/-- Centered population covariance operator $\mathscr{C}_P^{\mathrm{cent}} :=
\mathrm{Cov}_P(\varepsilon_P \otimes \xi_P) = \mathbb{E}_P[(\varepsilon_P \otimes \xi_P -
\mathscr{K}_P)^{\otimes 2}]$ in `TraceClassOp (HSOp H_X H_Y)` (`article.tex:746, 3267`). -/
@[expose]
noncomputable def ghcmCenteredPopCov (P : Measure Ω) (ε : Ω → H_X) (ξ : Ω → H_Y) :
    TraceClassOp (HSOp H_X H_Y) :=
  ∫ ω, tcOuter (hsOuter (ε ω) (ξ ω) - ghcmExpCondCov P ε ξ)
    (hsOuter (ε ω) (ξ ω) - ghcmExpCondCov P ε ξ) ∂P

theorem ghcmCenteredPopCov_eq_popCov_of_expCondCov_zero
    {P : Measure Ω} {ε : Ω → H_X} {ξ : Ω → H_Y} (h0 : ghcmExpCondCov P ε ξ = 0) :
    ghcmCenteredPopCov P ε ξ = ghcmPopCov P ε ξ := by
  simp [ghcmCenteredPopCov, ghcmPopCov, h0]

theorem memLp_hsOuter_of_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → H_X} {ξ : Ω → H_Y} {η : ℝ} (hη : 0 < η)
    (hε_asm : AEStronglyMeasurable ε P) (hξ_asm : AEStronglyMeasurable ξ P)
    (hint : Integrable (fun ω ↦ ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η)) P) :
    MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P := by
  have hW_asm : AEStronglyMeasurable (fun ω ↦ hsOuter (ε ω) (ξ ω)) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ hsOuterCLM (ε ω) (ξ ω)) P :=
      Continuous.comp_aestronglyMeasurable hsOuterCLM.isBoundedBilinearMap.continuous
        (hε_asm.prodMk hξ_asm)
    simpa only [hsOuterCLM_apply] using h1
  have hrpow_eq : (fun ω ↦ ‖hsOuter (ε ω) (ξ ω)‖ ^ (2 + η)) =
      fun ω ↦ ‖ε ω‖ ^ (2 + η) * ‖ξ ω‖ ^ (2 + η) := by
    ext ω
    rw [norm_hsOuter, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hint_W : Integrable (fun ω ↦ ‖hsOuter (ε ω) (ξ ω)‖ ^ (2 + η)) P := by
    rwa [hrpow_eq]
  have hsq_int : Integrable (fun ω ↦ ‖hsOuter (ε ω) (ξ ω)‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).fun_add hint_W).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable hW_asm)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_sq_le_one_add_rpow _ (by linarith))
  exact (memLp_two_iff_integrable_sq_norm hW_asm).2 hsq_int

theorem integrable_tcOuter_self_of_memLp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {W : Ω → H} (hW : MemLp W 2 P) :
    Integrable (fun ω ↦ tcOuter (W ω) (W ω)) P := by
  have hasm : AEStronglyMeasurable (fun ω ↦ tcOuter (W ω) (W ω)) P :=
    continuous_tcOuter_self.comp_aestronglyMeasurable hW.aestronglyMeasurable
  exact (hW.integrable_norm_pow (by norm_num)).mono' hasm
    (Eventually.of_forall fun ω ↦ by rw [norm_tcOuter, ← sq])

theorem ghcmCenteredPopCov_op_eq_covOp {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    (ghcmCenteredPopCov P ε ξ).op = covOp P (fun ω ↦ hsOuter (ε ω) (ξ ω)) := by
  let W : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε ω) (ξ ω)
  let Wc : Ω → HSOp H_X H_Y := fun ω ↦ W ω - P[W]
  have hWc : MemLp Wc 2 P := hW.sub (memLp_const P[W])
  have hint_tc : Integrable (fun ω ↦ tcOuter (Wc ω) (Wc ω)) P :=
    integrable_tcOuter_self_of_memLp hWc
  refine ContinuousLinearMap.ext fun S ↦ _root_.ext_inner_left ℝ fun T ↦ ?_
  let φ : TraceClassOp (HSOp H_X H_Y) →L[ℝ] ℝ :=
    (innerSL ℝ T).comp ((ContinuousLinearMap.apply ℝ (HSOp H_X H_Y) S).comp TraceClassOp.toCLM)
  have hφ : ∀ A : TraceClassOp (HSOp H_X H_Y), φ A = ⟪T, A.op S⟫_ℝ := fun _ ↦ rfl
  change φ (∫ ω, tcOuter (Wc ω) (Wc ω) ∂P) = ⟪T, covOp P W S⟫_ℝ
  rw [← φ.integral_comp_comm hint_tc, real_inner_comm (covOp P W S) T, covOp,
    inner_crossCovOp hW hW T S]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply, Wc, W]
  rw [hφ, tcOuter_op_apply, inner_smul_right, real_inner_comm _ T, mul_comm]

theorem isPositive_ghcmCenteredPopCov {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    (ghcmCenteredPopCov P ε ξ).op.IsPositive := by
  rw [ghcmCenteredPopCov_op_eq_covOp hW, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun S T ↦ ?_, fun S ↦ ?_⟩
  · change ⟪covOp P _ S, T⟫_ℝ = ⟪S, covOp P _ T⟫_ℝ
    rw [covOp, inner_crossCovOp hW hW T S, real_inner_comm _ S, inner_crossCovOp hW hW S T]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  · rw [covOp, inner_crossCovOp hW hW S S]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _

theorem isPositive_ghcmPopCov {P : Measure Ω}
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    (ghcmPopCov P ε ξ).op.IsPositive := by
  have hint_tc : Integrable (fun ω ↦ tcOuter (hsOuter (ε ω) (ξ ω)) (hsOuter (ε ω) (ξ ω))) P :=
    integrable_tcOuter_self_of_memLp hW
  have hquad : ∀ S T : HSOp H_X H_Y,
      ⟪(ghcmPopCov P ε ξ).op S, T⟫_ℝ =
        ∫ ω, ⟪hsOuter (ε ω) (ξ ω), S⟫_ℝ * ⟪hsOuter (ε ω) (ξ ω), T⟫_ℝ ∂P := fun S T ↦ by
    let φ : TraceClassOp (HSOp H_X H_Y) →L[ℝ] ℝ :=
      (innerSL ℝ T).comp
        ((ContinuousLinearMap.apply ℝ (HSOp H_X H_Y) S).comp TraceClassOp.toCLM)
    rw [real_inner_comm T ((ghcmPopCov P ε ξ).op S)]
    change φ (∫ ω, tcOuter (hsOuter (ε ω) (ξ ω)) (hsOuter (ε ω) (ξ ω)) ∂P) = _
    rw [← φ.integral_comp_comm hint_tc]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change ⟪T, (tcOuter (hsOuter (ε ω) (ξ ω)) (hsOuter (ε ω) (ξ ω))).op S⟫_ℝ = _
    rw [tcOuter_op_apply, inner_smul_right, real_inner_comm (hsOuter (ε ω) (ξ ω)) T]
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun S T ↦ ?_, fun S ↦ ?_⟩
  · change ⟪(ghcmPopCov P ε ξ).op S, T⟫_ℝ = ⟪S, (ghcmPopCov P ε ξ).op T⟫_ℝ
    rw [hquad S T, real_inner_comm _ S, hquad T S]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  · rw [hquad S S]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _

theorem ghcmCenteredPopCov_eq_sub_tcOuter {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    ghcmCenteredPopCov P ε ξ =
      ghcmPopCov P ε ξ - tcOuter (ghcmExpCondCov P ε ξ) (ghcmExpCondCov P ε ξ) := by
  let W : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε ω) (ξ ω)
  let K : HSOp H_X H_Y := ghcmExpCondCov P ε ξ
  have hW_int : Integrable W P := hW.integrable one_le_two
  have hint_WW : Integrable (fun ω ↦ tcOuter (W ω) (W ω)) P := integrable_tcOuter_self_of_memLp hW
  let L_left : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM.flip K
  let L_right : HSOp H_X H_Y →L[ℝ] TraceClassOp (HSOp H_X H_Y) := tcOuterCLM K
  have hint_WK : Integrable (fun ω ↦ tcOuter (W ω) K) P := by
    simpa [L_left] using L_left.integrable_comp hW_int
  have hint_KW : Integrable (fun ω ↦ tcOuter K (W ω)) P := by
    simpa [L_right] using L_right.integrable_comp hW_int
  have h1_int : Integrable (fun ω ↦ tcOuter (W ω) (W ω) - tcOuter (W ω) K) P :=
    hint_WW.sub hint_WK
  have h2_int : Integrable (fun ω ↦ tcOuter K (W ω) - tcOuter K K) P :=
    hint_KW.sub (integrable_const (tcOuter K K))
  have hexp : ∀ ω, tcOuter (W ω - K) (W ω - K) =
      (tcOuter (W ω) (W ω) - tcOuter (W ω) K) - (tcOuter K (W ω) - tcOuter K K) := fun ω ↦ by
    rw [tcOuter_sub_left, tcOuter_sub_right, tcOuter_sub_right]
  change (∫ ω, tcOuter (W ω - K) (W ω - K) ∂P) = (∫ ω, tcOuter (W ω) (W ω) ∂P) - tcOuter K K
  simp_rw [hexp]
  rw [integral_sub h1_int h2_int, integral_sub hint_WW hint_WK,
    integral_sub hint_KW (integrable_const (tcOuter K K)),
    integral_const, probReal_univ, one_smul]
  have h1 : (∫ ω, tcOuter (W ω) K ∂P) = tcOuter K K := by
    have hL1 : (fun ω ↦ tcOuter (W ω) K) = fun ω ↦ L_left (W ω) := by ext ω; simp [L_left]
    rw [hL1, L_left.integral_comp_comm hW_int]; simp [L_left, W, K, ghcmExpCondCov]
  have h2 : (∫ ω, tcOuter K (W ω) ∂P) = tcOuter K K := by
    have hL2 : (fun ω ↦ tcOuter K (W ω)) = fun ω ↦ L_right (W ω) := by ext ω; simp [L_right]
    rw [hL2, L_right.integral_comp_comm hW_int]; simp [L_right, W, K, ghcmExpCondCov]
  rw [h1, h2]
  abel

theorem norm_ghcmCenteredPopCov_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    ‖ghcmCenteredPopCov P ε ξ‖ ≤ ∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P := by
  let W : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε ω) (ξ ω)
  let K : HSOp H_X H_Y := ghcmExpCondCov P ε ξ
  have hW_int : Integrable W P := hW.integrable one_le_two
  calc ‖ghcmCenteredPopCov P ε ξ‖
      ≤ ∫ ω, ‖tcOuter (W ω - K) (W ω - K)‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖W ω - K‖ ^ 2 ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [norm_tcOuter, ← sq]
    _ ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P := by
        have hpt : ∀ ω, ‖W ω - K‖ ^ 2 = ‖W ω‖ ^ 2 - 2 * ⟪K, W ω⟫_ℝ + ‖K‖ ^ 2 := fun ω ↦ by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_comm (W ω) K]
          ring
        simp_rw [hpt]
        have hint_sq : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := hW.integrable_norm_pow (by norm_num)
        have hint_in : Integrable (fun ω ↦ 2 * ⟪K, W ω⟫_ℝ) P :=
          (((innerSL ℝ K).integrable_comp hW_int).const_mul 2)
        have hsub_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2 - 2 * ⟪K, W ω⟫_ℝ) P :=
          hint_sq.sub hint_in
        rw [integral_add hsub_int (integrable_const (‖K‖ ^ 2)),
          integral_sub hint_sq hint_in, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul]
        have hin : (∫ ω, ⟪K, W ω⟫_ℝ ∂P) = ‖K‖ ^ 2 := by
          change (∫ ω, (innerSL ℝ K) (W ω) ∂P) = ‖K‖ ^ 2
          rw [(innerSL ℝ K).integral_comp_comm hW_int]
          change ⟪K, K⟫_ℝ = ‖K‖ ^ 2
          exact real_inner_self_eq_norm_sq K
        rw [hin]
        linarith [sq_nonneg ‖K‖]
    _ = ∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [W]
        rw [norm_hsOuter, mul_pow]

private lemma summable_double_basis_moment {ι_X ι_Y : Type*}
    {P : Measure Ω}
    (b_X : HilbertBasis ι_X ℝ H_X) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Ω → H_X} {ξ : Ω → H_Y}
    (hε_asm : AEStronglyMeasurable ε P) (hξ_asm : AEStronglyMeasurable ξ P)
    (hW : MemLp (fun ω ↦ hsOuter (ε ω) (ξ ω)) 2 P) :
    Summable (fun p : ι_X × ι_Y ↦ ∫ ω, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 ∂P) ∧
      (∑' p : ι_X × ι_Y, ∫ ω, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 ∂P) ≤
        ∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P := by
  classical
  have hint_prod : Integrable (fun ω ↦ ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2) P := by
    refine (hW.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [norm_hsOuter, mul_pow]
  have hterm_int : ∀ p : ι_X × ι_Y,
      Integrable (fun ω ↦ ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2) P := fun p ↦ by
    have ha : AEStronglyMeasurable (fun ω ↦ ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2) P :=
      (((continuous_pow 2).comp (innerSL ℝ (b_X p.1)).continuous).comp_aestronglyMeasurable
        hε_asm).mul
        (((continuous_pow 2).comp (innerSL ℝ (b_Y p.2)).continuous).comp_aestronglyMeasurable
          hξ_asm)
    refine hint_prod.mono' ha (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : ⟪b_X p.1, ε ω⟫_ℝ ^ 2 ≤ ‖ε ω‖ ^ 2 := by
      have hc := abs_real_inner_le_norm (b_X p.1) (ε ω)
      rw [b_X.orthonormal.1 p.1, one_mul] at hc
      nlinarith [abs_nonneg ⟪b_X p.1, ε ω⟫_ℝ, norm_nonneg (ε ω), sq_abs ⟪b_X p.1, ε ω⟫_ℝ]
    have h2 : ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 ≤ ‖ξ ω‖ ^ 2 := by
      have hc := abs_real_inner_le_norm (b_Y p.2) (ξ ω)
      rw [b_Y.orthonormal.1 p.2, one_mul] at hc
      nlinarith [abs_nonneg ⟪b_Y p.2, ξ ω⟫_ℝ, norm_nonneg (ξ ω), sq_abs ⟪b_Y p.2, ξ ω⟫_ℝ]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hsum_le : ∀ F : Finset (ι_X × ι_Y),
      (∑ p ∈ F, ∫ ω, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 ∂P) ≤
        ∫ ω, ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂P := fun F ↦ by
    rw [← integral_finsetSum F (fun p _ ↦ hterm_int p)]
    refine integral_mono (integrable_finsetSum F (fun p _ ↦ hterm_int p)) hint_prod fun ω ↦ ?_
    let FX := F.image Prod.fst
    let FY := F.image Prod.snd
    have hsub : F ⊆ FX ×ˢ FY := fun p hp ↦
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hX_le : (∑ i ∈ FX, ⟪b_X i, ε ω⟫_ℝ ^ 2) ≤ ‖ε ω‖ ^ 2 := by
      have hb : HasSum (fun i : ι_X ↦ ⟪b_X i, ε ω⟫_ℝ ^ 2) (‖ε ω‖ ^ 2) := by
        have h0 := b_X.hasSum_inner_mul_inner (ε ω) (ε ω)
        rw [real_inner_self_eq_norm_sq] at h0
        exact h0.congr_fun fun i ↦ by rw [real_inner_comm (b_X i) (ε ω), sq]
      exact (Summable.sum_le_tsum FX (fun _ _ ↦ sq_nonneg _) hb.summable).trans_eq hb.tsum_eq
    have hY_le : (∑ j ∈ FY, ⟪b_Y j, ξ ω⟫_ℝ ^ 2) ≤ ‖ξ ω‖ ^ 2 := by
      have hb : HasSum (fun j : ι_Y ↦ ⟪b_Y j, ξ ω⟫_ℝ ^ 2) (‖ξ ω‖ ^ 2) := by
        have h0 := b_Y.hasSum_inner_mul_inner (ξ ω) (ξ ω)
        rw [real_inner_self_eq_norm_sq] at h0
        exact h0.congr_fun fun j ↦ by rw [real_inner_comm (b_Y j) (ξ ω), sq]
      exact (Summable.sum_le_tsum FY (fun _ _ ↦ sq_nonneg _) hb.summable).trans_eq hb.tsum_eq
    calc (∑ p ∈ F, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2)
        ≤ ∑ p ∈ FX ×ˢ FY, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (sq_nonneg _)
            (sq_nonneg _)
      _ = (∑ i ∈ FX, ⟪b_X i, ε ω⟫_ℝ ^ 2) * (∑ j ∈ FY, ⟪b_Y j, ξ ω⟫_ℝ ^ 2) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum FY (fun j ↦ ⟪b_Y j, ξ ω⟫_ℝ ^ 2) (⟪b_X i, ε ω⟫_ℝ ^ 2)).symm
      _ ≤ ‖ε ω‖ ^ 2 * ‖ξ ω‖ ^ 2 :=
          mul_le_mul hX_le hY_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hsum : Summable (fun p : ι_X × ι_Y ↦
      ∫ ω, ⟪b_X p.1, ε ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ ω⟫_ℝ ^ 2 ∂P) :=
    summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hsum_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hsum_le⟩

/-- Converts Condition (iv) (`article.tex:727–730`) on any orthonormal bases `(emb_X, b_X)` and
`(emb_Y, b_Y)` into uniform `seqHSBasis`-tail decay for both the centered outer-product random
variables in `HSOp SeqL2 SeqL2` and their conjugated trace-class covariance operators. -/
theorem tendsto_seqHSBasis_tail_of_double_tail {Θ ι_X ι_Y : Type*}
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (emb_X : ι_X ↪ ℕ) (b_X : HilbertBasis ι_X ℝ H_X)
    (emb_Y : ι_Y ↪ ℕ) (b_Y : HilbertBasis ι_Y ℝ H_Y)
    {ε : Θ → Ω → H_X} {ξ : Θ → Ω → H_Y}
    (hε_asm : ∀ θ, AEStronglyMeasurable (ε θ) (P θ))
    (hξ_asm : ∀ θ, AEStronglyMeasurable (ξ θ) (P θ))
    {M_2 : ℝ} (_hM2_nn : 0 ≤ M_2)
    (hW_lp2 : ∀ θ, MemLp (fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)) 2 (P θ))
    (hM2 : ∀ θ, ∫ ω, ‖ε θ ω‖ ^ 2 * ‖ξ θ ω‖ ^ 2 ∂P θ ≤ M_2)
    (htail : Tendsto (fun K : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
        ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0)) :
    let Φ := hsConjIsometry emb_X b_X emb_Y b_Y
    Tendsto (fun N : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ∫ ω,
        ⟪Φ (hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)),
          seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ,
        ⟪(tcConjByIsometry Φ (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ))).op (seqHSBasis (N + k)),
          seqHSBasis (N + k)⟫_ℝ)) atTop (𝓝 0) := by
  classical
  intro Φ
  have hdiag_eq : ∀ (θ : Θ) (m : ℕ),
      ⟪(tcConjByIsometry Φ (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ))).op (seqHSBasis m),
        seqHSBasis m⟫_ℝ =
        ∫ ω, ⟪Φ (hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)),
          seqHSBasis m⟫_ℝ ^ 2 ∂P θ := fun θ m ↦ by
    let Wc : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)
    have hWc_lp : MemLp Wc 2 (P θ) := (hW_lp2 θ).sub (memLp_const _)
    have hint_tc : Integrable (fun ω ↦ tcOuter (Wc ω) (Wc ω)) (P θ) :=
      integrable_tcOuter_self_of_memLp hWc_lp
    let ψ : TraceClassOp (HSOp H_X H_Y) →L[ℝ] ℝ :=
      (innerSL ℝ (seqHSBasis m)).comp
        ((ContinuousLinearMap.apply ℝ (HSOp SeqL2 SeqL2) (seqHSBasis m)).comp
          (TraceClassOp.toCLM.comp (tcConjByIsometry Φ).toContinuousLinearMap))
    rw [real_inner_comm (seqHSBasis m)]
    change ψ (∫ ω, tcOuter (Wc ω) (Wc ω) ∂P θ) = _
    rw [← ψ.integral_comp_comm hint_tc]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change ⟪seqHSBasis m, (tcConjByIsometry Φ (tcOuter (Wc ω) (Wc ω))).op (seqHSBasis m)⟫_ℝ = _
    rw [tcConjByIsometry_tcOuter, tcOuter_op_apply, inner_smul_right,
      real_inner_comm (Φ (Wc ω)) (seqHSBasis m), ← sq]
  suffices hmain : Tendsto (fun N : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      ∑' k : ℕ, ∫ ω,
        ⟪Φ (hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)),
          seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ)) atTop (𝓝 0) by
    refine ⟨hmain, hmain.congr fun N ↦ ?_⟩
    congr 1; ext r; simp only [Set.mem_range]
    exact exists_congr fun θ ↦ by rw [tsum_congr fun k ↦ hdiag_eq θ (N + k)]
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have hpt_le : ∀ (θ : Θ) (N : ℕ),
        (∑' k : ℕ, ∫ ω,
          ⟪Φ (hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)),
            seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ) ≤
        (∑' p : {q : ι_X × ι_Y // Nat.sqrt N ≤ emb_X q.1 + emb_Y q.2},
          ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ) := fun θ N ↦ by
      let W : Ω → HSOp H_X H_Y := fun ω ↦ hsOuter (ε θ ω) (ξ θ ω)
      let K_θ : HSOp H_X H_Y := ghcmExpCondCov (P θ) (ε θ) (ξ θ)
      have hΦW_lp : MemLp (fun ω ↦ Φ (W ω)) 2 (P θ) :=
        Φ.toContinuousLinearMap.comp_memLp' (hW_lp2 θ)
      have hvar_le : ∀ m : ℕ,
          (∫ ω, ⟪Φ (W ω - K_θ), seqHSBasis m⟫_ℝ ^ 2 ∂P θ) ≤
            ∫ ω, ⟪Φ (W ω), seqHSBasis m⟫_ℝ ^ 2 ∂P θ := fun m ↦ by
        let L_m : HSOp SeqL2 SeqL2 →L[ℝ] ℝ := innerSL ℝ (seqHSBasis m)
        have hm_lp : MemLp (fun ω ↦ ⟪seqHSBasis m, Φ (W ω)⟫_ℝ) 2 (P θ) := L_m.comp_memLp' hΦW_lp
        have hm_eq : (fun ω ↦ ⟪seqHSBasis m, Φ (W ω)⟫_ℝ) =
            fun ω ↦ ⟪Φ (W ω), seqHSBasis m⟫_ℝ :=
          funext fun ω ↦ real_inner_comm (Φ (W ω)) (seqHSBasis m)
        have hm_lp' : MemLp (fun ω ↦ ⟪Φ (W ω), seqHSBasis m⟫_ℝ) 2 (P θ) := hm_eq ▸ hm_lp
        have hmean_K : Φ K_θ = ∫ ω, Φ (W ω) ∂P θ :=
          (Φ.toContinuousLinearMap.integral_comp_comm ((hW_lp2 θ).integrable one_le_two)).symm
        have hmean_m : ⟪Φ K_θ, seqHSBasis m⟫_ℝ = ∫ ω, ⟪Φ (W ω), seqHSBasis m⟫_ℝ ∂P θ := by
          rw [real_inner_comm (seqHSBasis m) (Φ K_θ), hmean_K]
          change L_m (∫ ω, Φ (W ω) ∂P θ) = _
          rw [← L_m.integral_comp_comm (hΦW_lp.integrable one_le_two)]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only [L_m]; exact real_inner_comm (Φ (W ω)) (seqHSBasis m))
        have hexp : ∀ ω, ⟪Φ (W ω - K_θ), seqHSBasis m⟫_ℝ ^ 2 =
            ⟪Φ (W ω), seqHSBasis m⟫_ℝ ^ 2 -
              (2 * ⟪Φ K_θ, seqHSBasis m⟫_ℝ) * ⟪Φ (W ω), seqHSBasis m⟫_ℝ +
              ⟪Φ K_θ, seqHSBasis m⟫_ℝ ^ 2 := fun ω ↦ by
          rw [map_sub, inner_sub_left]; ring
        simp_rw [hexp]
        have hsq_i := hm_lp'.integrable_norm_pow (by norm_num)
        have hsq_i' : Integrable (fun ω ↦ ⟪Φ (W ω), seqHSBasis m⟫_ℝ ^ 2) (P θ) := by
          simpa only [Real.norm_eq_abs, sq_abs] using hsq_i
        have hlin_i : Integrable
            (fun ω ↦ (2 * ⟪Φ K_θ, seqHSBasis m⟫_ℝ) * ⟪Φ (W ω), seqHSBasis m⟫_ℝ) (P θ) :=
          (hm_lp'.integrable one_le_two).const_mul (2 * ⟪Φ K_θ, seqHSBasis m⟫_ℝ)
        have hsub_i : Integrable
            (fun ω ↦ ⟪Φ (W ω), seqHSBasis m⟫_ℝ ^ 2 -
              (2 * ⟪Φ K_θ, seqHSBasis m⟫_ℝ) * ⟪Φ (W ω), seqHSBasis m⟫_ℝ) (P θ) :=
          hsq_i'.sub hlin_i
        rw [integral_add hsub_i (integrable_const (⟪Φ K_θ, seqHSBasis m⟫_ℝ ^ 2)),
          integral_sub hsq_i' hlin_i, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, ← hmean_m]
        linarith [sq_nonneg ⟪Φ K_θ, seqHSBasis m⟫_ℝ]
      have hsum_all := (summable_double_basis_moment b_X b_Y (hε_asm θ) (hξ_asm θ) (hW_lp2 θ)).1
      have hsum_sub : Summable (fun p : {q : ι_X × ι_Y // Nat.sqrt N ≤ emb_X q.1 + emb_Y q.2} ↦
          ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ) :=
        hsum_all.subtype _
      have hsum_ΦWc : Summable (fun k : ℕ ↦
          ∫ ω, ⟪Φ (W ω - K_θ), seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ) := by
        have hcov_sum := summable_norm_inner_apply_of_mem_traceClass
          (tcConjByIsometry Φ (ghcmCenteredPopCov (P θ) (ε θ) (ξ θ))).mem_traceClass seqHSBasis
        have hshift := (summable_nat_add_iff N).2 hcov_sum
        refine Summable.of_nonneg_of_le
          (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun k ↦ ?_)
          (hshift.congr fun k ↦ by rw [Nat.add_comm])
        rw [← hdiag_eq θ (N + k), real_inner_comm (seqHSBasis (N + k)), Real.norm_eq_abs]
        exact le_abs_self _
      refine hsum_ΦWc.tsum_le_of_sum_le fun F ↦ ?_
      let g : {q : ι_X × ι_Y // Nat.sqrt N ≤ emb_X q.1 + emb_Y q.2} → ℝ :=
        fun p ↦ ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ
      let F_pos := F.filter fun k : ℕ ↦
        (∃ i : ι_X, emb_X i = (hsSquareEquiv (N + k)).1) ∧
          (∃ j : ι_Y, emb_Y j = (hsSquareEquiv (N + k)).2)
      have hzero_outside : ∀ k ∈ F, k ∉ F_pos →
          (∫ ω, ⟪Φ (W ω), seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ) = 0 := fun k hk hnot ↦ by
        rw [Finset.mem_filter, not_and_or] at hnot
        have hnot' : (hsSquareEquiv (N + k)).1 ∉ Set.range emb_X ∨
            (hsSquareEquiv (N + k)).2 ∉ Set.range emb_Y := by
          rcases hnot with h1 | h2
          · exact False.elim (h1 hk)
          · exact not_and_or.1 h2
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [W, Φ, Pi.zero_apply]
        rw [hsConjIsometry_hsOuter, seqHSBasis_apply, inner_hsOuter]
        rcases hnot' with h1 | h2
        · rw [inner_embedToSeqL2_seqL2Basis_of_notMem emb_X b_X _ h1]; ring
        · rw [inner_embedToSeqL2_seqL2Basis_of_notMem emb_Y b_Y _ h2]; ring
      let ι_map : ∀ k ∈ F_pos, {q : ι_X × ι_Y // Nat.sqrt N ≤ emb_X q.1 + emb_Y q.2} :=
        fun k hk ↦
          let hmem := (Finset.mem_filter.1 hk).2
          ⟨(hmem.1.choose, hmem.2.choose), by
            have h1 : emb_X hmem.1.choose = (hsSquareEquiv (N + k)).1 := hmem.1.choose_spec
            have h2 : emb_Y hmem.2.choose = (hsSquareEquiv (N + k)).2 := hmem.2.choose_spec
            have hle1 : Nat.sqrt N ≤ Nat.sqrt (N + k) := Nat.sqrt_le_sqrt (Nat.le_add_right N k)
            have hle2 := sqrt_le_add_hsSquareEquiv (N + k)
            dsimp only
            rw [h1, h2]
            omega⟩
      calc (∑ k ∈ F, ∫ ω, ⟪Φ (W ω - K_θ), seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ)
          ≤ ∑ k ∈ F, ∫ ω, ⟪Φ (W ω), seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ :=
            Finset.sum_le_sum fun k _ ↦ hvar_le (N + k)
        _ = ∑ k ∈ F_pos, ∫ ω, ⟪Φ (W ω), seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ := by
            symm
            exact Finset.sum_subset (Finset.filter_subset _ F) hzero_outside
        _ = ∑ k ∈ F_pos.attach, g (ι_map k.1 k.2) := by
            rw [← Finset.sum_attach F_pos]
            refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
            let i_X := ((Finset.mem_filter.1 hk).2).1.choose
            let j_Y := ((Finset.mem_filter.1 hk).2).2.choose
            have hi_X : emb_X i_X = (hsSquareEquiv (N + k)).1 :=
              ((Finset.mem_filter.1 hk).2).1.choose_spec
            have hj_Y : emb_Y j_Y = (hsSquareEquiv (N + k)).2 :=
              ((Finset.mem_filter.1 hk).2).2.choose_spec
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            change ⟪Φ (W ω), seqHSBasis (N + k)⟫_ℝ ^ 2 =
              ⟪b_X i_X, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y j_Y, ξ θ ω⟫_ℝ ^ 2
            dsimp only [W, Φ]
            rw [hsConjIsometry_hsOuter, seqHSBasis_apply, inner_hsOuter, ← hi_X, ← hj_Y,
              inner_embedToSeqL2_seqL2Basis_emb, inner_embedToSeqL2_seqL2Basis_emb,
              real_inner_comm (b_X i_X) (ε θ ω), real_inner_comm (b_Y j_Y) (ξ θ ω), mul_pow]
        _ = ∑ p ∈ F_pos.attach.image (fun k ↦ ι_map k.1 k.2), g p := by
            symm
            refine Finset.sum_image fun ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ hEq ↦ Subtype.ext ?_
            have hm₁ := (Finset.mem_filter.1 hk₁).2
            have hm₂ := (Finset.mem_filter.1 hk₂).2
            have hpEq : (hm₁.1.choose, hm₁.2.choose) = (hm₂.1.choose, hm₂.2.choose) :=
              congrArg Subtype.val hEq
            have hsqEq : hsSquareEquiv (N + k₁) = hsSquareEquiv (N + k₂) :=
              Prod.ext
                (hm₁.1.choose_spec.symm.trans
                  ((congrArg (emb_X ∘ Prod.fst) hpEq).trans hm₂.1.choose_spec))
                (hm₁.2.choose_spec.symm.trans
                  ((congrArg (emb_Y ∘ Prod.snd) hpEq).trans hm₂.2.choose_spec))
            exact Nat.add_left_cancel (hsSquareEquiv.injective hsqEq)
        _ ≤ ∑' p : {q : ι_X × ι_Y // Nat.sqrt N ≤ emb_X q.1 + emb_Y q.2}, g p :=
            Summable.sum_le_tsum _ (fun _ _ ↦ integral_nonneg fun _ ↦
              mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_sub
    have hbdd_double : ∀ K : ℕ, BddAbove (Set.range fun θ : Θ ↦
        ∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
          ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ) := fun K ↦
      ⟨M_2, by
        rintro _ ⟨θ, rfl⟩
        have ⟨hsum_all, hle_all⟩ :=
          summable_double_basis_moment b_X b_Y (hε_asm θ) (hξ_asm θ) (hW_lp2 θ)
        have hsub_le : (∑' p : {q : ι_X × ι_Y // K ≤ emb_X q.1 + emb_Y q.2},
            ∫ ω, ⟪b_X p.1.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.1.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ) ≤
            ∑' p : ι_X × ι_Y, ∫ ω, ⟪b_X p.1, ε θ ω⟫_ℝ ^ 2 * ⟪b_Y p.2, ξ θ ω⟫_ℝ ^ 2 ∂P θ :=
          (hsum_all.subtype _).tsum_le_of_sum_le fun F ↦ by
            have h1 := Summable.sum_le_tsum (F.map ⟨Subtype.val, Subtype.val_injective⟩)
              (fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_all
            rwa [Finset.sum_map] at h1
        exact (hsub_le.trans hle_all).trans (hM2 θ)⟩
    have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      exact ⟨K * K, fun N hN ↦ Nat.le_sqrt.2 hN⟩
    refine squeeze_zero
      (fun N ↦ Real.sSup_nonneg (by
        rintro _ ⟨θ, rfl⟩
        exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
      (fun N ↦ csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨θ, rfl⟩
        exact (hpt_le θ N).trans (le_csSup (hbdd_double (Nat.sqrt N)) ⟨θ, rfl⟩)))
      (htail.comp hsqrt_atTop)
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hemp : ∀ N : ℕ, (Set.range fun θ : Θ ↦
        ∑' k : ℕ, ∫ ω,
          ⟪Φ (hsOuter (ε θ ω) (ξ θ ω) - ghcmExpCondCov (P θ) (ε θ) (ξ θ)),
            seqHSBasis (N + k)⟫_ℝ ^ 2 ∂P θ) = ∅ := fun _ ↦ Set.range_eq_empty _
    simp_rw [hemp, Real.sSup_empty]
    exact tendsto_const_nhds

end PopOperators

end GHCMPopCovAndMSPE


end Papers.arxiv_2101_07108
