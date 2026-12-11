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

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import Papers.arxiv_2101_07108.GaussianBasisDependence

/-!
# Hilbert–Schmidt Hilbert Space `HSOp` and Separable Isometric Embedding into `SeqL2`

Operator-space infrastructure for the Generalised Hilbertian Covariance Measure (GHCM) in
**Sections 3–4** and **Appendix C** of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`):

1. **Countable Hilbert bases and isometric embedding into `SeqL2`**: `countable_hilbertBasis_index`,
   `embedToSeqL2`, `exists_hilbertBasis_embedding_nat`.
2. **`HSOp H_X H_Y`**: the separable complete real Hilbert space $\mathrm{HS}(\mathcal{H}_X,
   \mathcal{H}_Y)$ of Hilbert–Schmidt operators with rank-one outer products `hsOuter x y`
   ($x \otimes y : u \mapsto \langle x, u \rangle y$), inner-product factorization
   $\langle x_1 \otimes y_1, x_2 \otimes y_2 \rangle_{\mathrm{HS}} = \langle x_1, x_2 \rangle
   \langle y_1, y_2 \rangle$, and tensor-product orthonormal basis `hsHilbertBasis`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace lp

namespace Papers.arxiv_2101_07108

/-! ## 1. Countable Hilbert Bases and Isometric Embedding into `SeqL2` -/

/-- On a separable real inner product space, the index type of any `HilbertBasis` is countable. -/
theorem countable_hilbertBasis_index {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private noncomputable def embedToLpNat {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) : H →ₗᵢ[ℝ] ℓ^2(ℕ, ℝ) where
  toFun x :=
    ⟨fun n : ℕ ↦ by
      classical
      exact if hn : ∃ i : κ, emb i = n then ⟪b hn.choose, x⟫_ℝ else 0, by
      classical
      let c : ℕ → ℝ := fun n ↦ if hn : ∃ i : κ, emb i = n then ⟪b hn.choose, x⟫_ℝ else 0
      have hc_emb : ∀ i : κ, c (emb i) = ⟪b i, x⟫_ℝ := fun i ↦ by
        have hex : ∃ j : κ, emb j = emb i := ⟨i, rfl⟩
        simp only [c, dite_eq_left hex, emb.injective hex.choose_spec]
      have hsupp : Function.support (fun n : ℕ ↦ |c n| ^ (2 : ℝ)) ⊆ Set.range emb := by
        intro n hn
        rw [Function.mem_support] at hn
        by_contra hnot
        have hc0 : c n = 0 := dite_eq_right hnot
        simp [hc0] at hn
      let e_range : κ ≃ Set.range emb := Equiv.ofInjective emb emb.injective
      have hhas : HasSum (fun n : ℕ ↦ |c n| ^ (2 : ℝ)) (‖x‖ ^ 2) := by
        rw [← hasSum_subtype_iff_of_support_subset hsupp, ← e_range.hasSum_iff]
        have hb_sum : HasSum (fun i : κ ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
          simpa only [real_inner_comm x (b _), ← sq, real_inner_self_eq_norm_sq] using
            b.hasSum_inner_mul_inner x x
        refine hb_sum.congr_fun fun i ↦ ?_
        change |c (emb i)| ^ (2 : ℝ) = ⟪b i, x⟫_ℝ ^ 2
        rw [hc_emb, Real.rpow_two, sq_abs]
      exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
        (by simpa [c, Real.norm_eq_abs] using hhas.summable)⟩
  map_add' x y := by
    classical
    ext n
    simp only [lp.coeFn_add, Pi.add_apply]
    split_ifs with hn
    · exact inner_add_right _ _ _
    · simp
  map_smul' r x := by
    classical
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with hn
    · exact inner_smul_right _ _ _
    · simp
  norm_map' x := by
    classical
    let c : ℕ → ℝ := fun n ↦ if hn : ∃ i : κ, emb i = n then ⟪b hn.choose, x⟫_ℝ else 0
    have hc_emb : ∀ i : κ, c (emb i) = ⟪b i, x⟫_ℝ := fun i ↦ by
      have hex : ∃ j : κ, emb j = emb i := ⟨i, rfl⟩
      simp only [c, dite_eq_left hex, emb.injective hex.choose_spec]
    have hsupp : Function.support (fun n : ℕ ↦ |c n| ^ (2 : ℝ)) ⊆ Set.range emb := by
      intro n hn
      rw [Function.mem_support] at hn
      by_contra hnot
      have hc0 : c n = 0 := dite_eq_right hnot
      simp [hc0] at hn
    let e_range : κ ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    have hhas : HasSum (fun n : ℕ ↦ |c n| ^ (2 : ℝ)) (‖x‖ ^ 2) := by
      rw [← hasSum_subtype_iff_of_support_subset hsupp, ← e_range.hasSum_iff]
      have hb_sum : HasSum (fun i : κ ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
        simpa only [real_inner_comm x (b _), ← sq, real_inner_self_eq_norm_sq] using
          b.hasSum_inner_mul_inner x x
      refine hb_sum.congr_fun fun i ↦ ?_
      change |c (emb i)| ^ (2 : ℝ) = ⟪b i, x⟫_ℝ ^ 2
      rw [hc_emb, Real.rpow_two, sq_abs]
    let fx : ℓ^2(ℕ, ℝ) := ⟨c, (memℓp_gen_iff (by norm_num)).2
      (by simpa [Real.norm_eq_abs] using hhas.summable)⟩
    have hlp_sum := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) fx
    have hhas' : HasSum (fun n : ℕ ↦ ‖fx n‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ 2) := by
      simpa [fx, Real.norm_eq_abs] using hhas
    have hsq : ‖fx‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.rpow_two] using hlp_sum.unique hhas'
    change ‖fx‖ = ‖x‖
    nlinarith [norm_nonneg fx, norm_nonneg x]

/-- Isometric linear embedding of any real Hilbert space `H` with a `HilbertBasis` indexed by
`emb : κ ↪ ℕ` into `SeqL2` ($\ell^2(\mathbb{N}, \mathbb{R})$). Covers both finite-dimensional
(`Fin d ↪ ℕ`) and infinite-dimensional (`ℕ ↪ ℕ`) separable Hilbert spaces uniformly. -/
noncomputable def embedToSeqL2 {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) : H →ₗᵢ[ℝ] SeqL2 :=
  seqL2Basis.repr.symm.toLinearIsometry.comp (embedToLpNat emb b)

@[simp]
theorem inner_embedToSeqL2_seqL2Basis_emb {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (x : H) (i : κ) :
    ⟪embedToSeqL2 emb b x, seqL2Basis (emb i)⟫_ℝ = ⟪x, b i⟫_ℝ := by
  classical
  have hrepr : ⟪seqL2Basis (emb i), embedToSeqL2 emb b x⟫_ℝ =
      embedToLpNat emb b x (emb i) := by
    rw [← seqL2Basis.repr_apply_apply]
    simp [embedToSeqL2]
  rw [real_inner_comm, hrepr]
  change (if hn : ∃ j : κ, emb j = emb i then ⟪b hn.choose, x⟫_ℝ else 0) = ⟪x, b i⟫_ℝ
  have hex : ∃ j : κ, emb j = emb i := ⟨i, rfl⟩
  rw [dite_eq_left hex, emb.injective hex.choose_spec, real_inner_comm]

theorem inner_embedToSeqL2_seqL2Basis_of_notMem {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (x : H) {n : ℕ} (hn : n ∉ Set.range emb) :
    ⟪embedToSeqL2 emb b x, seqL2Basis n⟫_ℝ = 0 := by
  classical
  have hrepr : ⟪seqL2Basis n, embedToSeqL2 emb b x⟫_ℝ = embedToLpNat emb b x n := by
    rw [← seqL2Basis.repr_apply_apply]
    simp [embedToSeqL2]
  rw [real_inner_comm, hrepr]
  change (if h : ∃ j : κ, emb j = n then ⟪b h.choose, x⟫_ℝ else 0) = 0
  exact dite_eq_right hn

theorem adjoint_embedToSeqL2_comp_self {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) :
    ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap ∘L
      (embedToSeqL2 emb b).toContinuousLinearMap = ContinuousLinearMap.id ℝ H := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, id_apply, adjoint_inner_left]
  exact (embedToSeqL2 emb b).inner_map_map x y

/-- Every separable complete real Hilbert space admits a `HilbertBasis` whose index type embeds into
`ℕ`. -/
theorem exists_hilbertBasis_embedding_nat (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] :
    ∃ (w : Set H) (_ : w ↪ ℕ), Nonempty (HilbertBasis w ℝ H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_hilbertBasis_index b
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  exact ⟨w, ⟨f, hf⟩, ⟨b⟩⟩

/-! ## 2. The Hilbert–Schmidt Hilbert Space `HSOp H_X H_Y` -/

/-- The real Hilbert space $\mathrm{HS}(\mathcal{H}_X, \mathcal{H}_Y)$ of Hilbert–Schmidt operators
from `H_X` to `H_Y`, wrapping the complete `OperatorGauge.Carrier` of
`TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ` with its Hilbert–Schmidt inner product and Borel
$\sigma$-algebra. -/
@[ext]
structure HSOp (H_X H_Y : Type*)
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y] where
  /-- Underlying element of the Hilbert–Schmidt operator-gauge carrier. -/
  carrier : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H_X H_Y).Carrier

namespace HSOp

section Basic

variable {H_X H_Y : Type*}
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]

/-- Underlying bounded linear operator `T.op : H_X →L[ℝ] H_Y` of `T : HSOp H_X H_Y`. -/
@[expose]
noncomputable def op (T : HSOp H_X H_Y) : H_X →L[ℝ] H_Y :=
  T.carrier.toContinuousLinearMap

theorem carrier_injective :
    Function.Injective (HSOp.carrier : HSOp H_X H_Y →
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H_X H_Y).Carrier) :=
  fun _ _ ↦ HSOp.ext

theorem op_injective : Function.Injective (HSOp.op : HSOp H_X H_Y → H_X →L[ℝ] H_Y) :=
  fun _ _ h ↦ HSOp.ext (TauCeti.OperatorGauge.Carrier.ext h)

@[ext]
theorem ext_op {S T : HSOp H_X H_Y} (h : S.op = T.op) : S = T :=
  op_injective h

/-- Construct `HSOp H_X H_Y` from a bounded operator `A : H_X →L[ℝ] H_Y` satisfying
`A.IsHilbertSchmidt`. -/
@[expose]
noncomputable def ofIsHS (A : H_X →L[ℝ] H_Y) (hA : A.IsHilbertSchmidt) : HSOp H_X H_Y :=
  ⟨⟨A, (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff A
    (exists_hilbertBasis ℝ H_X).choose_spec.choose).2 hA⟩⟩

@[simp]
theorem op_ofIsHS (A : H_X →L[ℝ] H_Y) (hA : A.IsHilbertSchmidt) :
    (ofIsHS A hA).op = A := rfl

theorem isHS (T : HSOp H_X H_Y) : T.op.IsHilbertSchmidt :=
  (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T.op
    (exists_hilbertBasis ℝ H_X).choose_spec.choose).1 T.carrier.mem_finiteSubmodule

noncomputable instance : Zero (HSOp H_X H_Y) := ⟨⟨0⟩⟩
noncomputable instance : Add (HSOp H_X H_Y) := ⟨fun S T ↦ ⟨S.carrier + T.carrier⟩⟩
noncomputable instance : Neg (HSOp H_X H_Y) := ⟨fun T ↦ ⟨-T.carrier⟩⟩
noncomputable instance : Sub (HSOp H_X H_Y) := ⟨fun S T ↦ ⟨S.carrier - T.carrier⟩⟩
noncomputable instance {R : Type*} [SMul R ℝ] [SMul R (H_X →L[ℝ] H_Y)]
    [IsScalarTower R ℝ (H_X →L[ℝ] H_Y)] : SMul R (HSOp H_X H_Y) :=
  ⟨fun c T ↦ ⟨c • T.carrier⟩⟩

@[simp] theorem op_zero : (0 : HSOp H_X H_Y).op = 0 := rfl
@[simp] theorem op_add (S T : HSOp H_X H_Y) : (S + T).op = S.op + T.op := rfl
@[simp] theorem op_neg (T : HSOp H_X H_Y) : (-T).op = -T.op := rfl
@[simp] theorem op_sub (S T : HSOp H_X H_Y) : (S - T).op = S.op - T.op := rfl
@[simp] theorem op_smul {R : Type*} [SMul R ℝ] [SMul R (H_X →L[ℝ] H_Y)]
    [IsScalarTower R ℝ (H_X →L[ℝ] H_Y)] (c : R) (T : HSOp H_X H_Y) :
    (c • T).op = c • T.op := rfl

noncomputable instance : AddCommGroup (HSOp H_X H_Y) :=
  carrier_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (HSOp H_X H_Y) :=
  carrier_injective.module ℝ
    { toFun := HSOp.carrier, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

@[simp]
theorem op_sum {ι : Type*} (s : Finset ι) (f : ι → HSOp H_X H_Y) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op :=
  map_sum ({ toFun := HSOp.op, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    HSOp H_X H_Y →+ (H_X →L[ℝ] H_Y)) f s

/-- Additive-group norm on `HSOp H_X H_Y` induced by the Hilbert–Schmidt operator gauge. -/
@[expose]
noncomputable def addGroupNorm : AddGroupNorm (HSOp H_X H_Y) where
  toFun T := ‖T.carrier‖
  map_zero' := norm_zero
  add_le' S T := norm_add_le S.carrier T.carrier
  neg' T := norm_neg T.carrier
  eq_zero_of_map_eq_zero' _ hT := HSOp.ext (norm_eq_zero.mp hT)

noncomputable instance : NormedAddCommGroup (HSOp H_X H_Y) :=
  addGroupNorm.toNormedAddCommGroup

theorem norm_eq_carrier (T : HSOp H_X H_Y) : ‖T‖ = ‖T.carrier‖ := rfl

theorem dist_eq_carrier (S T : HSOp H_X H_Y) : dist S T = dist S.carrier T.carrier := rfl

theorem norm_eq_hilbertSchmidtNorm (T : HSOp H_X H_Y) :
    ‖T‖ = T.op.hilbertSchmidtNorm := by
  rw [norm_eq_carrier, TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt]
  rfl

theorem norm_op_le (T : HSOp H_X H_Y) : ‖T.op‖ ≤ ‖T‖ :=
  TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le T.carrier

noncomputable instance : Inner ℝ (HSOp H_X H_Y) :=
  ⟨fun S T ↦ S.op.hilbertSchmidtInner T.op⟩

theorem inner_def (S T : HSOp H_X H_Y) :
    ⟪S, T⟫_ℝ = S.op.hilbertSchmidtInner T.op := rfl

theorem inner_eq_tsum {ι : Type*} (S T : HSOp H_X H_Y) (b : HilbertBasis ι ℝ H_X) :
    ⟪S, T⟫_ℝ = ∑' i : ι, ⟪S.op (b i), T.op (b i)⟫_ℝ :=
  hilbertSchmidtInner_eq_tsum S.isHS T.isHS b

noncomputable instance : InnerProductSpace ℝ (HSOp H_X H_Y) where
  norm_smul_le c T := norm_smul_le c T.carrier
  norm_sq_eq_re_inner S := by
    rw [RCLike.re_to_real, inner_def, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      norm_eq_hilbertSchmidtNorm]
    simp
  conj_inner_symm S T := hilbertSchmidtInner_conj_symm S.op T.op
  add_left S₁ S₂ T := hilbertSchmidtInner_add_left S₁.isHS S₂.isHS T.isHS
  smul_left S T c := hilbertSchmidtInner_smul_left c S.op T.op

instance : CompleteSpace (HSOp H_X H_Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).carrier) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨L⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  exact Metric.tendsto_nhds.1 hL ε hε

end Basic

end HSOp

/-! ### Rank-one outer products and orthonormal basis of `HSOp H_X H_Y` -/

section HSOuter

variable {H_X H_Y : Type*}
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y] [CompleteSpace H_Y]

omit [CompleteSpace H_Y] in
theorem isHilbertSchmidt_rankOne (x : H_X) (y : H_Y) :
    (InnerProductSpace.rankOne ℝ y x : H_X →L[ℝ] H_Y).IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis ℝ H_X).choose_spec.choose
  rw [isHilbertSchmidt_iff, hilbertSchmidtEnergy_def]
  have hhas : HasSum (fun i ↦ (⟪x, b₀ i⟫_ℝ * ‖y‖) ^ 2) ((‖x‖ * ‖y‖) ^ 2) := by
    have hb : HasSum (fun i ↦ ⟪x, b₀ i⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
      simpa only [real_inner_comm x (b₀ _), ← sq, real_inner_self_eq_norm_sq] using
        b₀.hasSum_inner_mul_inner x x
    simpa only [mul_pow] using hb.mul_right (‖y‖ ^ 2)
  have heq : (∑' i, ‖(InnerProductSpace.rankOne ℝ y x) (b₀ i)‖ₑ ^ 2) =
      ENNReal.ofReal ((‖x‖ * ‖y‖) ^ 2) := by
    rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable]
    refine tsum_congr fun i ↦ ?_
    rw [InnerProductSpace.rankOne_apply, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [mul_pow, sq_abs, mul_pow]
  rw [heq]
  exact ENNReal.ofReal_ne_top

/-- Rank-one Hilbert–Schmidt outer product `x ⊗ y : HSOp H_X H_Y` acting by
`(x ⊗ y)(u) = ⟪x, u⟫_ℝ • y` (`article.tex:531, 2202`). -/
@[expose]
noncomputable def hsOuter (x : H_X) (y : H_Y) : HSOp H_X H_Y :=
  HSOp.ofIsHS (InnerProductSpace.rankOne ℝ y x) (isHilbertSchmidt_rankOne x y)

@[simp]
theorem hsOuter_op (x : H_X) (y : H_Y) :
    (hsOuter x y).op = InnerProductSpace.rankOne ℝ y x := rfl

@[simp]
theorem hsOuter_op_apply (x u : H_X) (y : H_Y) :
    (hsOuter x y).op u = ⟪x, u⟫_ℝ • y := rfl

/-- Riesz identity in $\mathrm{HS}(\mathcal{H}_X, \mathcal{H}_Y)$:
$\langle T, x \otimes y \rangle_{\mathrm{HS}} = \langle T x, y \rangle$. -/
theorem inner_hsOuter_right (T : HSOp H_X H_Y) (x : H_X) (y : H_Y) :
    ⟪T, hsOuter x y⟫_ℝ = ⟪T.op x, y⟫_ℝ := by
  let b₀ := (exists_hilbertBasis ℝ H_X).choose_spec.choose
  rw [HSOp.inner_eq_tsum T (hsOuter x y) b₀]
  have hterm : (fun i ↦ ⟪T.op (b₀ i), (hsOuter x y).op (b₀ i)⟫_ℝ) =
      fun i ↦ ⟪x, b₀ i⟫_ℝ * ⟪b₀ i, ContinuousLinearMap.adjoint T.op y⟫_ℝ := by
    ext i
    rw [hsOuter_op_apply, inner_smul_right, adjoint_inner_right]
  rw [hterm, b₀.tsum_inner_mul_inner x (ContinuousLinearMap.adjoint T.op y), adjoint_inner_right]

theorem inner_hsOuter_left (x : H_X) (y : H_Y) (T : HSOp H_X H_Y) :
    ⟪hsOuter x y, T⟫_ℝ = ⟪T.op x, y⟫_ℝ := by
  rw [real_inner_comm, inner_hsOuter_right]

/-- Inner product of rank-one outer products (`article.tex:3084`):
$\langle x_1 \otimes y_1, x_2 \otimes y_2 \rangle_{\mathrm{HS}} =
\langle x_1, x_2 \rangle \langle y_1, y_2 \rangle$. -/
@[simp]
theorem inner_hsOuter (x₁ x₂ : H_X) (y₁ y₂ : H_Y) :
    ⟪hsOuter x₁ y₁, hsOuter x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ * ⟪y₁, y₂⟫_ℝ := by
  rw [inner_hsOuter_right, hsOuter_op_apply, inner_smul_left, RCLike.conj_to_real]

@[simp]
theorem norm_hsOuter (x : H_X) (y : H_Y) : ‖hsOuter x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖hsOuter x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_hsOuter, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_pow]
  nlinarith [norm_nonneg (hsOuter x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

@[simp]
theorem hsOuter_zero_left (y : H_Y) : hsOuter (0 : H_X) y = 0 := by
  apply HSOp.ext_op; ext u; simp

@[simp]
theorem hsOuter_zero_right (x : H_X) : hsOuter x (0 : H_Y) = 0 := by
  apply HSOp.ext_op; ext u; simp

theorem hsOuter_add_left (x₁ x₂ : H_X) (y : H_Y) :
    hsOuter (x₁ + x₂) y = hsOuter x₁ y + hsOuter x₂ y := by
  apply HSOp.ext_op; ext u
  change ⟪x₁ + x₂, u⟫_ℝ • y = ⟪x₁, u⟫_ℝ • y + ⟪x₂, u⟫_ℝ • y
  rw [inner_add_left, add_smul]

theorem hsOuter_add_right (x : H_X) (y₁ y₂ : H_Y) :
    hsOuter x (y₁ + y₂) = hsOuter x y₁ + hsOuter x y₂ := by
  apply HSOp.ext_op; ext u
  change ⟪x, u⟫_ℝ • (y₁ + y₂) = ⟪x, u⟫_ℝ • y₁ + ⟪x, u⟫_ℝ • y₂
  rw [smul_add]

theorem hsOuter_sub_left (x₁ x₂ : H_X) (y : H_Y) :
    hsOuter (x₁ - x₂) y = hsOuter x₁ y - hsOuter x₂ y := by
  apply HSOp.ext_op; ext u
  change ⟪x₁ - x₂, u⟫_ℝ • y = ⟪x₁, u⟫_ℝ • y - ⟪x₂, u⟫_ℝ • y
  rw [inner_sub_left, sub_smul]

theorem hsOuter_sub_right (x : H_X) (y₁ y₂ : H_Y) :
    hsOuter x (y₁ - y₂) = hsOuter x y₁ - hsOuter x y₂ := by
  apply HSOp.ext_op; ext u
  change ⟪x, u⟫_ℝ • (y₁ - y₂) = ⟪x, u⟫_ℝ • y₁ - ⟪x, u⟫_ℝ • y₂
  rw [smul_sub]

theorem hsOuter_smul_left (c : ℝ) (x : H_X) (y : H_Y) :
    hsOuter (c • x) y = c • hsOuter x y := by
  apply HSOp.ext_op; ext u
  change ⟪c • x, u⟫_ℝ • y = c • (⟪x, u⟫_ℝ • y)
  rw [inner_smul_left, RCLike.conj_to_real, mul_smul]

theorem hsOuter_smul_right (c : ℝ) (x : H_X) (y : H_Y) :
    hsOuter x (c • y) = c • hsOuter x y := by
  apply HSOp.ext_op; ext u
  change ⟪x, u⟫_ℝ • (c • y) = c • (⟪x, u⟫_ℝ • y)
  rw [smul_comm c]

/-- `hsOuter` packaged as a continuous bilinear map `H_X →L[ℝ] H_Y →L[ℝ] HSOp H_X H_Y`. -/
noncomputable def hsOuterCLM : H_X →L[ℝ] H_Y →L[ℝ] HSOp H_X H_Y :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ hsOuter x y
          map_add' := hsOuter_add_right x
          map_smul' := fun c y ↦ hsOuter_smul_right c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ hsOuter_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ hsOuter_smul_left c x y }
    1 (fun x y ↦ by simp [norm_hsOuter])

@[simp]
theorem hsOuterCLM_apply (x : H_X) (y : H_Y) : hsOuterCLM x y = hsOuter x y := by
  simp [hsOuterCLM]

theorem continuous_hsOuter : Continuous (fun p : H_X × H_Y ↦ hsOuter p.1 p.2) :=
  hsOuterCLM.isBoundedBilinearMap.continuous

/-- Tensor-product orthonormal Hilbert basis `(e_{X,i} ⊗ e_{Y,j})_{(i, j)}` of
`HSOp H_X H_Y` induced by orthonormal bases `b_X` of `H_X` and `b_Y` of `H_Y`. -/
noncomputable def hsHilbertBasis {ι_X ι_Y : Type*}
    (b_X : HilbertBasis ι_X ℝ H_X) (b_Y : HilbertBasis ι_Y ℝ H_Y) :
    HilbertBasis (ι_X × ι_Y) ℝ (HSOp H_X H_Y) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p : ι_X × ι_Y ↦ hsOuter (b_X p.1) (b_Y p.2))
    (by
      classical
      refine orthonormal_iff_ite.2 fun p q ↦ ?_
      rw [inner_hsOuter, orthonormal_iff_ite.1 b_X.orthonormal p.1 q.1,
        orthonormal_iff_ite.1 b_Y.orthonormal p.2 q.2]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
      · have hpq : p = q := Prod.ext h1 h2
        simp [hpq]
      · have hne : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
        simp [hne, h1, h2]
      · have hne : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
        simp [hne, h1]
      · have hne : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
        simp [hne, h1])
    (by
      rw [Submodule.eq_bot_iff]
      intro T hT
      apply HSOp.ext_op
      have hcol : ∀ i : ι_X, T.op (b_X i) = 0 := fun i ↦ by
        have hsumY := b_Y.hasSum_repr (T.op (b_X i))
        have hzeroY : HasSum (fun j : ι_Y ↦ (b_Y.repr (T.op (b_X i)) j) • b_Y j) 0 :=
          hasSum_zero.congr_fun fun j ↦ by
            have horth := (Submodule.mem_orthogonal _ T).1 hT (hsOuter (b_X i) (b_Y j))
              (Submodule.subset_span ⟨(i, j), rfl⟩)
            rw [inner_hsOuter_left, real_inner_comm] at horth
            rw [b_Y.repr_apply_apply, horth, zero_smul]
        exact hsumY.unique hzeroY
      ext x
      have hsum := (b_X.hasSum_repr x).mapL T.op
      have hzero : HasSum (fun i : ι_X ↦ T.op ((b_X.repr x i) • b_X i)) 0 :=
        hasSum_zero.congr_fun fun i ↦ by rw [map_smul, hcol i, smul_zero]
      rw [HSOp.op_zero, zero_apply]
      exact hsum.unique hzero)

@[simp]
theorem hsHilbertBasis_apply {ι_X ι_Y : Type*}
    (b_X : HilbertBasis ι_X ℝ H_X) (b_Y : HilbertBasis ι_Y ℝ H_Y) (p : ι_X × ι_Y) :
    hsHilbertBasis b_X b_Y p = hsOuter (b_X p.1) (b_Y p.2) := by
  simp [hsHilbertBasis]

instance instSeparableSpaceHSOp [SecondCountableTopology H_X] [SecondCountableTopology H_Y] :
    TopologicalSpace.SeparableSpace (HSOp H_X H_Y) := by
  obtain ⟨w_X, b_X, -⟩ := exists_hilbertBasis ℝ H_X
  obtain ⟨w_Y, b_Y, -⟩ := exists_hilbertBasis ℝ H_Y
  have : Countable w_X := countable_hilbertBasis_index b_X
  have : Countable w_Y := countable_hilbertBasis_index b_Y
  have hlp : TopologicalSpace.SeparableSpace ℓ^2(w_X × w_Y, ℝ) :=
    lp.separableSpace (p := 2) (E := fun _ : w_X × w_Y ↦ ℝ) (by norm_num)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℓ^2(w_X × w_Y, ℝ)
  let Φ := (hsHilbertBasis b_X b_Y).repr.symm
  refine ⟨⟨Φ '' D, hDc.image Φ, ?_⟩⟩
  exact Φ.surjective.denseRange.dense_image Φ.continuous hDd

instance instSecondCountableTopologyHSOp
    [SecondCountableTopology H_X] [SecondCountableTopology H_Y] :
    SecondCountableTopology (HSOp H_X H_Y) :=
  UniformSpace.secondCountable_of_separable (HSOp H_X H_Y)

noncomputable instance instMeasurableSpaceHSOp : MeasurableSpace (HSOp H_X H_Y) :=
  borel (HSOp H_X H_Y)

instance instBorelSpaceHSOp : BorelSpace (HSOp H_X H_Y) := ⟨rfl⟩

end HSOuter

end Papers.arxiv_2101_07108
