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

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import Papers.arxiv_2101_07108.HSOpSpace
public import Papers.arxiv_2101_07108.UniformHilbertCLT

/-!
# Trace-Class Banach Space `TraceClassOp` and Fugarolas (1983) Schauder Basis

Trace-class operator-space infrastructure for the Generalised Hilbertian Covariance Measure (GHCM)
in **Sections 3–4** and **Appendix C** of Lundborg, Shah, and Peters (2021/2022), *Conditional
Independence Testing in Hilbert Spaces with Applications to Functional Data Analysis*
(`arXiv:2101.07108v3`):

1. **`SchauderBasis.separableSpace`**: any normed real space admitting a `SchauderBasis` is
   separable.
2. **`TraceClassOp H`**: the complete real Banach space of trace-class endomorphisms on $H$ with
   trace norm $\lVert \cdot \rVert_{\mathrm{TR}}$, rank-one outer products `tcOuter u v`
   ($u \otimes_H v$), isometric conjugation `traceClassConjIsometry` into `TraceClassOp SeqL2`, and
   contractive retraction `traceClassRetrCLM`.
3. **Fugarolas (1983, Proposition 3.1) square-shell Schauder basis** `traceClassSchauderBasis`
   (`article.tex:3025, 3037`), establishing separability and `SecondCountableTopology` for
   `TraceClassOp H` on every separable real Hilbert space $H$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_07108

/-! ## 1. Separability from a Schauder Basis and `TraceClassOp H` -/

/-- Any normed real space admitting a `SchauderBasis` is separable. -/
theorem SchauderBasis.separableSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sb : SchauderBasis E) : TopologicalSpace.SeparableSpace E := by
  let D : Set E := ⋃ K : ℕ, Set.range (fun q : Fin K → ℚ ↦ ∑ k : Fin K, (q k : ℝ) • sb.vec k)
  have hD_count : D.Countable := Set.countable_iUnion fun _ ↦ Set.countable_range _
  refine ⟨⟨D, hD_count, Metric.dense_iff.2 fun x ε hε ↦ ?_⟩⟩
  have hlim : Tendsto (fun K : ℕ ↦ sb.partialProj K x) atTop (𝓝 x) := by
    simpa only [SchauderBasis.partialProj_apply] using sb.tendsto_partialSum x
  obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)).exists
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · refine ⟨0, Metric.mem_ball.2 ?_, Set.mem_iUnion.2 ⟨0, 0, by simp⟩⟩
    have hK0 : dist (0 : E) x < ε / 2 := by
      simpa [SchauderBasis.partialProj_apply] using hK
    exact hK0.trans (half_lt_self hε)
  · have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hq_ex : ∀ k : Fin K, ∃ q : ℚ,
        |(q : ℝ) - sb.coord k x| < ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1)) := fun k ↦ by
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (sb.coord k x)
        (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) (by positivity)
      exact ⟨q, by simpa [Real.dist_eq, abs_sub_comm] using hq⟩
    choose q hq using hq_ex
    refine ⟨∑ k : Fin K, (q k : ℝ) • sb.vec k, Metric.mem_ball.2 ?_,
      Set.mem_iUnion.2 ⟨K, q, rfl⟩⟩
    have hp_eq : sb.partialProj K x = ∑ k : Fin K, sb.coord k x • sb.vec k := by
      rw [SchauderBasis.partialProj_apply, ← Fin.sum_univ_eq_sum_range]
    have hdiff : dist (∑ k : Fin K, (q k : ℝ) • sb.vec k) (sb.partialProj K x) < ε / 2 := by
      rw [dist_eq_norm, hp_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin K, ((q k : ℝ) • sb.vec k - sb.coord k x • sb.vec k)‖
          ≤ ∑ k : Fin K, ‖(q k : ℝ) • sb.vec k - sb.coord k x • sb.vec k‖ := norm_sum_le _ _
        _ < ∑ _ : Fin K, (ε / (2 * (K : ℝ))) := by
            have : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK_pos
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            calc |(q k : ℝ) - sb.coord k x| * ‖sb.vec k‖
                ≤ |(q k : ℝ) - sb.coord k x| * (‖sb.vec k‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              _ < (ε / (2 * (K : ℝ) * (‖sb.vec k‖ + 1))) * (‖sb.vec k‖ + 1) :=
                  mul_lt_mul_of_pos_right (hq k) (by positivity)
              _ = ε / (2 * (K : ℝ)) := by
                  have hpos : 0 < ‖sb.vec k‖ + 1 := by positivity
                  field_simp [hpos.ne']
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hK_r.ne']
    calc dist (∑ k : Fin K, (q k : ℝ) • sb.vec k) x
        ≤ dist (∑ k : Fin K, (q k : ℝ) • sb.vec k) (sb.partialProj K x) +
            dist (sb.partialProj K x) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hK
      _ = ε := add_halves ε

/-- The Banach space of trace-class endomorphisms on a real Hilbert space `H` with trace norm
$\lVert T \rVert_{\mathrm{TR}} = \nu(T)$ (`T.op.nuclearENorm.toReal`). -/
@[ext]
structure TraceClassOp (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- Underlying element of the trace-class operator-gauge carrier. -/
  carrier : ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).Carrier

namespace TraceClassOp

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Underlying bounded endomorphism `T.op : H →L[ℝ] H` of `T : TraceClassOp H`. -/
@[expose]
noncomputable def op (T : TraceClassOp H) : H →L[ℝ] H :=
  T.carrier.toContinuousLinearMap

theorem carrier_injective :
    Function.Injective (TraceClassOp.carrier : TraceClassOp H →
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).Carrier) :=
  fun _ _ ↦ TraceClassOp.ext

theorem op_injective : Function.Injective (TraceClassOp.op : TraceClassOp H → H →L[ℝ] H) :=
  fun _ _ h ↦ TraceClassOp.ext (TauCeti.OperatorGauge.Carrier.ext h)

@[ext]
theorem ext_op {S T : TraceClassOp H} (h : S.op = T.op) : S = T :=
  op_injective h

/-- Construct `TraceClassOp H` from `A : H →L[ℝ] H` in the trace-class `finiteSubmodule`. -/
@[expose]
noncomputable def ofMem (A : H →L[ℝ] H)
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    TraceClassOp H :=
  ⟨⟨A, hA⟩⟩

@[simp]
theorem op_ofMem (A : H →L[ℝ] H)
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (ofMem A hA).op = A := rfl

theorem mem_traceClass (T : TraceClassOp H) :
    T.op ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
  T.carrier.mem_finiteSubmodule

theorem nuclearENorm_lt_top (T : TraceClassOp H) : T.op.nuclearENorm < ∞ := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using T.mem_traceClass

noncomputable instance : Zero (TraceClassOp H) := ⟨⟨0⟩⟩
noncomputable instance : Add (TraceClassOp H) := ⟨fun S T ↦ ⟨S.carrier + T.carrier⟩⟩
noncomputable instance : Neg (TraceClassOp H) := ⟨fun T ↦ ⟨-T.carrier⟩⟩
noncomputable instance : Sub (TraceClassOp H) := ⟨fun S T ↦ ⟨S.carrier - T.carrier⟩⟩
noncomputable instance {R : Type*} [SMul R ℝ] [SMul R (H →L[ℝ] H)]
    [IsScalarTower R ℝ (H →L[ℝ] H)] : SMul R (TraceClassOp H) :=
  ⟨fun c T ↦ ⟨c • T.carrier⟩⟩

@[simp] theorem op_zero : (0 : TraceClassOp H).op = 0 := rfl
@[simp] theorem op_add (S T : TraceClassOp H) : (S + T).op = S.op + T.op := rfl
@[simp] theorem op_neg (T : TraceClassOp H) : (-T).op = -T.op := rfl
@[simp] theorem op_sub (S T : TraceClassOp H) : (S - T).op = S.op - T.op := rfl
@[simp] theorem op_smul {R : Type*} [SMul R ℝ] [SMul R (H →L[ℝ] H)]
    [IsScalarTower R ℝ (H →L[ℝ] H)] (c : R) (T : TraceClassOp H) :
    (c • T).op = c • T.op := rfl

noncomputable instance : AddCommGroup (TraceClassOp H) :=
  carrier_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (TraceClassOp H) :=
  carrier_injective.module ℝ
    { toFun := TraceClassOp.carrier, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

@[simp]
theorem op_sum {ι : Type*} (s : Finset ι) (f : ι → TraceClassOp H) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op :=
  map_sum ({ toFun := TraceClassOp.op, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    TraceClassOp H →+ (H →L[ℝ] H)) f s

/-- Additive-group norm on `TraceClassOp H` induced by the trace-class operator gauge. -/
@[expose]
noncomputable def addGroupNorm : AddGroupNorm (TraceClassOp H) where
  toFun T := ‖T.carrier‖
  map_zero' := norm_zero
  add_le' S T := norm_add_le S.carrier T.carrier
  neg' T := norm_neg T.carrier
  eq_zero_of_map_eq_zero' _ hT := TraceClassOp.ext (norm_eq_zero.mp hT)

noncomputable instance : NormedAddCommGroup (TraceClassOp H) :=
  addGroupNorm.toNormedAddCommGroup

noncomputable instance : NormedSpace ℝ (TraceClassOp H) where
  norm_smul_le c T := norm_smul_le c T.carrier

theorem norm_eq_nuclearENorm (T : TraceClassOp H) :
    ‖T‖ = T.op.nuclearENorm.toReal := by
  change ‖T.carrier‖ = T.op.nuclearENorm.toReal
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  rfl

theorem ofReal_norm_eq_nuclearENorm (T : TraceClassOp H) :
    ENNReal.ofReal ‖T‖ = T.op.nuclearENorm := by
  rw [norm_eq_nuclearENorm, ENNReal.ofReal_toReal T.nuclearENorm_lt_top.ne]

theorem norm_le_of_nuclearENorm_le {T : TraceClassOp H} {c : ℝ} (hc : 0 ≤ c)
    (h : T.op.nuclearENorm ≤ ENNReal.ofReal c) : ‖T‖ ≤ c := by
  rw [norm_eq_nuclearENorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hc)

theorem norm_op_le (T : TraceClassOp H) : ‖T.op‖ ≤ ‖T‖ :=
  TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le T.carrier

/-- Contractive continuous linear inclusion `TraceClassOp H →L[ℝ] (H →L[ℝ] H)`. -/
@[expose]
noncomputable def toCLM : TraceClassOp H →L[ℝ] (H →L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := TraceClassOp.op, map_add' := op_add, map_smul' := fun c T ↦ op_smul c T }
    1 (fun T ↦ by simpa using T.norm_op_le)

@[simp]
theorem toCLM_apply (T : TraceClassOp H) : toCLM T = T.op := rfl

instance : CompleteSpace (TraceClassOp H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).carrier) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨L⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  exact Metric.tendsto_nhds.1 hL ε hε

end Basic

end TraceClassOp

/-! ## 2. Rank-One Trace-Class Outer Products and Isometric Conjugation into `SeqL2` -/

section TCOuter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Rank-one trace-class outer product `u ⊗_H v : TraceClassOp H` acting by
`(u ⊗_H v)(w) = ⟪u, w⟫_ℝ • v` (`article.tex:543`). -/
@[expose]
noncomputable def tcOuter (u v : H) : TraceClassOp H :=
  TraceClassOp.ofMem (InnerProductSpace.rankOne ℝ v u) (rankOne_mem_traceClass v u)

@[simp]
theorem tcOuter_op (u v : H) : (tcOuter u v).op = InnerProductSpace.rankOne ℝ v u := rfl

@[simp]
theorem tcOuter_op_apply (u v w : H) : (tcOuter u v).op w = ⟪u, w⟫_ℝ • v := rfl

@[simp]
theorem norm_tcOuter (u v : H) : ‖tcOuter u v‖ = ‖u‖ * ‖v‖ := by
  rw [TraceClassOp.norm_eq_nuclearENorm, tcOuter_op, nuclearENorm_rankOne,
    ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm, mul_comm]

@[simp]
theorem tcOuter_zero_left (v : H) : tcOuter (0 : H) v = 0 := by
  apply TraceClassOp.ext_op; ext w; simp

@[simp]
theorem tcOuter_zero_right (u : H) : tcOuter u (0 : H) = 0 := by
  apply TraceClassOp.ext_op; ext w; simp

theorem tcOuter_add_left (u₁ u₂ v : H) :
    tcOuter (u₁ + u₂) v = tcOuter u₁ v + tcOuter u₂ v := by
  apply TraceClassOp.ext_op; ext w
  change ⟪u₁ + u₂, w⟫_ℝ • v = ⟪u₁, w⟫_ℝ • v + ⟪u₂, w⟫_ℝ • v
  rw [inner_add_left, add_smul]

theorem tcOuter_add_right (u v₁ v₂ : H) :
    tcOuter u (v₁ + v₂) = tcOuter u v₁ + tcOuter u v₂ := by
  apply TraceClassOp.ext_op; ext w
  change ⟪u, w⟫_ℝ • (v₁ + v₂) = ⟪u, w⟫_ℝ • v₁ + ⟪u, w⟫_ℝ • v₂
  rw [smul_add]

theorem tcOuter_sub_left (u₁ u₂ v : H) :
    tcOuter (u₁ - u₂) v = tcOuter u₁ v - tcOuter u₂ v := by
  apply TraceClassOp.ext_op; ext w
  change ⟪u₁ - u₂, w⟫_ℝ • v = ⟪u₁, w⟫_ℝ • v - ⟪u₂, w⟫_ℝ • v
  rw [inner_sub_left, sub_smul]

theorem tcOuter_sub_right (u v₁ v₂ : H) :
    tcOuter u (v₁ - v₂) = tcOuter u v₁ - tcOuter u v₂ := by
  apply TraceClassOp.ext_op; ext w
  change ⟪u, w⟫_ℝ • (v₁ - v₂) = ⟪u, w⟫_ℝ • v₁ - ⟪u, w⟫_ℝ • v₂
  rw [smul_sub]

theorem tcOuter_smul_left (c : ℝ) (u v : H) :
    tcOuter (c • u) v = c • tcOuter u v := by
  apply TraceClassOp.ext_op; ext w
  change ⟪c • u, w⟫_ℝ • v = c • (⟪u, w⟫_ℝ • v)
  rw [inner_smul_left, RCLike.conj_to_real, mul_smul]

theorem tcOuter_smul_right (c : ℝ) (u v : H) :
    tcOuter u (c • v) = c • tcOuter u v := by
  apply TraceClassOp.ext_op; ext w
  change ⟪u, w⟫_ℝ • (c • v) = c • (⟪u, w⟫_ℝ • v)
  rw [smul_comm c]

/-- `tcOuter` packaged as a continuous bilinear map `H →L[ℝ] H →L[ℝ] TraceClassOp H`. -/
noncomputable def tcOuterCLM : H →L[ℝ] H →L[ℝ] TraceClassOp H :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ tcOuter u v
          map_add' := tcOuter_add_right u
          map_smul' := fun c v ↦ tcOuter_smul_right c u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ tcOuter_add_left u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ tcOuter_smul_left c u v }
    1 (fun u v ↦ by simp [norm_tcOuter])

@[simp]
theorem tcOuterCLM_apply (u v : H) : tcOuterCLM u v = tcOuter u v := by
  simp [tcOuterCLM]

theorem continuous_tcOuter : Continuous (fun p : H × H ↦ tcOuter p.1 p.2) :=
  tcOuterCLM.isBoundedBilinearMap.continuous

theorem continuous_tcOuter_self : Continuous (fun u : H ↦ tcOuter u u) :=
  continuous_tcOuter.comp (continuous_id.prodMk continuous_id)

theorem isPositive_tcOuter_self (u : H) : (tcOuter u u).op.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪⟪u, x⟫_ℝ • u, y⟫_ℝ = ⟪x, ⟪u, y⟫_ℝ • u⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm x u, mul_comm]
  · rw [tcOuter_op_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_self_nonneg ⟪u, x⟫_ℝ

private lemma conj_embedToSeqL2_nuclearENorm {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (A : H →L[ℝ] H) :
    ((embedToSeqL2 emb b).toContinuousLinearMap ∘L A ∘L
      ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap).nuclearENorm =
      A.nuclearENorm := by
  let J : H →L[ℝ] SeqL2 := (embedToSeqL2 emb b).toContinuousLinearMap
  let J_adj : SeqL2 →L[ℝ] H := ContinuousLinearMap.adjoint J
  have hJ_le : ‖J‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact ((embedToSeqL2 emb b).norm_map x).le
  have hJ_enorm : ‖J‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hJ_le
  have hJadj_enorm : ‖J_adj‖ₑ ≤ 1 := by
    have h1 : ‖J_adj‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
    rw [← ENNReal.ofReal_one, ← ofReal_norm, h1]; exact ENNReal.ofReal_le_ofReal hJ_le
  refine le_antisymm ?_ ?_
  · calc (J ∘L A ∘L J_adj).nuclearENorm
        ≤ ‖J‖ₑ * A.nuclearENorm * ‖J_adj‖ₑ := nuclearENorm_comp_comp_le J A J_adj
      _ ≤ 1 * A.nuclearENorm * 1 := by gcongr
      _ = A.nuclearENorm := by simp
  · have hA_id : A = J_adj ∘L (J ∘L A ∘L J_adj) ∘L J := by
      have hid := adjoint_embedToSeqL2_comp_self emb b
      have hleft : ∀ u : H, J_adj (J u) = u := fun u ↦ by
        have h := congrArg (fun L : H →L[ℝ] H ↦ L u) hid
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
      ext x
      simp only [ContinuousLinearMap.comp_apply, hleft]
    calc A.nuclearENorm
        = (J_adj ∘L (J ∘L A ∘L J_adj) ∘L J).nuclearENorm :=
          congrArg ContinuousLinearMap.nuclearENorm hA_id
      _ ≤ ‖J_adj‖ₑ * (J ∘L A ∘L J_adj).nuclearENorm * ‖J‖ₑ :=
          nuclearENorm_comp_comp_le J_adj (J ∘L A ∘L J_adj) J
      _ ≤ 1 * (J ∘L A ∘L J_adj).nuclearENorm * 1 := by gcongr
      _ = (J ∘L A ∘L J_adj).nuclearENorm := by simp

/-- Isometric conjugation `T ↦ J ∘L T ∘L J†` embedding `TraceClassOp H` into `TraceClassOp SeqL2`
along `J = embedToSeqL2 emb b`. -/
@[expose]
noncomputable def traceClassConjIsometry {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) :
    TraceClassOp H →ₗᵢ[ℝ] TraceClassOp SeqL2 where
  toFun T := TraceClassOp.ofMem
    ((embedToSeqL2 emb b).toContinuousLinearMap ∘L T.op ∘L
      ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap)
    (by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass,
        conj_embedToSeqL2_nuclearENorm emb b T.op]
      exact T.nuclearENorm_lt_top)
  map_add' S T := by
    apply TraceClassOp.ext_op
    ext y
    simp only [TraceClassOp.op_ofMem, TraceClassOp.op_add, ContinuousLinearMap.comp_apply,
      add_apply, map_add]
  map_smul' c T := by
    apply TraceClassOp.ext_op
    ext y
    simp only [TraceClassOp.op_ofMem, TraceClassOp.op_smul, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul, RingHom.id_apply]
  norm_map' T := by
    change ‖TraceClassOp.ofMem _ _‖ = ‖T‖
    rw [TraceClassOp.norm_eq_nuclearENorm, TraceClassOp.norm_eq_nuclearENorm,
      TraceClassOp.op_ofMem, conj_embedToSeqL2_nuclearENorm emb b T.op]

@[simp]
theorem traceClassConjIsometry_op {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (T : TraceClassOp H) :
    (traceClassConjIsometry emb b T).op =
      (embedToSeqL2 emb b).toContinuousLinearMap ∘L T.op ∘L
        ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap := rfl

@[simp]
theorem traceClassConjIsometry_tcOuter {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (u v : H) :
    traceClassConjIsometry emb b (tcOuter u v) =
      tcOuter (embedToSeqL2 emb b u) (embedToSeqL2 emb b v) := by
  apply TraceClassOp.ext_op; ext y
  simp [adjoint_inner_right]

private lemma retr_embedToSeqL2_nuclearENorm_le {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (B : SeqL2 →L[ℝ] SeqL2) :
    (ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap ∘L B ∘L
      (embedToSeqL2 emb b).toContinuousLinearMap).nuclearENorm ≤ B.nuclearENorm := by
  let J : H →L[ℝ] SeqL2 := (embedToSeqL2 emb b).toContinuousLinearMap
  let J_adj : SeqL2 →L[ℝ] H := ContinuousLinearMap.adjoint J
  have hJ_le : ‖J‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact ((embedToSeqL2 emb b).norm_map x).le
  have hJ_enorm : ‖J‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hJ_le
  have hJadj_enorm : ‖J_adj‖ₑ ≤ 1 := by
    have h1 : ‖J_adj‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
    rw [← ENNReal.ofReal_one, ← ofReal_norm, h1]; exact ENNReal.ofReal_le_ofReal hJ_le
  calc (J_adj ∘L B ∘L J).nuclearENorm
      ≤ ‖J_adj‖ₑ * B.nuclearENorm * ‖J‖ₑ := nuclearENorm_comp_comp_le J_adj B J
    _ ≤ 1 * B.nuclearENorm * 1 := by gcongr
    _ = B.nuclearENorm := by simp

/-- Contractive left-inverse retraction `S ↦ J† ∘L S ∘L J` from `TraceClassOp SeqL2` onto
`TraceClassOp H`. -/
@[expose]
noncomputable def traceClassRetrCLM {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) :
    TraceClassOp SeqL2 →L[ℝ] TraceClassOp H :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ TraceClassOp.ofMem
        (ContinuousLinearMap.adjoint (embedToSeqL2 emb b).toContinuousLinearMap ∘L S.op ∘L
          (embedToSeqL2 emb b).toContinuousLinearMap)
        (by
          rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
            TauCeti.OperatorIdealFamily.operatorGauge_apply,
            TauCeti.OperatorIdealFamily.gauge_traceClass]
          exact (retr_embedToSeqL2_nuclearENorm_le emb b S.op).trans_lt S.nuclearENorm_lt_top)
      map_add' := fun S T ↦ by
        apply TraceClassOp.ext_op; ext x
        simp only [TraceClassOp.op_ofMem, TraceClassOp.op_add, ContinuousLinearMap.comp_apply,
          add_apply, map_add]
      map_smul' := fun c S ↦ by
        apply TraceClassOp.ext_op; ext x
        simp only [TraceClassOp.op_ofMem, TraceClassOp.op_smul, ContinuousLinearMap.comp_apply,
          smul_apply, map_smul, RingHom.id_apply] }
    1 (fun S ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, TraceClassOp.norm_eq_nuclearENorm,
        TraceClassOp.op_ofMem]
      exact ENNReal.toReal_mono S.nuclearENorm_lt_top.ne
        (retr_embedToSeqL2_nuclearENorm_le emb b S.op))

@[simp]
theorem traceClassRetrCLM_conj {κ : Type*}
    (emb : κ ↪ ℕ) (b : HilbertBasis κ ℝ H) (T : TraceClassOp H) :
    traceClassRetrCLM emb b (traceClassConjIsometry emb b T) = T := by
  apply TraceClassOp.ext_op
  have hid := adjoint_embedToSeqL2_comp_self emb b
  let J : H →L[ℝ] SeqL2 := (embedToSeqL2 emb b).toContinuousLinearMap
  let J_adj : SeqL2 →L[ℝ] H := ContinuousLinearMap.adjoint J
  have hleft : ∀ u : H, J_adj (J u) = u := fun u ↦ by
    have h := congrArg (fun L : H →L[ℝ] H ↦ L u) hid
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  ext x
  simp only [traceClassRetrCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    TraceClassOp.op_ofMem, traceClassConjIsometry_op, ContinuousLinearMap.comp_apply]
  change J_adj (J (T.op (J_adj (J x)))) = T.op x
  rw [hleft x, hleft (T.op x)]

end TCOuter

/-! ## 3. Square-Shell Enumeration of `ℕ × ℕ` and Fugarolas (1983) Schauder Basis -/

/-- Square-shell bijection `ℕ ≃ ℕ × ℕ` whose first `m^2` indices enumerate `[0, m) × [0, m)`
(`article.tex:3025, 3037`). -/
def natSquareEquiv : ℕ ≃ ℕ × ℕ where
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
    · simp only [hrm, ↓reduceIte]
      omega
    · have hnot : ¬ (Nat.sqrt k < k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k) := by omega
      simp only [hrm, ↓reduceIte, hnot]
      omega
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

section FugarolasBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def basisOrthProj (e : HilbertBasis ℕ ℝ H) (m : ℕ) : H →L[ℝ] H :=
  basisHeadIncl e m ∘L basisHeadProj e m

omit [CompleteSpace H] in
private lemma basisOrthProj_apply (e : HilbertBasis ℕ ℝ H) (m : ℕ) (x : H) :
    basisOrthProj e m x = ∑ i ∈ Finset.range m, ⟪x, e i⟫_ℝ • e i := by
  rw [basisOrthProj, ContinuousLinearMap.comp_apply, basisHeadIncl_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisHeadProj_apply_ofLp]

private lemma basisOrthProj_isSelfAdjoint (e : HilbertBasis ℕ ℝ H) (m : ℕ) :
    IsSelfAdjoint (basisOrthProj e m) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [coe_coe, basisOrthProj_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (e i) y]
  ring

omit [CompleteSpace H] in
private lemma basisOrthProj_basis (e : HilbertBasis ℕ ℝ H) (m k : ℕ) :
    basisOrthProj e m (e k) = if k < m then e k else 0 := by
  rw [basisOrthProj_apply]
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k
      (fun i _ hik ↦ by
        rw [orthonormal_iff_ite.1 e.orthonormal]; simp [Ne.symm hik])
      (fun hnot ↦ (hnot (Finset.mem_range.2 hk)).elim)]
    have h1 : ⟪e k, e k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
    rw [h1, one_smul]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : k ≠ i := by have := Finset.mem_range.1 hi; omega
    rw [orthonormal_iff_ite.1 e.orthonormal]; simp [hne]

private lemma norm_basisOrthProj_le_one (e : HilbertBasis ℕ ℝ H) (m : ℕ) :
    ‖basisOrthProj e m‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖basisOrthProj e m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have ha : ‖basisOrthProj e m x‖ ^ 2 = ∑ k ∈ Finset.range m, ⟪x, e k⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 1 [basisOrthProj_apply]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real,
        ← adjoint_inner_left (basisOrthProj e m), (basisOrthProj_isSelfAdjoint e m).adjoint_eq,
        basisOrthProj_basis, ite_eq_left (Finset.mem_range.1 hi), real_inner_comm (e i) x, sq]
    have hb : HasSum (fun k : ℕ ↦ ⟪x, e k⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
      simpa only [real_inner_comm x (e _), ← sq, real_inner_self_eq_norm_sq] using
        e.hasSum_inner_mul_inner x x
    rw [ha]
    exact (Summable.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _) hb.summable).trans_eq
      hb.tsum_eq
  nlinarith [norm_nonneg (basisOrthProj e m x), norm_nonneg x]

private lemma tendsto_hsNorm_comp_tail (e : HilbertBasis ℕ ℝ H) {S : H →L[ℝ] H}
    (hS : S.IsHilbertSchmidt) :
    Tendsto (fun m : ℕ ↦ (S ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ ↦ ‖S (e k)‖ ^ 2) := hS.summable_norm_sq_apply e
  have hsq_eq : ∀ m : ℕ,
      (S ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)).hilbertSchmidtNorm ^ 2 =
        ∑' k : ℕ, ‖S (e (k + m))‖ ^ 2 := fun m ↦ by
    have hcomp_hs : (S ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)).IsHilbertSchmidt :=
      hS.comp_right _
    rw [← hcomp_hs.tsum_norm_sq_apply e]
    have hterm : ∀ j : ℕ,
        ‖(S ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)) (e j)‖ ^ 2 =
          if m ≤ j then ‖S (e j)‖ ^ 2 else 0 := fun j ↦ by
      rw [ContinuousLinearMap.comp_apply, sub_apply, id_apply, basisOrthProj_basis]
      by_cases hj : j < m
      · have hnot : ¬ m ≤ j := not_le.2 hj
        simp [hj, hnot]
      · have hge : m ≤ j := not_lt.1 hj
        simp [hj, hge]
    simp_rw [hterm]
    have hsum_j : Summable (fun j : ℕ ↦ if m ≤ j then ‖S (e j)‖ ^ 2 else (0 : ℝ)) :=
      Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hsum
    have hhead : ∑ j ∈ Finset.range m, (if m ≤ j then ‖S (e j)‖ ^ 2 else (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬ m ≤ j := not_le.2 (Finset.mem_range.1 hj)
        simp [hnot]
    have hhas : HasSum (fun j : ℕ ↦ if m ≤ j then ‖S (e j)‖ ^ 2 else (0 : ℝ))
        ((∑' j : ℕ, if m ≤ j then ‖S (e j)‖ ^ 2 else (0 : ℝ)) +
          ∑ j ∈ Finset.range m, (if m ≤ j then ‖S (e j)‖ ^ 2 else (0 : ℝ))) := by
      rw [hhead, add_zero]; exact hsum_j.hasSum
    have hshift := (hasSum_nat_add_iff m).mpr hhas
    have hcongr : (fun k : ℕ ↦ if m ≤ k + m then ‖S (e (k + m))‖ ^ 2 else (0 : ℝ)) =
        fun k : ℕ ↦ ‖S (e (k + m))‖ ^ 2 := by
      ext k; have hge : m ≤ k + m := Nat.le_add_left m k; simp [hge]
    rw [hcongr] at hshift
    exact hshift.tsum_eq.symm
  have htail_lim : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ‖S (e (k + m))‖ ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ m : ℕ, (∑' k : ℕ, ‖S (e (k + m))‖ ^ 2) =
        (∑' k : ℕ, ‖S (e k)‖ ^ 2) - ∑ k ∈ Finset.range m, ‖S (e k)‖ ^ 2 := fun m ↦ by
      have hhas : HasSum (fun k : ℕ ↦ ‖S (e k)‖ ^ 2)
          (((∑' k : ℕ, ‖S (e k)‖ ^ 2) - ∑ k ∈ Finset.range m, ‖S (e k)‖ ^ 2) +
            ∑ k ∈ Finset.range m, ‖S (e k)‖ ^ 2) := by
        rw [sub_add_cancel]; exact hsum.hasSum
      exact ((hasSum_nat_add_iff m).mpr hhas).tsum_eq
    simp_rw [h1]
    have hsub_lim :=
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖S (e k)‖ ^ 2)).sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub_lim
    exact hsub_lim
  have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp htail_lim
  rw [Real.sqrt_zero] at hsqrt_lim
  refine hsqrt_lim.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← hsq_eq m, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]

private lemma hsNorm_comp_rankOne_basis (e : HilbertBasis ℕ ℝ H) {S : H →L[ℝ] H}
    (hS : S.IsHilbertSchmidt) (m : ℕ) :
    (S ∘L InnerProductSpace.rankOne ℝ (e m) (e m)).hilbertSchmidtNorm = ‖S (e m)‖ := by
  have hcomp : (S ∘L InnerProductSpace.rankOne ℝ (e m) (e m)).IsHilbertSchmidt := hS.comp_right _
  have hsq : (S ∘L InnerProductSpace.rankOne ℝ (e m) (e m)).hilbertSchmidtNorm ^ 2 =
      ‖S (e m)‖ ^ 2 := by
    rw [← hcomp.tsum_norm_sq_apply e]
    have hterm : (fun k : ℕ ↦ ‖(S ∘L InnerProductSpace.rankOne ℝ (e m) (e m)) (e k)‖ ^ 2) =
        fun k : ℕ ↦ if k = m then ‖S (e m)‖ ^ 2 else 0 := by
      ext k
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul, norm_smul,
        Real.norm_eq_abs, orthonormal_iff_ite.1 e.orthonormal]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : m ≠ k := Ne.symm hkm
        simp [hkm, hne]
    rw [hterm, tsum_ite_eq]
  nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg
    (S ∘L InnerProductSpace.rankOne ℝ (e m) (e m)), norm_nonneg (S (e m))]

omit [CompleteSpace H] in
private lemma sum_prod_matrix_units (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) (a b : ℕ) :
    (∑ p ∈ Finset.range a ×ˢ Finset.range b,
        ⟪e p.1, T (e p.2)⟫_ℝ • InnerProductSpace.rankOne ℝ (e p.1) (e p.2)) =
      basisOrthProj e a ∘L T ∘L basisOrthProj e b := by
  ext x
  have hLHS :
      (∑ p ∈ Finset.range a ×ˢ Finset.range b,
        ⟪e p.1, T (e p.2)⟫_ℝ • InnerProductSpace.rankOne ℝ (e p.1) (e p.2)) x =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        (⟪e i, T (e j)⟫_ℝ * ⟪e j, x⟫_ℝ) • e i := by
    rw [Finset.sum_product, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  have hRHS :
      (basisOrthProj e a ∘L T ∘L basisOrthProj e b) x =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a,
        (⟪e i, T (e j)⟫_ℝ * ⟪e j, x⟫_ℝ) • e i := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [basisOrthProj_apply e b x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, basisOrthProj_apply e a (T (e j)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, real_inner_comm x (e j), real_inner_comm (T (e j)) (e i), mul_comm]
  rw [hLHS, hRHS, Finset.sum_comm]

private lemma fugarolas_biorth (e : HilbertBasis ℕ ℝ H) (i j : ℕ) :
    ⟪e (natSquareEquiv i).1,
      (tcOuter (e (natSquareEquiv j).2) (e (natSquareEquiv j).1)).op
        (e (natSquareEquiv i).2)⟫_ℝ = if i = j then 1 else 0 := by
  rw [tcOuter_op_apply, inner_smul_right, orthonormal_iff_ite.1 e.orthonormal,
    orthonormal_iff_ite.1 e.orthonormal]
  by_cases hij : i = j
  · subst hij; simp
  · have hne_pair : natSquareEquiv i ≠ natSquareEquiv j :=
      fun h ↦ hij (natSquareEquiv.injective h)
    by_cases h1 : (natSquareEquiv i).1 = (natSquareEquiv j).1
    · have h2 : (natSquareEquiv j).2 ≠ (natSquareEquiv i).2 :=
        fun h ↦ hne_pair (Prod.ext h1 h.symm)
      simp [hij, h1, h2]
    · simp [hij, h1]

/-- **Fugarolas (1983, Proposition 3.1) Schauder basis of `TraceClassOp H`** (`article.tex:3025`):
for any orthonormal basis `e : HilbertBasis ℕ ℝ H`, the rank-one operators
`k ↦ e_{j(k)} ⊗_H e_{i(k)}` enumerated along the square-shell bijection `natSquareEquiv` form a
Schauder basis of the trace-class Banach space `TraceClassOp H`. -/
noncomputable def traceClassSchauderBasis (e : HilbertBasis ℕ ℝ H) :
    SchauderBasis (TraceClassOp H) where
  vec k := tcOuter (e (natSquareEquiv k).2) (e (natSquareEquiv k).1)
  coord k :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ ⟪e (natSquareEquiv k).1, T.op (e (natSquareEquiv k).2)⟫_ℝ
        map_add' := fun S T ↦ by simp [inner_add_right]
        map_smul' := fun c T ↦ by simp [inner_smul_right] }
      1 (fun T ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
        calc |⟪e (natSquareEquiv k).1, T.op (e (natSquareEquiv k).2)⟫_ℝ|
            ≤ ‖e (natSquareEquiv k).1‖ * ‖T.op (e (natSquareEquiv k).2)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖T.op‖ * ‖e (natSquareEquiv k).2‖) := by
              rw [e.orthonormal.1]
              exact mul_le_mul_of_nonneg_left (T.op.le_opNorm _) zero_le_one
          _ ≤ ‖T‖ := by rw [e.orthonormal.1, mul_one, one_mul]; exact T.norm_op_le)
  tendsto_partialSum T := by
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass T.mem_traceClass
    have hP_op : ∀ K : ℕ,
        (∑ k ∈ Finset.range K,
          ⟪e (natSquareEquiv k).1, T.op (e (natSquareEquiv k).2)⟫_ℝ •
            tcOuter (e (natSquareEquiv k).2) (e (natSquareEquiv k).1)).op =
        if K - K.sqrt * K.sqrt ≤ K.sqrt then
          basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e K.sqrt +
            basisOrthProj e (K - K.sqrt * K.sqrt) ∘L T.op ∘L
              InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt)
        else
          basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e (K.sqrt + 1) +
            InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) ∘L T.op ∘L
              basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt) := by
      intro K
      rw [TraceClassOp.op_sum]
      simp only [TraceClassOp.op_smul, tcOuter_op]
      let f : ℕ × ℕ → H →L[ℝ] H := fun p ↦
        ⟪e p.1, T.op (e p.2)⟫_ℝ • InnerProductSpace.rankOne ℝ (e p.1) (e p.2)
      have himg : ∑ k ∈ Finset.range K, f (natSquareEquiv k) =
          ∑ p ∈ (Finset.range K).map natSquareEquiv.toEmbedding, f p :=
        (Finset.sum_map (Finset.range K) natSquareEquiv.toEmbedding f).symm
      change ∑ k ∈ Finset.range K, f (natSquareEquiv k) = _
      rw [himg]
      have hm_le : K.sqrt * K.sqrt ≤ K := Nat.sqrt_le K
      have hm_lt : K < (K.sqrt + 1) * (K.sqrt + 1) := Nat.lt_succ_sqrt K
      have hsucc_m : (K.sqrt + 1) * (K.sqrt + 1) = K.sqrt * K.sqrt + 2 * K.sqrt + 1 := by ring
      by_cases hrm : K - K.sqrt * K.sqrt ≤ K.sqrt
      · simp only [hrm, ↓reduceIte]
        have hset : (Finset.range K).map natSquareEquiv.toEmbedding =
            (Finset.range K.sqrt ×ˢ Finset.range K.sqrt) ∪
              (Finset.range (K - K.sqrt * K.sqrt) ×ˢ ({K.sqrt} : Finset ℕ)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_map_equiv, Finset.mem_range, Finset.mem_union,
            Finset.mem_product, Finset.mem_singleton]
          change (if i < j then j * j + i else i * i + i + j) < K ↔
            (i < K.sqrt ∧ j < K.sqrt) ∨ (i < K - K.sqrt * K.sqrt ∧ j = K.sqrt)
          constructor
          · intro hlt
            split_ifs at hlt with hij
            · by_cases hjm : j < K.sqrt
              · exact Or.inl ⟨hij.trans hjm, hjm⟩
              · have hjeq : j = K.sqrt := by
                  by_contra hne
                  have h1 : K.sqrt + 1 ≤ j := by omega
                  have h2 : (K.sqrt + 1) * (K.sqrt + 1) ≤ j * j := Nat.mul_le_mul h1 h1
                  omega
                subst hjeq
                exact Or.inr ⟨by omega, rfl⟩
            · have him : i < K.sqrt := by
                by_contra hni
                have h1 : K.sqrt ≤ i := not_lt.1 hni
                have h2 : K.sqrt * K.sqrt ≤ i * i := Nat.mul_le_mul h1 h1
                omega
              exact Or.inl ⟨him, by omega⟩
          · rintro (⟨him, hjm⟩ | ⟨hir, rfl⟩)
            · split_ifs with hij
              · have h1 : (j + 1) * (j + 1) ≤ K.sqrt * K.sqrt := Nat.mul_le_mul hjm hjm
                have h2 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
                omega
              · have h1 : (i + 1) * (i + 1) ≤ K.sqrt * K.sqrt := Nat.mul_le_mul him him
                have h2 : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
                omega
            · have him : i < K.sqrt := by omega
              simp only [him, ↓reduceIte]; omega
        have hdisj : Disjoint (Finset.range K.sqrt ×ˢ Finset.range K.sqrt)
            (Finset.range (K - K.sqrt * K.sqrt) ×ˢ ({K.sqrt} : Finset ℕ)) := by
          rw [Finset.disjoint_left]
          rintro ⟨i, j⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
          omega
        rw [hset, Finset.sum_union hdisj, sum_prod_matrix_units]
        congr 1
        rw [Finset.sum_product]
        ext x
        simp only [Finset.sum_singleton, sum_apply, smul_apply,
          InnerProductSpace.rankOne_apply, ContinuousLinearMap.comp_apply, basisOrthProj_apply,
          f, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, real_inner_comm (T.op (e K.sqrt)) (e i), mul_comm, mul_smul]
      · simp only [hrm, ↓reduceIte]
        have hset : (Finset.range K).map natSquareEquiv.toEmbedding =
            (Finset.range K.sqrt ×ˢ Finset.range (K.sqrt + 1)) ∪
              (({K.sqrt} : Finset ℕ) ×ˢ Finset.range (K - K.sqrt * K.sqrt - K.sqrt)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_map_equiv, Finset.mem_range, Finset.mem_union,
            Finset.mem_product, Finset.mem_singleton]
          change (if i < j then j * j + i else i * i + i + j) < K ↔
            (i < K.sqrt ∧ j < K.sqrt + 1) ∨ (i = K.sqrt ∧ j < K - K.sqrt * K.sqrt - K.sqrt)
          constructor
          · intro hlt
            split_ifs at hlt with hij
            · have hjm1 : j < K.sqrt + 1 := by
                by_contra hnj
                have h1 : K.sqrt + 1 ≤ j := not_lt.1 hnj
                have h2 : (K.sqrt + 1) * (K.sqrt + 1) ≤ j * j := Nat.mul_le_mul h1 h1
                omega
              exact Or.inl ⟨by omega, hjm1⟩
            · by_cases him : i < K.sqrt
              · exact Or.inl ⟨him, by omega⟩
              · have hieq : i = K.sqrt := by
                  by_contra hne
                  have h1 : K.sqrt + 1 ≤ i := by omega
                  have h2 : (K.sqrt + 1) * (K.sqrt + 1) ≤ i * i := Nat.mul_le_mul h1 h1
                  omega
                subst hieq
                exact Or.inr ⟨rfl, by omega⟩
          · rintro (⟨him, hjm1⟩ | ⟨rfl, hjr⟩)
            · split_ifs with hij
              · by_cases hjm : j < K.sqrt
                · have h1 : (j + 1) * (j + 1) ≤ K.sqrt * K.sqrt := Nat.mul_le_mul hjm hjm
                  have h2 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
                  omega
                · have hjeq : j = K.sqrt := by omega
                  subst hjeq; omega
              · have h1 : (i + 1) * (i + 1) ≤ K.sqrt * K.sqrt := Nat.mul_le_mul him him
                have h2 : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
                omega
            · have hnot_lt : ¬ (K.sqrt < j) := by omega
              simp only [hnot_lt, ↓reduceIte]; omega
        have hdisj : Disjoint (Finset.range K.sqrt ×ˢ Finset.range (K.sqrt + 1))
            (({K.sqrt} : Finset ℕ) ×ˢ Finset.range (K - K.sqrt * K.sqrt - K.sqrt)) := by
          rw [Finset.disjoint_left]
          rintro ⟨i, j⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
          omega
        rw [hset, Finset.sum_union hdisj, sum_prod_matrix_units]
        congr 1
        rw [Finset.sum_product, Finset.sum_singleton]
        ext x
        simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
          ContinuousLinearMap.comp_apply, basisOrthProj_apply, f, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, real_inner_comm x (e j), mul_comm, mul_smul]
    have hP_le1 : ∀ n : ℕ, ∀ {U : H →L[ℝ] H}, U.IsHilbertSchmidt →
        (basisOrthProj e n ∘L U).hilbertSchmidtNorm ≤ U.hilbertSchmidtNorm :=
      fun n {U} hU ↦ by
        let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
        rw [(basisOrthProj e n ∘L U).hilbertSchmidtNorm_eq_sqrt b₀,
          U.hilbertSchmidtNorm_eq_sqrt b₀]
        refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (isHilbertSchmidt_iff _ |>.1 hU) ?_)
        calc (basisOrthProj e n ∘L U).hilbertSchmidtEnergy b₀
            ≤ ‖basisOrthProj e n‖ₑ ^ 2 * U.hilbertSchmidtEnergy b₀ :=
              hilbertSchmidtEnergy_comp_le_left _ _ _
          _ ≤ 1 ^ 2 * U.hilbertSchmidtEnergy b₀ := by
              gcongr
              rw [← ENNReal.ofReal_one, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (norm_basisOrthProj_le_one e n)
          _ = U.hilbertSchmidtEnergy b₀ := by simp
    have hP_le1_right : ∀ n : ℕ, ∀ {U : H →L[ℝ] H}, U.IsHilbertSchmidt →
        (U ∘L basisOrthProj e n).hilbertSchmidtNorm ≤ U.hilbertSchmidtNorm :=
      fun n {U} hU ↦ by
        rw [← hilbertSchmidtNorm_adjoint (U ∘L basisOrthProj e n), adjoint_comp,
          (basisOrthProj_isSelfAdjoint e n).adjoint_eq, ← hilbertSchmidtNorm_adjoint U]
        exact hP_le1 n hU.adjoint
    have hrect_bd : ∀ a b : ℕ,
        (T.op - basisOrthProj e a ∘L T.op ∘L basisOrthProj e b).nuclearENorm ≤
          ENNReal.ofReal
            ((S₂ ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e a)).hilbertSchmidtNorm *
              S₁.hilbertSchmidtNorm +
            (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm *
              (S₁ ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e b)).hilbertSchmidtNorm) := by
      intro a b
      let Qa : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - basisOrthProj e a
      let Qb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - basisOrthProj e b
      have hdecomp : T.op - basisOrthProj e a ∘L T.op ∘L basisOrthProj e b =
          (Qa ∘L ContinuousLinearMap.adjoint S₂) ∘L S₁ +
            (basisOrthProj e a ∘L ContinuousLinearMap.adjoint S₂) ∘L (S₁ ∘L Qb) := by
        rw [hfac]
        ext x
        simp only [Qa, Qb, sub_apply, add_apply, ContinuousLinearMap.comp_apply, id_apply, map_sub]
        abel
      have hQa_sa : IsSelfAdjoint Qa := by
        rw [isSelfAdjoint_iff_isSymmetric]
        intro x y
        simp only [Qa, coe_coe, sub_apply, id_apply, inner_sub_left, inner_sub_right]
        rw [← adjoint_inner_left (basisOrthProj e a), (basisOrthProj_isSelfAdjoint e a).adjoint_eq]
      have hQa_adj : Qa ∘L ContinuousLinearMap.adjoint S₂ =
          ContinuousLinearMap.adjoint (S₂ ∘L Qa) := by
        rw [adjoint_comp, hQa_sa.adjoint_eq]
      rw [hdecomp]
      calc ((Qa ∘L ContinuousLinearMap.adjoint S₂) ∘L S₁ +
              (basisOrthProj e a ∘L ContinuousLinearMap.adjoint S₂) ∘L (S₁ ∘L Qb)).nuclearENorm
          ≤ ((Qa ∘L ContinuousLinearMap.adjoint S₂) ∘L S₁).nuclearENorm +
              ((basisOrthProj e a ∘L ContinuousLinearMap.adjoint S₂) ∘L (S₁ ∘L Qb)).nuclearENorm :=
            nuclearENorm_add_le _ _
        _ ≤ ENNReal.ofReal
              ((Qa ∘L ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * S₁.hilbertSchmidtNorm) +
            ENNReal.ofReal
              ((basisOrthProj e a ∘L ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm *
                (S₁ ∘L Qb).hilbertSchmidtNorm) :=
            add_le_add ((hS₂.adjoint.comp_left Qa).nuclearENorm_comp_le_ofReal hS₁)
              ((hS₂.adjoint.comp_left _).nuclearENorm_comp_le_ofReal (hS₁.comp_right Qb))
        _ = ENNReal.ofReal
              ((Qa ∘L ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * S₁.hilbertSchmidtNorm +
                (basisOrthProj e a ∘L ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm *
                  (S₁ ∘L Qb).hilbertSchmidtNorm) := by
            rw [← ENNReal.ofReal_add
              (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
              (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))]
        _ ≤ ENNReal.ofReal
              ((S₂ ∘L Qa).hilbertSchmidtNorm * S₁.hilbertSchmidtNorm +
                (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm *
                  (S₁ ∘L Qb).hilbertSchmidtNorm) := by
            refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
            · rw [hQa_adj, hilbertSchmidtNorm_adjoint]
            · exact mul_le_mul_of_nonneg_right (hP_le1 a hS₂.adjoint) (hilbertSchmidtNorm_nonneg _)
    let g₁ : ℕ → ℝ := fun m ↦
      (S₁ ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)).hilbertSchmidtNorm
    let g₂ : ℕ → ℝ := fun m ↦
      (S₂ ∘L (ContinuousLinearMap.id ℝ H - basisOrthProj e m)).hilbertSchmidtNorm
    have hg₁_lim : Tendsto g₁ atTop (𝓝 0) := tendsto_hsNorm_comp_tail e hS₁
    have hg₂_lim : Tendsto g₂ atTop (𝓝 0) := tendsto_hsNorm_comp_tail e hS₂
    have hS₁_col_lim : Tendsto (fun m : ℕ ↦ ‖S₁ (e m)‖) atTop (𝓝 0) := by
      have hsq := (hS₁.summable_norm_sq_apply e).tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun m ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
    have hS₂_col_lim : Tendsto (fun m : ℕ ↦ ‖S₂ (e m)‖) atTop (𝓝 0) := by
      have hsq := (hS₂.summable_norm_sq_apply e).tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun m ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop.2 fun b ↦
        (eventually_ge_atTop (b * b)).mono fun K hK ↦ (Nat.sqrt_eq b) ▸ Nat.sqrt_le_sqrt hK
    let B_m : ℕ → ℝ := fun m ↦
      g₂ m * S₁.hilbertSchmidtNorm +
        (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * (g₁ m + g₁ (m + 1)) +
        (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * ‖S₁ (e m)‖ +
        ‖S₂ (e m)‖ * S₁.hilbertSchmidtNorm
    have hBm_nn : ∀ m : ℕ, 0 ≤ B_m m := fun m ↦
      add_nonneg
        (add_nonneg
          (add_nonneg
            (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
            (mul_nonneg (hilbertSchmidtNorm_nonneg _)
              (add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))))
          (mul_nonneg (hilbertSchmidtNorm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
    have hBm_lim : Tendsto B_m atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ g₂ m * S₁.hilbertSchmidtNorm) atTop (𝓝 0) := by
        simpa using hg₂_lim.mul_const S₁.hilbertSchmidtNorm
      have h2 : Tendsto (fun m ↦ (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm *
          (g₁ m + g₁ (m + 1))) atTop (𝓝 0) := by
        have hg1_shift : Tendsto (fun m ↦ g₁ (m + 1)) atTop (𝓝 0) :=
          hg₁_lim.comp (tendsto_add_atTop_nat 1)
        simpa using (hg₁_lim.add hg1_shift).const_mul
          (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm
      have h3 : Tendsto (fun m ↦
          (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * ‖S₁ (e m)‖) atTop (𝓝 0) := by
        simpa using hS₁_col_lim.const_mul (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm
      have h4 : Tendsto (fun m ↦ ‖S₂ (e m)‖ * S₁.hilbertSchmidtNorm) atTop (𝓝 0) := by
        simpa using hS₂_col_lim.mul_const S₁.hilbertSchmidtNorm
      simpa only [B_m, add_zero] using ((h1.add h2).add h3).add h4
    have hBK_lim : Tendsto (fun K : ℕ ↦ B_m (Nat.sqrt K)) atTop (𝓝 0) :=
      hBm_lim.comp hsqrt_top
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hBK_lim
    rw [norm_sub_rev]
    refine TraceClassOp.norm_le_of_nuclearENorm_le (hBm_nn K.sqrt) ?_
    rw [TraceClassOp.op_sub]
    change (T.op - (∑ k ∈ Finset.range K,
      ⟪e (natSquareEquiv k).1, T.op (e (natSquareEquiv k).2)⟫_ℝ •
        tcOuter (e (natSquareEquiv k).2) (e (natSquareEquiv k).1)).op).nuclearENorm ≤ _
    rw [hP_op K]
    have hE_sa : IsSelfAdjoint (InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt)) := by
      rw [isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        real_inner_comm x (e K.sqrt), mul_comm]
    split_ifs with hrm
    · rw [sub_add_eq_sub_sub, sub_eq_add_neg (a := T.op - _)]
      calc (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e K.sqrt +
              -(basisOrthProj e (K - K.sqrt * K.sqrt) ∘L T.op ∘L
                InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt))).nuclearENorm
          ≤ (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e K.sqrt).nuclearENorm +
              (basisOrthProj e (K - K.sqrt * K.sqrt) ∘L T.op ∘L
                InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt)).nuclearENorm := by
            exact (nuclearENorm_add_le
              (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e K.sqrt)
              (-(basisOrthProj e (K - K.sqrt * K.sqrt) ∘L T.op ∘L
                InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt)))).trans_eq
              (by rw [nuclearENorm_neg])
        _ ≤ ENNReal.ofReal (g₂ K.sqrt * S₁.hilbertSchmidtNorm +
              (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * g₁ K.sqrt) +
            ENNReal.ofReal
              ((ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * ‖S₁ (e K.sqrt)‖) := by
            refine add_le_add (hrect_bd K.sqrt K.sqrt) ?_
            have h1 : basisOrthProj e (K - K.sqrt * K.sqrt) ∘L T.op ∘L
                  InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) =
                (basisOrthProj e (K - K.sqrt * K.sqrt) ∘L ContinuousLinearMap.adjoint S₂) ∘L
                  (S₁ ∘L InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt)) := by
              rw [hfac]; ext x; simp
            rw [h1]
            refine ((hS₂.adjoint.comp_left _).nuclearENorm_comp_le_ofReal
              (hS₁.comp_right _)).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [hsNorm_comp_rankOne_basis e hS₁ K.sqrt]
            exact mul_le_mul_of_nonneg_right (hP_le1 (K - K.sqrt * K.sqrt) hS₂.adjoint)
              (norm_nonneg _)
        _ ≤ ENNReal.ofReal (B_m K.sqrt) := by
            have hleft_nn : 0 ≤ g₂ K.sqrt * S₁.hilbertSchmidtNorm +
                (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * g₁ K.sqrt :=
              add_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
                (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
            have hright_nn : 0 ≤
                (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * ‖S₁ (e K.sqrt)‖ :=
              mul_nonneg (hilbertSchmidtNorm_nonneg _) (norm_nonneg _)
            rw [← ENNReal.ofReal_add hleft_nn hright_nn]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [B_m]
            have hg1_nn : 0 ≤ g₁ (K.sqrt + 1) := hilbertSchmidtNorm_nonneg _
            have hS2a_nn : 0 ≤ (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm :=
              hilbertSchmidtNorm_nonneg _
            have h4_nn : 0 ≤ ‖S₂ (e K.sqrt)‖ * S₁.hilbertSchmidtNorm :=
              mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)
            nlinarith
    · rw [sub_add_eq_sub_sub, sub_eq_add_neg (a := T.op - _)]
      calc (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e (K.sqrt + 1) +
              -(InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) ∘L T.op ∘L
                basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt))).nuclearENorm
          ≤ (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e (K.sqrt + 1)).nuclearENorm +
              (InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) ∘L T.op ∘L
                basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt)).nuclearENorm := by
            exact (nuclearENorm_add_le
              (T.op - basisOrthProj e K.sqrt ∘L T.op ∘L basisOrthProj e (K.sqrt + 1))
              (-(InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) ∘L T.op ∘L
                basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt)))).trans_eq
              (by rw [nuclearENorm_neg])
        _ ≤ ENNReal.ofReal (g₂ K.sqrt * S₁.hilbertSchmidtNorm +
              (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * g₁ (K.sqrt + 1)) +
            ENNReal.ofReal (‖S₂ (e K.sqrt)‖ * S₁.hilbertSchmidtNorm) := by
            refine add_le_add (hrect_bd K.sqrt (K.sqrt + 1)) ?_
            have h1 : InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt) ∘L T.op ∘L
                  basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt) =
                (ContinuousLinearMap.adjoint
                  (S₂ ∘L InnerProductSpace.rankOne ℝ (e K.sqrt) (e K.sqrt))) ∘L
                  (S₁ ∘L basisOrthProj e (K - K.sqrt * K.sqrt - K.sqrt)) := by
              rw [hfac, adjoint_comp, hE_sa.adjoint_eq]; ext x; simp
            rw [h1]
            refine ((hS₂.comp_right _).adjoint.nuclearENorm_comp_le_ofReal
              (hS₁.comp_right _)).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [hilbertSchmidtNorm_adjoint, hsNorm_comp_rankOne_basis e hS₂ K.sqrt]
            exact mul_le_mul_of_nonneg_left (hP_le1_right (K - K.sqrt * K.sqrt - K.sqrt) hS₁)
              (norm_nonneg _)
        _ ≤ ENNReal.ofReal (B_m K.sqrt) := by
            have hleft_nn : 0 ≤ g₂ K.sqrt * S₁.hilbertSchmidtNorm +
                (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * g₁ (K.sqrt + 1) :=
              add_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
                (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
            have hright_nn : 0 ≤ ‖S₂ (e K.sqrt)‖ * S₁.hilbertSchmidtNorm :=
              mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)
            rw [← ENNReal.ofReal_add hleft_nn hright_nn]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [B_m]
            have hg1_nn : 0 ≤ g₁ K.sqrt := hilbertSchmidtNorm_nonneg _
            have hS2a_nn : 0 ≤ (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm :=
              hilbertSchmidtNorm_nonneg _
            have h3_nn : 0 ≤
                (ContinuousLinearMap.adjoint S₂).hilbertSchmidtNorm * ‖S₁ (e K.sqrt)‖ :=
              mul_nonneg hS2a_nn (norm_nonneg _)
            nlinarith
  unique_coeff {T α} hlim k := by
    let φ : TraceClassOp H →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun S ↦ ⟪e (natSquareEquiv k).1, S.op (e (natSquareEquiv k).2)⟫_ℝ
          map_add' := fun S₁ S₂ ↦ by simp [inner_add_right]
          map_smul' := fun c S₁ ↦ by simp [inner_smul_right] }
        1 (fun S ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
          calc |⟪e (natSquareEquiv k).1, S.op (e (natSquareEquiv k).2)⟫_ℝ|
              ≤ ‖e (natSquareEquiv k).1‖ * ‖S.op (e (natSquareEquiv k).2)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ 1 * (‖S.op‖ * ‖e (natSquareEquiv k).2‖) := by
                rw [e.orthonormal.1]
                exact mul_le_mul_of_nonneg_left (S.op.le_opNorm _) zero_le_one
            _ ≤ ‖S‖ := by rw [e.orthonormal.1, mul_one, one_mul]; exact S.norm_op_le)
    have hφ_lim : Tendsto
        (fun K : ℕ ↦ φ (∑ j ∈ Finset.range K,
          α j • tcOuter (e (natSquareEquiv j).2) (e (natSquareEquiv j).1)))
        atTop (𝓝 (φ T)) := (φ.continuous.tendsto T).comp hlim
    have hev : (fun K : ℕ ↦ φ (∑ j ∈ Finset.range K,
        α j • tcOuter (e (natSquareEquiv j).2) (e (natSquareEquiv j).1))) =ᶠ[atTop]
        fun _ : ℕ ↦ α k := by
      filter_upwards [eventually_ge_atTop (k + 1)] with K hK
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          have hval : φ (tcOuter (e (natSquareEquiv j).2) (e (natSquareEquiv j).1)) = 0 := by
            change ⟪e (natSquareEquiv k).1,
              (tcOuter (e (natSquareEquiv j).2) (e (natSquareEquiv j).1)).op
                (e (natSquareEquiv k).2)⟫_ℝ = 0
            rw [fugarolas_biorth]
            simp [Ne.symm hjk]
          rw [hval, mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_range.2 hK)).elim)]
      have hval : φ (tcOuter (e (natSquareEquiv k).2) (e (natSquareEquiv k).1)) = 1 := by
        change ⟪e (natSquareEquiv k).1,
          (tcOuter (e (natSquareEquiv k).2) (e (natSquareEquiv k).1)).op
            (e (natSquareEquiv k).2)⟫_ℝ = 1
        rw [fugarolas_biorth]
        simp
      rw [hval, mul_one]
    exact tendsto_nhds_unique tendsto_const_nhds (hφ_lim.congr' hev)

instance instSeparableSpaceTraceClassOpSeqL2 :
    TopologicalSpace.SeparableSpace (TraceClassOp SeqL2) :=
  (traceClassSchauderBasis seqL2Basis).separableSpace

instance instSecondCountableTopologyTraceClassOpSeqL2 :
    SecondCountableTopology (TraceClassOp SeqL2) :=
  UniformSpace.secondCountable_of_separable (TraceClassOp SeqL2)

instance instSecondCountableTopologyTraceClassOp [SecondCountableTopology H] :
    SecondCountableTopology (TraceClassOp H) := by
  obtain ⟨κ, emb, ⟨b⟩⟩ := exists_hilbertBasis_embedding_nat H
  exact (traceClassConjIsometry emb b).isometry.isUniformInducing.isInducing.secondCountableTopology

noncomputable instance instMeasurableSpaceTraceClassOp : MeasurableSpace (TraceClassOp H) :=
  borel (TraceClassOp H)

instance instBorelSpaceTraceClassOp : BorelSpace (TraceClassOp H) := ⟨rfl⟩

end FugarolasBasis

end Papers.arxiv_2101_07108
