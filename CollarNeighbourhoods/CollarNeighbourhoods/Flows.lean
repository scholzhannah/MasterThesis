/-
Copyright (c) 2023 Winston Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Hannah Scholz
-/
module

public import CollarNeighbourhoods.ExistUniqueBoundary
public import CollarNeighbourhoods.IsInwardPointing
public import CollarNeighbourhoods.References.PR26394.ExistUnique

/-!
# (Maximal) Flows to an Inward Pointing Vector Field on a Manifold with Corners

This file is supposed to show the existence of a maximal flow and basic properties about it.
However, this work is not done yet.

The proof of the existence of local flows is based on the PR
`https://github.com/leanprover-community/mathlib4/pull/26394` by Winston Yin.

## Main Definitions

* `IsLocalFlowDomain`: a set `D` in `M × ℝ` is a local flow domain if for all `p `whenever the set
  `{t | (p, t) ∈ D}` is non-empty, it is connected and contains `t₀`.
* `IsFlowDomain`: a flow domain is a set `D` in `M × ℝ` such that for every `p`, the set
  `{t | (p, t) ∈ D}` is non-empty and `t₀` lies in it.
* `IsInducedFlowOn`: a function `γ : M → ℝ → M` is an induced flow to
  `v : (x : M) → TangentSpace I x` on `D : Set (M × ℝ)` if for every `p` the function `γ p` is an
  integral curve on `{t | (p, t) ∈ D}` and if that set is non-empty, then `γ p t₀ = p`.
* `LocalInducedFlow`: a local induced flow consists of a local flow domain and an induced flow on
  that set.
* `LocalTwoSidedFlowAt`: a local two-sided flow at an interior point for a continuously
  differentiable vector field.
* `LocalRightFlowAt`: a local right flow at a point for a continuously differentiable inward
  pointing vector field.
* `MaximalFlowDomain`: the maximal flow domain.
* `MaximalFlowMap`: the maximal flow.

## Main Statements

* `exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt`: if a vector field `v` is inward pointing and
  continuously differentiable at `x₀`, then there is a local right flow.

## ToDos

* Prove some uniqueness results about flocal flows.
* Prove that the maximal flow is a flow.

-/

open Set Function Filter Module EuclideanSpace Convexity
open scoped Topology Manifold ContDiff

public noncomputable section

variable {M H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} {n : ℕ∞} [NeZero n]
  [IsManifold I n M] (t₀ : ℝ)

/-- A set `D` in `M × ℝ` is a local flow domain if for all `p `whenever the set `{t | (p, t) ∈ D}`
is non-empty, it is connected and contains `t₀`. -/
def IsLocalFlowDomain (D : Set (M × ℝ)) :=
  ∀ p, {t | (p, t) ∈ D}.Nonempty → (IsConnected {t | (p, t) ∈ D} ∧ (p, t₀) ∈ D)

/-- A flow domain is a set `D` in `M × ℝ` such that for every `p`, the set `{t | (p, t) ∈ D}` is
non-empty and `t₀` lies in it. -/
def IsFlowDomain (D : Set (M × ℝ)) :=
  ∀ p, IsConnected {t | (p, t) ∈ D} ∧ (p, t₀) ∈ D

/-- A function `γ : M → ℝ → M` is an induced flow to `v : (x : M) → TangentSpace I x` on
`D : Set (M × ℝ)` if for every `p` the function `γ p` is an integral curve on `{t | (p, t) ∈ D}`
and if that set is non-empty, then `γ p t₀ = p`. -/
structure IsInducedFlowOn (γ : M → ℝ → M) (D : Set (M × ℝ)) (v : (x : M) → TangentSpace I x) where
  isMIntegralCurveOn p : IsMIntegralCurveOn (γ p) v {t | (p, t) ∈ D}
  toFun_zero : ∀ p, {t | (p, t) ∈ D}.Nonempty → γ p t₀ = p

omit [TopologicalSpace M] in
lemma isFlowDomain_univ : IsFlowDomain t₀ (univ : Set (M × ℝ)) := by
  intro
  simp [isConnected_univ]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ γ' : ℝ → M} {v : (x : M) → TangentSpace I x} {s s' : Set ℝ} (t₀ : ℝ) {x₀ : M}

omit [TopologicalSpace M] in
lemma isLocalFlowDomain_sprod_ico {u : Set M} {ε : ℝ} (hε : ε > 0) :
    IsLocalFlowDomain t₀ (u ×ˢ (Ico t₀ (t₀ + ε))) := by
  intro p ⟨_, hp, _⟩
  refine ⟨?_, ⟨hp, left_mem_Ico.mpr ((lt_add_iff_pos_right t₀).mpr hε)⟩⟩
  simp only [mem_prod, hp, true_and, ofPred_mem_eq]
  exact isConnected_Ico ((lt_add_iff_pos_right t₀).mpr hε)

omit [TopologicalSpace M] in
lemma isLocalFlowDomain_sprod_ioo {u : Set M} {ε : ℝ} (hε : ε > 0) :
    IsLocalFlowDomain t₀ (u ×ˢ (Ioo (t₀ - ε) (t₀ + ε))) := by
  intro p ⟨_, hp, _⟩
  refine ⟨?_, ⟨hp, by simp [hε]⟩⟩
  simp only [mem_prod, hp, true_and, ofPred_mem_eq]
  refine isConnected_Ioo ?_
  exact lt_trans (sub_lt_self t₀ hε) ((lt_add_iff_pos_right t₀).mpr hε)

variable (E H I v) in
/-- A local induced flow consists of a local flow domain and an induced flow on that set. -/
structure LocalInducedFlow (t₀ : ℝ) where
  domain : Set (M × ℝ)
  isLocalFlowDomain : IsLocalFlowDomain t₀ domain
  map : M → ℝ → M
  flowOn : IsInducedFlowOn t₀ map domain v

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_extChartAt_comp_extChartAt_comp_of_hasDerivAt_tangentCoordChange
    {x₀ : M} {f : ℝ → E} {t : ℝ} {v : TangentSpace I ((extChartAt I x₀).symm (f t))}
    {ε : ℝ} (hε : MapsTo f (Ico t₀ (t₀ + ε)) (range I))
    (hmem : f t ∈ (extChartAt I x₀).target)
    (hf : let xₜ : M := (extChartAt I x₀).symm (f t)
      HasDerivWithinAt f (tangentCoordChange I xₜ x₀ xₜ v) (Ico t₀ (t₀ + ε)) t) :
    let xₜ : M := (extChartAt I x₀).symm (f t)
    HasDerivWithinAt (((extChartAt I xₜ) ∘ (extChartAt I x₀).symm) ∘ f) v (Ico t₀ (t₀ + ε)) t := by
  dsimp only
  let xₜ : M := (extChartAt I x₀).symm (f t)
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hmem (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  rw [← tangentCoordChange_self (I := I) (v := v) hft2,
    ← tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivWithinAt.comp_hasDerivWithinAt _ _ hf (t := range I)
  · exact hε
  · nth_rw 2 [← (extChartAt I x₀).right_inv hmem]
    exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : ℝ → E` and `v` be a tangent vector field on `M`. This lemma gives what `f'(t)` needs to
be in the model space in order for $(\phi_{x_0}^{-1} ∘ f)'(t) = v(\phi_{x_0}^{-1}(f(t))$ to hold
on the manifold. -/
lemma hasMFDerivAt_extChartAt_comp_of_hasDerivAt {ε : ℝ} {v : (x : M) → TangentSpace I x} {x₀ : M}
    {f : ℝ → E} {t : ℝ} (hε : MapsTo f (Ico t₀ (t₀ + ε)) (range I))
    (hmem : f t ∈ (extChartAt I x₀).target)
    (hf : HasDerivWithinAt f (((extChartAt I.tangent (⟨x₀, v x₀⟩ : TangentBundle I M)) ∘
      (fun x ↦ ⟨x, v x⟩) ∘ (extChartAt I x₀).symm) (f t)).2 (Ico t₀ (t₀ + ε)) t) :
    HasMFDerivAt[Ico t₀ (t₀ + ε)] ((extChartAt I x₀).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (f t)))) := by
  let xₜ : M := (extChartAt I x₀).symm (f t)
  change HasDerivWithinAt f (tangentCoordChange I xₜ x₀ xₜ (v xₜ)) (Ico t₀ (t₀ + ε)) t at hf
  refine ⟨continuousAt_extChartAt_symm'' hmem |>.comp_continuousWithinAt (x := t)
    hf.continuousWithinAt, HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps]
  exact hasDerivAt_extChartAt_comp_extChartAt_comp_of_hasDerivAt_tangentCoordChange _ hε hmem hf

/-- If a vector field `v` is inward pointing and continuously differentiable at `x₀`, then there is
a local right flow. -/
theorem exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt [CompleteSpace E]
    (hv1 : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx2 : IsInwardPointing (v x₀)) :
    ∃ u ∈ 𝓝 x₀,
      ∃ ε > (0 : ℝ), ∃ γ : M → ℝ → M, IsInducedFlowOn t₀ γ (u ×ˢ (Ico t₀ (t₀ + ε))) v ∧
      ContinuousOn (uncurry γ) (u ×ˢ (Ico t₀ (t₀ + ε))) := by
  have hv := (contMDiffAt_iff.mp hv1).2.snd
  let f := Prod.snd ∘ ((extChartAt I.tangent (⟨x₀, v x₀⟩ : Bundle.TotalSpace E (TangentSpace I))) ∘
    (fun x ↦ ⟨x, v x⟩) ∘ (extChartAt I x₀).symm)
  have hf : inwardPointing (range I) ((extChartAt I x₀) x₀) (f ((extChartAt I x₀) x₀)) := by
    rw [isInwardPointing_iff_inwardPointing_extChartAt (n := 1)] at hx2
    convert hx2
    unfold f
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      PartialEquiv.left_inv (extChartAt I x₀) (mem_extChartAt_source x₀),
      FiberBundle.extChartAt ⟨x₀, v x₀⟩]
    simp [TangentBundle.trivializationAt_apply x₀ ⟨x₀, v x₀⟩,
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)).mvfderiv (f := I ∘ (chartAt H x₀))]
    rfl
  obtain ⟨α, hα⟩ :=
    ContDiffWithinAt.exists_eventually_eq_hasDerivWithinAt_continuousWithinAt
    I.convex_range I.isClosed_range I.nonempty_interior (x₀ := extChartAt I x₀ x₀)
    (f := f) (extChartAt_target_subset_range _ <| mem_extChartAt_target x₀) hf hv t₀
  --simp only [Filter.eventually_and] at hα
  --obtain ⟨hα1, hα2, hα3, hα4⟩ := hα
  -- extract explicit product neighbourhoods for the continuity condition
  rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff_exists_mem] at hα
  obtain ⟨u, hu, s, hs, hα⟩ := hα
  have huox₀ : extChartAt I x₀ x₀ ∈ u := mem_of_mem_nhdsWithin (by exact mem_range_self _) hu
  have hs0t₀ : t₀ ∈ s := mem_of_mem_nhdsWithin self_mem_Ici hs
  have hnhds : α ⁻¹' ((extChartAt I x₀).target) ∈
      𝓝[(range I) ×ˢ (Ici t₀)] (extChartAt I x₀ x₀, t₀) := by
    have : _ = extChartAt I x₀ x₀ := (hα (extChartAt I x₀ x₀) (mem_preimage.mp huox₀) t₀ hs0t₀).1
    have huI := extChartAt_target_mem_nhdsWithin (H := H) (I := I) x₀
    rw [← this, mem_nhdsWithin_iff_exists_mem_nhds_inter] at huI
    obtain ⟨v, hv, hvα⟩ := huI
    apply Filter.mem_of_superset
      (Filter.inter_mem (mem_map.1 ((hα _ huox₀ t₀ hs0t₀).2.2.2 hv)) (nhdsWithin_prod hu hs))
    intro x ⟨hx1, hx2⟩
    exact hvα ⟨hx1, (hα x.1 hx2.1 x.2 hx2.2).2.2.1⟩
  have hα' : ∀ᶠ (x : E × ℝ) in 𝓝[range I ×ˢ Ici t₀] ((extChartAt I x₀) x₀, t₀),
      α x ∈ (extChartAt I x₀).target := by
    rw [Filter.eventually_iff_exists_mem]
    use α ⁻¹' (extChartAt I x₀).target, hnhds
    exact fun x hx ↦ hx
  rw [nhdsWithin_prod_eq] at hα'
  obtain ⟨u', hu', s', hs', hf'⟩ :=
    Filter.eventually_prod_iff_exists_mem.mp hα'
  have ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hs hs')
  rw [Real.ball_eq_Ioo t₀ ε, ← Iio_inter_Ioi, inter_assoc,
    inter_eq_self_of_subset_right (s := Ioi (t₀ - ε))
    (by exact fun i hi ↦  lt_of_lt_of_le (sub_lt_self t₀ hε) hi), Iio_inter_Ici] at hεs
  let U := (extChartAt I x₀) ⁻¹' (u ∩ u') ∩ (extChartAt I x₀).source
  let γ (xt : M × ℝ) := (extChartAt I x₀).symm (α (extChartAt I x₀ xt.1, xt.2))
  use U
  constructor
  · refine Filter.inter_mem ?_ (extChartAt_source_mem_nhds x₀)
    rw [← nhdsWithin_univ x₀]
    apply (continuousAt_extChartAt _).continuousWithinAt.preimage_mem_nhdsWithin'
    refine (nhdsWithin_mono _ ?_) (Filter.inter_mem hu hu')
    rw [image_univ, range_subset_iff]
    exact fun _ ↦ mem_range_self _
  · use ε, hε, curry γ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p t ⟨hp, ht⟩
      simp only [curry_apply, mem_prod, hp, true_and, γ]
      apply hasMFDerivAt_extChartAt_comp_of_hasDerivAt
      · intro t' ht'
        exact extChartAt_target_subset_range x₀ (hf' _ hp.1.2 _ (hεs ht').2)
      · exact hf' _ hp.1.2 _ (hεs ht).2
      · simp only [comp_apply]
        apply (hα _ hp.1.1 t (hεs ht).1).2.1.congr_set
        rw [← nhdsWithin_eq_iff_eventuallyEqSet]
        exact (nhdsWithin_Ico_eq_nhdsGE' ht.2).symm
    · intro p ⟨_, hp, _⟩
      simp_rw [curry_apply, γ, (hα _ hp.1.1 t₀ (mem_of_mem_nhdsWithin (self_mem_Ici) hs)).1,
        PartialEquiv.left_inv (extChartAt I x₀) hp.2]
    · apply ContinuousOn.comp' (continuousOn_extChartAt_symm x₀)
      · intro ⟨x', t'⟩ ⟨hx', ht'⟩
        refine (hα (extChartAt I x₀ x') hx'.1.1 t' (hεs ht').1).2.2.2.comp₂ ?_
            ((continuousOn_extChartAt _  _ hx'.2).comp continuous_fst.continuousWithinAt
            (fun x hx ↦ hx.1.2)) continuous_snd.continuousWithinAt
        intro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨by simp, Ico_subset_Ici_self ht⟩
      · intro ⟨x, t⟩ ⟨hx, ht⟩
        exact hf' (extChartAt I x₀ x) hx.1.2 t (hεs ht).2

/-- A local right flow at a point for a continuously differentiable inward pointing vector field. -/
@[expose]
def LocalRightFlowAt [CompleteSpace E]
    (hv1 : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hv2 : IsInwardPointing (v x₀)) : LocalInducedFlow E H I v t₀ :=
  letI u := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose
  letI ε := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose_spec.2.choose
  haveI hε := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose_spec.2.choose_spec.1
  letI γ :=
    (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose_spec.2.choose_spec.2.choose
  haveI hγ := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1
    hv2).choose_spec.2.choose_spec.2.choose_spec
  { domain := u ×ˢ (Ico t₀ (t₀ + ε))
    isLocalFlowDomain := isLocalFlowDomain_sprod_ico t₀ hε
    map := γ
    flowOn := hγ.1 }

/-- A local two-sided flow at an interior point for a continuously differentiable vector field. -/
@[expose]
def LocalTwoSidedFlowAt [CompleteSpace E]
    (hv1 : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) : LocalInducedFlow E H I v t₀ :=
  letI u := (PR26394.exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt t₀ hv1 hx).choose
  letI ε :=
    (PR26394.exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt t₀ hv1 hx).choose_spec.2.choose
  haveI hε := (PR26394.exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt
    t₀ hv1 hx).choose_spec.2.choose_spec.1
  letI γ := (PR26394.exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt
    t₀ hv1 hx).choose_spec.2.choose_spec.2.choose
  haveI hγ := (PR26394.exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt
    t₀ hv1 hx).choose_spec.2.choose_spec.2.choose_spec
  { domain := u ×ˢ (Ioo (t₀ - ε) (t₀ + ε))
    isLocalFlowDomain := isLocalFlowDomain_sprod_ioo t₀ hε
    map := curry γ
    flowOn := by
      constructor
      · intro p t ⟨hp, ht⟩
        simp only [curry_apply, mem_prod, hp, true_and]
        exact (hγ p hp).2.1 _ ht
      · intro p ⟨t, ⟨hp, ht⟩⟩
        exact (hγ p hp).1 }

lemma mem_localRightFlowAt_domain [CompleteSpace E]
    (hv1 : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hv2 : IsInwardPointing (v x₀)) : (x₀, t₀) ∈ (LocalRightFlowAt t₀ hv1 hv2).domain := by
  have hu := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose_spec.1
  have hε := (exists_mem_nhds_isFlowOn_Ico_of_contMDiffAt t₀ hv1 hv2).choose_spec.2.choose_spec.1
  simp [LocalRightFlowAt, hε, mem_of_mem_nhds hu]

variable (v) in
/-- The maximal flow domain. -/
def MaximalFlowDomain (t₀ : ℝ) :=
  ⋃₀ {D : Set (M × ℝ) | ∃ (γ : LocalInducedFlow E H I v t₀), γ.domain = D}

@[instance_reducible]
def inhabited_LocalFlow [CompleteSpace E] [Inhabited M]
  (hv1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
  (hv2 : ∀ x, IsInwardPointing (v x)) : Inhabited (LocalInducedFlow E H I v t₀) :=
  ⟨LocalRightFlowAt t₀ (hv1 default) (hv2 default)⟩

/-- The maximal flow domain is a flow domain. -/
lemma isFlowDomain_maximalFlowDomain [CompleteSpace E] [Inhabited M]
    (hv1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hv2 : ∀ x, IsInwardPointing (v x)) (t₀ : ℝ) :
    IsFlowDomain t₀ (MaximalFlowDomain v t₀) := by
  intro p
  constructor
  · unfold MaximalFlowDomain
    simp_rw [sUnion_eq_biUnion, mem_iUnion, ofPred_exists]
    simp only [ofPred_eq_eq_singleton', iUnion_singleton_eq_range, mem_range, iUnion_exists,
      iUnion_iUnion_eq']
    suffices IsConnected (⋃ (y : LocalInducedFlow E H I v t₀)
        (hy : {x | (p, x) ∈ y.domain}.Nonempty), {x | (p, x) ∈ y.domain}) by
      simpa
    apply IsConnected.biUnion_of_reflTransGen
    · refine ⟨LocalRightFlowAt t₀ (hv1 p) (hv2 p), ?_⟩
      exact ⟨t₀, mem_ofPred_eq ▸ mem_localRightFlowAt_domain t₀ (hv1 p) (hv2 p)⟩
    · intro γ ⟨t, ht⟩
      exact (γ.isLocalFlowDomain p ⟨t, ht⟩).1
    · intro γ₁ ⟨t₁, ht₁⟩ γ₂ ⟨t₂, ht₂⟩
      rw [Relation.ReflTransGen.cases_tail_iff]
      right
      use γ₁, Relation.ReflTransGen.refl
      refine ⟨⟨t₀, ?_⟩, ⟨t₁, ht₁⟩⟩
      simp [(γ₁.isLocalFlowDomain p ⟨t₁, ht₁⟩).2, (γ₂.isLocalFlowDomain p ⟨t₂, ht₂⟩).2]
  · simp only [MaximalFlowDomain, mem_sUnion, mem_ofPred_eq, exists_exists_eq_and]
    exact ⟨LocalRightFlowAt t₀ (hv1 p) (hv2 p), mem_localRightFlowAt_domain t₀ (hv1 p) (hv2 p)⟩

open Classical in
variable (v) in
/-- The maximal flow. -/
def MaximalFlowMap [Inhabited M] (t₀ : ℝ) : M → ℝ → M :=
  fun x t ↦ if h : ∃ (γ : LocalInducedFlow E H I v t₀), (x, t) ∈ γ.domain then
      h.choose.map x t else default

#min_imports
