/-
Copyright (c) 2026 Hannah Scholz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hannah Scholz
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Geometry.Convex.Cone.Basic

/-!
# Prerequisites

This file collects basic lemmas and definitions that are needed in the rest of the formalisation.
They should go into Mathlib first.
There are these sections:

* Differential Geometry
* Analysis
* Topology
* Convexity
* Other

-/

@[expose] public section

open Set Function Filter Module EuclideanSpace
open scoped Topology Manifold ContDiff

/-! ## Differential Geometry -/
section DifferentialGeometry

variable {M H : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

variable {n : ℕ} [NeZero n]

variable {M' : Type*} {H' : Type*} [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H M']

-- ### Model with Corners

-- *Needed in* (at least) : this file
@[simp]
lemma modelWithCornersEuclideanHalfSpace_symm_val_apply {p : EuclideanHalfSpace n} :
    (𝓡∂ n).symm p.val = p := by
  rw [← modelWithCornersEuclideanHalfSpace_apply, ModelWithCorners.left_inv (𝓡∂ n) p]

-- *Needed in* (at least) : this file
lemma modelWithCornersEuclideanHalfSpace_isBoundaryPoint_iff {p : EuclideanHalfSpace n} :
    (𝓡∂ n).IsBoundaryPoint p ↔ ((𝓡∂ n) p).ofLp 0 = 0 := by
  simp [ModelWithCorners.isBoundaryPoint_iff, eq_comm,
    range_modelWithCornersEuclideanHalfSpace, chartAt_self_eq]

-- *Needed in* (at least) : - (but should be good to have)
lemma ModelWithCorners.IsBoundaryPoint.eq_zero_of_modelWithCornersEuclideanHalfSpace'
    {p : EuclideanHalfSpace n}
    (hp : (𝓡∂ n).IsBoundaryPoint p) : ((𝓡∂ n) p).ofLp 0 = 0 :=
  modelWithCornersEuclideanHalfSpace_isBoundaryPoint_iff.mp hp

-- *Needed in* (at least) : - (but should be good to have)
lemma modelWithCornersEuclideanHalfSpace_target (n : ℕ) [NeZero n] :
    (𝓡∂ n).target = { y | 0 ≤ y 0 } := by
  rw [(𝓡∂ n).target_eq, range_modelWithCornersEuclideanHalfSpace]

-- *Needed in* (at least) : - (but should be good to have)
lemma ModelWithCorners.IsBoundaryPoint.eq_zero_of_modelWithCornersEuclideanHalfSpace
    {M : Type*} [TopologicalSpace M] {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] {p : M} (hp : (𝓡∂ n).IsBoundaryPoint p) :
    ((extChartAt (𝓡∂ n) p) p).ofLp 0 = 0 :=
  modelWithCornersEuclideanHalfSpace_isBoundaryPoint_iff.mp hp

-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma modelWithCornersEuclideanHalfSpace_symm_apply_of_IsBoundaryPoint {p : EuclideanHalfSpace n} :
    (𝓡∂ n).symm ((𝓡∂ n) p) = p := by
  simp

-- *Needed in* (at least) : - (but should be good to have)
lemma modelWithCornersEuclideanHalfSpace_boundary_eq :
    (𝓡∂ n).boundary (EuclideanHalfSpace n) = {p | ((𝓡∂ n) p).ofLp 0 = 0} := by
  simp_rw [← modelWithCornersEuclideanHalfSpace_isBoundaryPoint_iff]
  rfl

-- *Needed in* (at least) : this file
lemma modelWithCornersEuclideanHalfSpace_isInteriorPoint_iff {p : EuclideanHalfSpace n} :
    (𝓡∂ n).IsInteriorPoint p ↔ ((𝓡∂ n) p).ofLp 0 > 0 := by
  simp [ModelWithCorners.isInteriorPoint_iff, range_modelWithCornersEuclideanHalfSpace,
    chartAt_self_eq]

-- *Needed in* (at least) : - (but should be good to have)
lemma modelWithCornersEuclideanHalfSpace_interior_eq :
    (𝓡∂ n).interior (EuclideanHalfSpace n) = {p | 0 < ((𝓡∂ n) p).ofLp 0} := by
  simp_rw [← modelWithCornersEuclideanHalfSpace_isInteriorPoint_iff]
  rfl

-- ### Derivatives

-- *Needed in* (at least) : - (but should be good to have)
theorem mvfderiv_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f f' : M → F} {x : M} (h : f = f') :
    d% f x = d% f' x := by subst h; rfl

-- *Needed in* (at least) : `IsInwardPointing.lean`
theorem mvfderivWithin_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f f' : M → F} {x : M} {s : Set M} (hL : ∀ x ∈ s, f' x = f x)
    (hx : f' x = f x) : d[s] f' x = d[s] f x :=
  (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hL).mfderivWithin_eq hx

-- *Needed in* (at least) : `IsInwardPointing.lean`
theorem MDifferentiableWithinAt.mvfderivWithin_mono {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : M → F} {x : M} {s t : Set M} (h : MDiffAt[s] f x)
    (hxt : UniqueMDiffAt[t] x) (h₁ : t ⊆ s) :
    d[t] f x = d[s] f x :=
  h.mfderivWithin_mono hxt h₁

-- *Needed in* (at least) : `IsInwardPointing.lean`
theorem mvfderiv_id_comp_mfderivWithin {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : M → F} {x : M} {s : Set M} (h : MDiffAt[s] f x)
    (hxs : UniqueMDiffAt[s] x) :
    d% (id : F → F) (f x) ∘SL mfderiv[s] f x = d[s] f x := by
  rw [← mvfderiv_comp_mfderivWithin x mdifferentiableAt_id h hxs, id_comp f]

-- **ToDo**: This is defeq abuse. Eliminate it!
-- *Needed in* (at least) : this file
theorem ModelWithCorners.mfderivWithin_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {x : E} (hx : x ∈ Set.range ↑I) :
    mfderivWithin 𝓘(𝕜, E) I I.symm (range I) x =
      (ContinuousLinearMap.id 𝕜 (TangentSpace (modelWithCornersSelf 𝕜 E) x)) := by
  apply (hasMFDerivWithinAt_symm I hx).mfderivWithin
  exact I.uniqueMDiffOn x hx

-- **ToDo**: This is defeq abuse. Eliminate it!
-- *Needed in* (at least) : this file
theorem ModelWithCorners.mvfderiv_I {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {x : H} :
    mvfderiv I I x = ContinuousLinearMap.id 𝕜 (TangentSpace I x) :=
   I.hasMFDerivAt.mfderiv

-- **Question**: could this even be a continuous linear equiv?
variable (I) in
@[simps]
-- *Needed in* (at least) : `IsInwardPointing.lean`
noncomputable def mvfderivModelWithCorners (p : H) :
    Homeomorph (TangentSpace I p) E where
  toFun := d% I p
  invFun :=  tangentSpaceCast I (I.symm (I p)) p ∘ mfderiv[range I] I.symm (I p) ∘
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) <| I p)
  left_inv v := by
    rw [I.mfderivWithin_symm (mem_range_self p), I.mvfderiv_I]
    rfl
  right_inv v := by
    rw [I.mfderivWithin_symm (mem_range_self p), I.mvfderiv_I]
    rfl
  continuous_toFun := (mfderiv% I p).continuous
  continuous_invFun := (mfderiv[range I] I.symm (I p)).continuous

-- *Needed in* (at least) : `IsInwardPointingVectorField.lean`
lemma coe_mvfderiv_modelWithCorners {p : H} :
    (d% I p : TangentSpace I p → E) = mvfderivModelWithCorners I p := rfl

variable (I) in
omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma isHomeomorph_mvfderiv_modelWithCorners (p : H) : IsHomeomorph (d% I p) :=
  (mvfderivModelWithCorners I p).isHomeomorph

variable (I) in
omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma bijective_mvfderiv_modelWithCorners (p : H) : Bijective (d% I p) :=
  (mvfderivModelWithCorners I p).toEquiv.bijective

-- ### PartialDiffeomorph

-- *Needed in* (at least) : this file
def Manifold.PartialDiffeomorphOfMaximalAtlas {f : OpenPartialHomeomorph M H} {n : ℕ∞ω}
    (hf : f ∈ IsManifold.maximalAtlas I n M) : PartialDiffeomorph I I M H n where
  toPartialEquiv := f.toPartialEquiv
  open_source := f.open_source
  open_target := f.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hf
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hf

-- This is just the definition of `IsLocalDiffeomorphAt` which is private
-- **ToDo**: Make this exposed in Mathlib.
-- *Needed in* (at least) : this file
lemma isLocalDiffeomorphAt_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {H₁ : Type*}
    [TopologicalSpace H₁] {H₂ : Type*} [TopologicalSpace H₂] (I : ModelWithCorners 𝕜 E H₁)
    (J : ModelWithCorners 𝕜 F H₂) {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] (n : WithTop ℕ∞) (f : M → N) (x : M) :
    IsLocalDiffeomorphAt I J n f x ↔
      ∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ EqOn f Φ Φ.source := by
 sorry

@[simps]
-- *Needed in* (at least) : this file
noncomputable def PartialDiffeomorph.mfderiv (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : (TangentSpace I p) ≃L[ℝ] (TangentSpace I' (f p)) where
  toFun := mfderiv% f p
  map_add' := (mfderiv% f p).map_add
  map_smul' := (mfderiv% f p).map_smul
  invFun := tangentSpaceCast I (f.symm (f p)) p ∘ mfderiv% f.symm (f p)
  left_inv v := by
    change (mfderiv% f.symm (f p)) ((mfderiv% f.toPartialEquiv p) v) = v
    rw [← mfderiv_comp_apply p ?_ (f.mdifferentiableAt (NeZero.ne n) hp) v]
    · rw [← mfderivWithin_of_isOpen f.open_source hp, mfderivWithin_congr_of_mem (f := id) ?_ hp]
      · rw [mfderivWithin_of_isOpen f.open_source hp, comp_apply, mfderiv_id]
        rfl
      exact f.leftInvOn
    · apply f.symm.mdifferentiableAt (NeZero.ne n)
      exact f.map_source' hp
  right_inv v := by
    change (mfderiv% f p) ((mfderiv% f.symm (f p)) v) = v
    have : f.symm (f p) = p := f.leftInvOn hp
    have : (mfderiv% f p) ((mfderiv% f.symm (f p)) v) = mfderiv% (f ∘ f.symm) (f p) v := by
      rw [mfderiv_comp_apply (f p) ?_
        (f.symm.mdifferentiableAt (NeZero.ne n) (f.map_source' hp)), symm_toPartialEquiv,
        f.leftInvOn hp]
      rw [symm_toPartialEquiv, f.leftInvOn hp]
      exact f.mdifferentiableAt (NeZero.ne n) hp
    rw [this]
    rw [← mfderivWithin_of_isOpen f.open_target (f.map_source' hp)]
    rw [mfderivWithin_congr_of_mem (f := id) ?_ (f.map_source' hp)]
    · rw [mfderivWithin_of_isOpen f.open_target (f.map_source' hp), comp_apply, mfderiv_id]
      rfl
    · exact f.symm.leftInvOn
  continuous_toFun := (mfderiv% f p).continuous
  continuous_invFun := (mfderiv% f.symm (f p)).continuous

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : - (but should be good to have)
lemma PartialDiffeomorph.mfderiv_eq (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : f.mfderiv p hp = mfderiv% f p := by
  rfl

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : - (but should be good to have)
lemma PartialDiffeomorph.mfderiv_symm_eq (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : (f.mfderiv p hp).symm =
      tangentSpaceCast I (f.symm (f p)) p ∘ mfderiv% f.symm (f p) := by
  rfl

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : - (but should be good to have)
lemma PartialDiffeomorph.leftInverse_mfderiv_symm (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : LeftInverse (mfderiv% f.symm (f p)) (mfderiv% f p) :=
  (f.mfderiv p hp).left_inv

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : - (but should be good to have)
lemma PartialDiffeomorph.rightInverse_mfderiv_symm (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : RightInverse (mfderiv% f.symm (f p)) (mfderiv% f p) :=
  (f.mfderiv p hp).right_inv

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma PartialDiffeomorph.isHomeomorph_mfderiv (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : IsHomeomorph (mfderiv% f p) :=
  (mfderiv p f hp).isHomeomorph

omit [IsManifold I ∞ M] [ChartedSpace H M'] in
-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma PartialDiffeomorph.bijective_mfderiv (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    (f : PartialDiffeomorph I I' M M' n)
    (hp : p ∈ f.source) : Bijective (mfderiv% f p) :=
  (mfderiv p f hp).toEquiv.bijective

-- ### IsLocalDiffeomorph

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : this file
lemma Manifold.localDiffeomorphOn_of_mem_maximalAtlas {f : OpenPartialHomeomorph M H} {n : ℕ∞ω}
    (hf : f ∈ IsManifold.maximalAtlas I n M) : IsLocalDiffeomorphOn I I n f f.source:= by
  intro x
  apply (Manifold.PartialDiffeomorphOfMaximalAtlas hf).isLocalDiffeomorphAt
  exact x.2

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : - (but should be good to have)
lemma Manifold.localDiffeomorphOn_symm_of_mem_maximalAtlas {f : OpenPartialHomeomorph M H} {n : ℕ∞ω}
    (hf : f ∈ IsManifold.maximalAtlas I n M) : IsLocalDiffeomorphOn I I n f.symm f.target := by
  intro x
  apply (Manifold.PartialDiffeomorphOfMaximalAtlas hf).symm.isLocalDiffeomorphAt
  exact x.2

-- ### Interior and Boundary Points

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : this file
lemma Manifold.isBoundaryPoint_iff_of_mem_maximalAtlas {f : OpenPartialHomeomorph M H} {n : ℕ∞ω}
    [NeZero n] (hf : f ∈ IsManifold.maximalAtlas I n M) {p : M} (hpf : p ∈ f.source) :
    I.IsBoundaryPoint p ↔ I.IsBoundaryPoint (f p) :=
  ((localDiffeomorphOn_of_mem_maximalAtlas hf) ⟨p, hpf⟩).isBoundaryPoint_iff (NeZero.ne n)

omit [IsManifold I ∞ M] in
@[simp]
lemma Manifold.isBoundaryPoint_chartAt_iff {p : M} {n : ℕ∞ω} [NeZero n] [IsManifold I n M] :
    I.IsBoundaryPoint (chartAt H p p) ↔ I.IsBoundaryPoint p :=
  (Manifold.isBoundaryPoint_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := n) p)
    (mem_chart_source H p)).symm

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : `IsInwardPointing.lean`
lemma Manifold.isInteriorPoint_iff_of_mem_maximalAtlas {f : OpenPartialHomeomorph M H} {n : ℕ∞ω}
    [NeZero n]
    (hf : f ∈ IsManifold.maximalAtlas I n M) {p : M} (hpf : p ∈ f.source) :
    I.IsInteriorPoint p ↔ I.IsInteriorPoint (f p) :=
  ((Manifold.localDiffeomorphOn_of_mem_maximalAtlas hf) ⟨p, hpf⟩).isInteriorPoint_iff
    (NeZero.ne n)

omit [IsManifold I ∞ M] in
@[simp]
-- *Needed in* (at least) : - (but should be good to have)
lemma Manifold.isInteriorPoint_chartAt_iff {p : M} {n : ℕ∞ω} [NeZero n] [IsManifold I n M] :
    I.IsInteriorPoint (chartAt H p p) ↔ I.IsInteriorPoint p :=
  (Manifold.isInteriorPoint_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := n) p)
    (mem_chart_source H p)).symm

-- ### Other

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : - (but should be good to have)
theorem extChartAt_target_subset {p : M} : (extChartAt I p).target ⊆ I.target := by simp

-- *Needed in* (at least) : `IsInwardPointingVectorField.lean`
noncomputable def chartAtMFderiv (n : ℕ∞ω) [NeZero n] [IsManifold I n M] (p : M) {x : M}
    (hx : x ∈ (chartAt H p).source) :
    (TangentSpace I x) ≃L[ℝ] (TangentSpace I (chartAt H p x)) :=
  (Manifold.PartialDiffeomorphOfMaximalAtlas
    (IsManifold.chart_mem_maximalAtlas (n := n) p)).mfderiv x hx

omit [IsManifold I ∞ M] in
-- *Needed in* (at least) : this file
lemma coe_chartAtMFderiv (p : M) {n : ℕ∞ω} [NeZero n] [IsManifold I n M] {x : M}
    (hx : x ∈ (chartAt H p).source) :
    (chartAtMFderiv n p hx).toContinuousLinearMap = mfderiv% (chartAt H p) x :=
  rfl

-- *Needed in* (at least) : `IsInwardPointingVectorField `
lemma mfderiv_chart_inverse_eq {M : Type*} {H : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω) [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
    [IsManifold (H := H) I n M] (p q : M) (hq : q ∈ (chartAt H p).source) :
    (mfderiv[(chartAt H p).source] (chartAt H p) q).inverse =
      (chartAtMFderiv n p hq).symm.toContinuousLinearMap := by
  rw [mfderivWithin_of_mem_nhds ((chartAt H p).open_source.mem_nhds hq),
    ← coe_chartAtMFderiv p hq (n := n)]
  exact ContinuousLinearMap.inverse_equiv _

-- *Needed in* (at least) : this file
instance {p : M} : NormedAddCommGroup (TangentSpace I p) := by
  unfold TangentSpace
  infer_instance

-- *Needed in* (at least) : `IsInwardPointingVectorField.lean`
instance (p : M) : NormedSpace ℝ (TangentSpace I p) := by
  unfold TangentSpace
  infer_instance

omit [IsManifold I ∞ M] in
variable (I M) in
-- *Needed in* (at least) : `IsInwardPointingVectorField.lean`
lemma IsManifold_one_of_neZero {n : ℕ∞} [NeZero n] [IsManifold I n M] : IsManifold I 1 M := by
  apply IsManifold.of_le (n := n)
  suffices n ≠ 0 by
    rw [ENat.one_le_iff_ne_zero_withTop]
    norm_cast
  exact NeZero.ne n

-- *Needed in* (at least) : `IsInwardPointingVectorField.lean`
instance {n : ℕ∞} [NeZero n] : NeZero (n : ℕ∞ω) where
  out := by
    norm_cast
    exact NeZero.out

end DifferentialGeometry

/-! ## Analysis -/
section Analysis

-- *Needed in* (at least) : - (but should be good to have)
theorem nhdsWithin_of_mem_of_subset {α : Type u_1} [TopologicalSpace α] {a : α} {s t : Set α}
    (h : s ∈ nhdsWithin a t) (h1 : s ⊆ t) :
    nhdsWithin a s = nhdsWithin a t := by
  rw [← inter_eq_self_of_subset_left h1]
  exact nhdsWithin_inter_of_mem h

-- *Needed in* (at least) : `PicardLindelofBoundary.lean`
theorem Metric.continuousWithinAt_iff_le {α : Type u} {β : Type v} [PseudoMetricSpace α]
  [PseudoMetricSpace β] {f : α → β} {a : α} {s : Set α} :
    ContinuousWithinAt f s a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : α⦄, x ∈ s → dist x a ≤ δ → dist (f x) (f a) ≤ ε := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    use δ / 2, half_pos hδ
    intro x hx hxδ
    exact le_of_lt (h hx (lt_of_le_of_lt hxδ (half_lt_self hδ)))
  · intro h ε  hε
    obtain ⟨δ, hδ, h⟩ := h (ε / 2) (half_pos hε)
    use δ, hδ
    intro x hx hxδ
    exact lt_of_le_of_lt (h hx hxδ.le) (half_lt_self hε)

-- **Original**: from PR 26394 by Winston Yin
-- *Needed in* (at least) : `References.PR26394.ExistUnique.lean`
theorem Filter.eventually_prod_iff_exists_mem {α β : Type*} {f : Filter α} {g : Filter β}
    {p : α × β → Prop} : (∀ᶠ x in f ×ˢ g, p x) ↔ ∃ s ∈ f, ∃ t ∈ g, ∀ x ∈ s, ∀ y ∈ t, p ⟨x, y⟩ := by
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨fun ⟨st, hst, h⟩ ↦ ?_, fun ⟨s, hs, t, ht, h⟩ ↦ ?_⟩
  · have ⟨s, hs, t, ht, hp⟩ := Filter.mem_prod_iff.mp hst
    exact ⟨s, hs, t, ht, fun x hx y hy ↦ h _ <| hp ⟨hx, hy⟩⟩
  · exact ⟨s ×ˢ t, Filter.prod_mem_prod hs ht, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ h x hx y hy⟩

end Analysis

/-! ## Topology -/
section Topology

-- *Needed in* (at least) : this file
theorem closure_iInter_subset {X : Type*} [TopologicalSpace X] {ι : Sort*} (s : ι → Set X) :
     closure (⋂ i, s i) ⊆ ⋂ i, closure (s i) :=
  subset_iInter fun i ↦ closure_mono (iInter_subset s i)

@[simp]
theorem closure_quadrant {n : ℕ} (p : ENNReal) (a : ℝ) :
    closure { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i, a ≤ y i } = { y | ∀ i, a ≤ y i } := by
  rw [ofPred_forall]
  refine subset_antisymm ?_ subset_closure
  apply (closure_iInter_subset _).trans
  simp

theorem map_mem_interior {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {s : Set X} {x : X} {t : Set Y} (hf : IsOpenMap f) (hx : x ∈ interior s)
    (ht : Set.MapsTo f s t) : f x ∈ interior t :=
  hf.mapsTo_interior ht hx

-- *Needed in* (at least) : this file
theorem map_mem_interior₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} {x : X} {y : Y} {s : Set X} {t : Set Y} {u : Set Z}
    (hf : IsOpenMap (Function.uncurry f)) (hx : x ∈ interior s) (hy : y ∈ interior t)
    (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ u) :
    f x y ∈ interior u :=
  have H₁ : (x, y) ∈ interior (s ×ˢ t) := by simpa only [interior_prod_eq] using mk_mem_prod hx hy
  have H₂ : MapsTo (uncurry f) (s ×ˢ t) u := forall_prod_set.2 h
  hf.mapsTo_interior H₂ H₁

open TopologicalSpace

-- *Needed in* (at least) : this file
lemma TopologicalSpace.isTopologicalBasis_prod_open {α β : Type*} [t : TopologicalSpace α]
    [TopologicalSpace β] :
    IsTopologicalBasis
      (image2 (fun x1 x2 ↦ x1 ×ˢ x2) {U : Set α | IsOpen U} {U : Set β | IsOpen U}) :=
  isTopologicalBasis_opens.prod isTopologicalBasis_opens

-- *Needed in* (at least) : this file
lemma isOpenMap_add {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] {E : Type*}
    [AddCommGroup E] [TopologicalSpace E] [ContinuousConstVAdd E E] :
      IsOpenMap fun (p : E × E) ↦ p.1 + p.2 := by
  rw [isTopologicalBasis_prod_open.isOpenMap_iff]
  simp only [mem_image2, mem_ofPred_eq, forall_exists_index, and_imp]
  intro s U hU V hV rfl
  rw [add_image_prod]
  exact hV.add_left

-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
theorem continuousWithinAt_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {s : Set X} {x : X} : ContinuousWithinAt f s x ↔ ∀ A ∈ 𝓝 (f x), f ⁻¹' A ∈ 𝓝[s] x :=
  Iff.rfl

@[to_dual]
-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
theorem nhdsWithin_Icc_eq_nhdsLE' {α : Type u} [TopologicalSpace α] [LinearOrder α]
    [ClosedIicTopology α] {a b c : α} (h : a < c) : 𝓝[Icc a b] c = 𝓝[Iic b] c :=
  nhdsWithin_inter_of_mem <| nhdsWithin_le_nhds <| Ici_mem_nhds h

@[to_dual]
-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
theorem nhdsWithin_Ioc_eq_nhdsLE' {α : Type u} [TopologicalSpace α] [LinearOrder α]
    [ClosedIicTopology α] {a b c : α} (h : a < c) : 𝓝[Ioc a b] c = 𝓝[Iic b] c :=
  nhdsWithin_inter_of_mem <| nhdsWithin_le_nhds <| Ioi_mem_nhds h

-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
lemma image_pointReflection_mem_nhdsWithin_le {G : Type*} [AddGroup G] [TopologicalSpace G]
    [Preorder G] [IsTopologicalAddTorsor G] [OrderedSub G] [AddRightMono G] [AddRightReflectLE G]
    {x : G} {s : Set G} (hs : s ∈ 𝓝[≥] x) : Equiv.pointReflection x '' s ∈ 𝓝[≤] x := by
  rw [Equiv.image_eq_preimage_symm]
  apply ContinuousWithinAt.preimage_mem_nhdsWithin'
  · rw [Equiv.pointReflection_symm, ← Homeomorph.coe_pointReflection x]
    exact (Homeomorph.pointReflection x).continuous.continuousWithinAt
  · rw [Equiv.pointReflection_symm, Equiv.pointReflection_self]
    convert hs
    ext y
    simp [Equiv.pointReflection_apply]

-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
lemma image_pointReflection_mem_nhdsWithin_ge {G : Type*} [AddGroup G] [TopologicalSpace G]
    [Preorder G] [IsTopologicalAddTorsor G] [OrderedSub G] [AddRightMono G] [AddRightReflectLE G]
    {x : G} {s : Set G} (hs : s ∈ 𝓝[≤] x) : Equiv.pointReflection x '' s ∈ 𝓝[≥] x := by
  rw [Equiv.image_eq_preimage_symm]
  apply ContinuousWithinAt.preimage_mem_nhdsWithin'
  · rw [Equiv.pointReflection_symm, ← Homeomorph.coe_pointReflection x]
    exact (Homeomorph.pointReflection x).continuous.continuousWithinAt
  · rw [Equiv.pointReflection_symm, Equiv.pointReflection_self]
    convert hs
    ext y
    simp [Equiv.pointReflection_apply]

-- *Needed in* (at least) : `IntegralMCurveBoundary.lean`
lemma hasDerivAt_pointReflection {G : Type*} [NontriviallyNormedField G] [ContinuousSMul G G]
    {x y : G} : HasDerivAt ((Equiv.pointReflection x)) (-1) y := by
  simp only [Equiv.pointReflection, Equiv.coe_trans, Equiv.coe_vaddConst, vadd_eq_add,
    Equiv.coe_constVSub, vsub_eq_sub, comp_def, hasDerivAt_add_const_iff]
  rw [neg_eq_zero_sub 1]
  exact (hasDerivAt_const y x).sub (hasDerivAt_id' y)

-- *Needed in* (at least) : `Flows.lean`
theorem ContinuousWithinAt.comp₂ {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {f : β × γ → δ} {g : α → β} {h : α → γ} {x : α}
    {t : Set (β × γ)} {s : Set α} (hst : MapsTo (fun x ↦ (g x, h x)) s t)
    (hf : ContinuousWithinAt f t (g x, h x)) (hg : ContinuousWithinAt g s x)
    (hh : ContinuousWithinAt h s x) :
    ContinuousWithinAt (fun x ↦ f (g x, h x)) s x :=
  ContinuousWithinAt.comp hf (hg.prodMk_nhds hh) hst

end Topology

/-! ## Convexity -/
section Convexity

-- *Needed in* (at least) : `DerivableCon.lean`
theorem Convex.add_smul_mem_icc {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [PosMulReflectLT 𝕜]
    [AddCommGroup E]
    [Module 𝕜 E] {s : Set E} [AddRightMono 𝕜] (hs : Convex 𝕜 s) {x y : E} (hx : x ∈ s) {r : 𝕜}
    (hr : 0 < r)
    (hy : x + r • y ∈ s) {t : 𝕜} (ht : t ∈ Set.Icc 0 r) : x + t • y ∈ s := by
  rw [← div_mul_cancel₀ t hr.ne.symm, mul_smul]
  apply hs.add_smul_mem hx hy
  refine ⟨div_nonneg ht.1 hr.le, (div_le_one hr).mpr ht.2⟩

@[simps]
-- *Needed in* (at least) : `IsInwardPointing.lean`
noncomputable def ConvexCone.interior {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] {E : Type*}
    [AddCommGroup E] [TopologicalSpace E] [MulAction 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [ContinuousConstVAdd E E] (K : ConvexCone 𝕜 E) : ConvexCone 𝕜 E where
  carrier := _root_.interior K
  smul_mem' _ hc _ hv :=
    map_mem_interior (isOpenMap_smul₀ hc.ne.symm) hv fun _ hx ↦ K.smul_mem hc hx
  add_mem' _ hv _ hw :=
    map_mem_interior₂ (isOpenMap_add (𝕜 := 𝕜)) hv hw fun _ ha _ hb ↦ K.add_mem ha hb

-- *Needed in* (at least) : `DerivableCone.lean`
noncomputable def ConvexCone.ofConvexSmul (R M : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommMonoid M] [DistribMulAction R M] (s : Set M) (hs : Convex R s)
    (h : ∀ (c : R) (_ : c > 0), ∀ ⦃x : M⦄, x ∈ s → c • x ∈ s) : ConvexCone R M where
  carrier := s
  smul_mem' := h
  add_mem' x hx y hy := by
    rw [← one_smul R (x + y), ← mul_div_cancel₀ 1 (zero_lt_two).ne.symm, mul_smul, smul_add]
    apply h _ zero_lt_two
    exact hs hx hy (half_pos zero_lt_one).le (half_pos zero_lt_one).le (add_halves 1)

end Convexity

/-! ## Other -/
section Other

-- *Needed in* (at least) : `PicardLindelofBoundary.lean`
theorem NormedSpace.isVonNBounded_closedBall' (𝕜 : Type*) (E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) (r : ℝ) :
    Bornology.IsVonNBounded 𝕜 (Metric.closedBall x r) := by
  apply (isVonNBounded_closedBall _ _ _).subset (s₂ := Metric.closedBall 0 (‖x‖ + r))
  apply Metric.closedBall_subset_closedBall'
  simp [add_comm]

-- *Needed in* (at least) : this file
lemma mem_segment_iff_exists_icc (𝕜 : Type*) {E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (x y z : E) : z ∈ segment 𝕜 x y ↔ ∃ i ∈ Icc (0 : 𝕜) 1, z = x + i • (y - x) := by
  refine ⟨fun ⟨a, b, ha, hb, hab, habx⟩ ↦ ?_, fun ⟨i, hi1, hi2⟩ ↦ ?_⟩
  · use b
    refine ⟨⟨hb, ?_⟩, ?_⟩
    · rw [← hab]
      exact (le_add_iff_nonneg_left b).mpr ha
    · rw [← habx, smul_sub, add_sub, eq_sub_iff_add_eq, add_right_comm, ← add_smul, hab, one_smul]
  · use ((1 : 𝕜) - i), i
    refine ⟨sub_nonneg.2 hi1.2, hi1.1, sub_add_cancel 1 i, ?_⟩
    rw [sub_smul, one_smul, add_comm_sub, ← smul_sub, hi2]

-- *Needed in* (at least) : `PicardLindelofBoundary.lean`
lemma add_mem_segment_iff_exists_icc (𝕜 : Type*) {E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (x y z : E) : x + z ∈ segment 𝕜 x y ↔ ∃ i ∈ Icc (0 : 𝕜) 1, z = i • (y - x) := by
  simp_rw [mem_segment_iff_exists_icc, add_left_cancel_iff]

@[simp]
-- *Needed in* (at least) : `IntegralMCurveBoundary`
theorem left_lt_midpoint {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module k E]
    [IsStrictOrderedModule k E] [PosSMulReflectLE k E] {a b : E} :
    a < midpoint k a b ↔ a < b :=
  left_lt_lineMap_iff_lt <| inv_pos.2 zero_lt_two

@[simp]
-- *Needed in* (at least) : `IntegralMCurveBoundary`
theorem midpoint_lt_right {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module k E]
    [IsStrictOrderedModule k E] [PosSMulReflectLE k E] {a b : E} :
    midpoint k a b < b ↔ a < b :=
  lineMap_lt_right_iff_lt two_inv_lt_one

open Classical in
@[nolint unusedArguments]
-- *Needed in* (at least) : this file
noncomputable def iUnionLift' {α : Type*} {ι β : Sort _} [Inhabited β] (S : ι → Set α)
    (f : ∀ _, α → β)
    (_ : ∀ (i j) (x : α) (_ : x ∈ S i) (_ : x ∈ S j), f i x = f j x) (x : α) : β :=
  if hx : ∃ i, x ∈ S i then
    let i := Classical.choose hx
    f i x
  else
    default

-- *Needed in* (at least) : - (probably needed in the future)
lemma iUnionLift'_eq {α : Type*} {ι β : Sort _} [Inhabited β] {S : ι → Set α}
    {f : ∀ _, α → β}
    (hf : ∀ (i j) (x : α) (_ : x ∈ S i) (_ : x ∈ S j), f i x = f j x)
    {x : α} {i : ι} (hx : x ∈ S i) : iUnionLift' S f hf x = f i x := by
  rw [iUnionLift', dite_eq_left ⟨i, hx⟩]

-- *Needed in* (at least) : `DerivableCone` :
lemma smul_ici_zero_of_lt {α : Type*} {β : Type*} [GroupWithZero α] [PartialOrder α]
    [PosMulReflectLT α] [Preorder β] [AddMonoid β] [DistribMulAction α β] [PosSMulMono α β]
    [PosSMulReflectLE α β] {c : α} (hc : c > 0) :
    letI := Set.smulSet (α := α) (β := β)
    c • Ici (0 : β) = Ici (0 : β) := by
  ext x
  simp [mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_nonneg_iff_nonneg_of_pos_left (inv_pos.mpr hc)]

open Nat

-- *Needed in* (at least) : this file
lemma exists_between_of_tendsto_atTop_nhds {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [ClosedIciTopology β] {t : ℕ → β} (b : β) (ht : Tendsto t atTop (𝓝 b)) {x : β}
    (hx : x ∈ Ioc b (t 0)) : ∃ n, x ∈ Ioc (t (n + 1)) (t n) := by
  have h : ∃ n, t (n + 1) < x := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ( ht.eventually_lt_const hx.1)
    exact ⟨N, hN _ (le_add_right N 1)⟩
  have h' m := Nat.find_min h (m := m)
  simp only [not_lt] at h'
  refine ⟨Nat.find h, ?_⟩
  refine ⟨?_, ?_⟩
  · simp [Nat.find_spec h]
  · by_cases! h0 : Nat.find h = 0
    · simp [h0, hx.2]
    · rw [← sub_one_add_one h0]
      exact h' _ (sub_one_lt h0)

-- *Needed in* (at least) : this file
lemma Antitone.le_of {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [ClosedIciTopology β] {t : ℕ → β} (ht : Antitone t) {n m : ℕ} {x : β}
    (hxn : x ∈ Ioc (t (n + 1)) (t n))
    (hxm : x ≤ t m) : m ≤ n := by
  by_contra! hmn
  suffices t m < t m from (lt_self_iff_false (t m)).mp this
  calc
    t m ≤ t (n + 1) := ht.imp (add_one_le_iff.mpr hmn)
    _ < x := hxn.1
    _ ≤ t m := hxm

-- *Needed in* (at least) : `DerivableCone.lean`
lemma existsUnique_between_of_tendsto_atTop_nhds {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [ClosedIciTopology β] {t : ℕ → β} (ht : Antitone t) (b : β) (htb : Tendsto t atTop (𝓝 b))
    {x : β} (hx : x ∈ Ioc b (t 0)) : ∃! n, x ∈ Ioc (t (n + 1)) (t n) := by
  unfold ExistsUnique
  obtain ⟨n, hn⟩ := exists_between_of_tendsto_atTop_nhds b htb hx
  use n, hn
  intro y hy
  by_contra! hyn
  wlog hyn' :  y < n generalizing n y
  · exact this y hy n hn hyn.symm (lt_of_le_of_ne (not_lt.mp hyn') hyn.symm)
  · suffices n ≤ y by linarith
    exact ht.le_of hy hn.2

end Other
