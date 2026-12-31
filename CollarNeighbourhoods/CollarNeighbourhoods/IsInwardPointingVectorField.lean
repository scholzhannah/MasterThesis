/-
Copyright (c) 2026 Hannah Scholz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hannah Scholz
-/
module

public import CollarNeighbourhoods.IsInwardPointing
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Inward Pointing Vector Fields on Smooth Manifolds

This file defines an inward pointing vector field.

## Main Definitions

* `SmoothInwardPointingVec`: a smooth inward pointing vector field on a smooth manifold.

## Main Results

* `contMDiff_smoothInwardPointingVec`: the vector field `SmoothInwardPointingVec` is smooth.
* `isInwardPointing_smoothInwardPointingVec`: the vector field `SmoothInwardPointingVec` is inward
  pointing.

## ToDo

* generalize to other manifolds that admit a partition of unity e.g. Hilbert Manifolds
* define $C^m$ partitions of unity and then generalise to this

-/

@[expose] public section

open Set Function Filter Module EuclideanSpace Convexity
open scoped Topology Manifold ContDiff

noncomputable section

variable {M H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} {n : ℕ∞}
  [NeZero n] [IsManifold I n M]

variable (I) in
/-- An inward pointing vector field on the model space. -/
def InwardPointingVec (x : H) : TangentSpace I x :=
  letI y := I.nonempty_interior.choose
  (mvfderivModelWithCorners I x).symm (y - I x)

lemma mvfderiv_modelWithCorners_inwardPointingVec (x : H) :
    letI y := I.nonempty_interior.choose
    d% I x (InwardPointingVec I x) = y - I x := by
  unfold InwardPointingVec
  rw [← comp_apply (f := mvfderiv I I x) (g := (mvfderivModelWithCorners I x).symm),
    coe_mvfderiv_modelWithCorners, Homeomorph.self_comp_symm, id_eq]

include n in
lemma IsInwardPointing_inwardPointingVec (x : H) :
    IsInwardPointing (I := I) (InwardPointingVec I x) := by
  rw [isInwardPointing_iff_inwardPointing_extChartAt (n := n), extChartAt_self_eq,
    inwardPointing_iff_exist I.convex_range I.nonempty_interior (by exact mem_range_self _)]
  use 1, one_pos
  simpa [InwardPointingVec, -mvfderivModelWithCorners_symm_apply,
    coe_mvfderiv_modelWithCorners] using I.nonempty_interior.choose_spec

lemma Bundle.TotalSpace.coe_chart_tangentSpace {p : H} {v : TangentSpace I p}
    (x : H) (xv : TangentSpace I x) :
    (chartAt (ModelProd H E) (⟨p, v⟩ : Bundle.TotalSpace E (TangentSpace I))) ⟨x, xv⟩ =
      (x, (d% I x) xv) := by
  simp [Bundle.TotalSpace.toProd, I.mvfderiv_I]
  rfl

lemma extChartAt_tangent_inwardPointingVec (x : H) {p : H} {v : TangentSpace I p} :
    letI y := I.nonempty_interior.choose
    (extChartAt I.tangent (⟨p, v⟩ : Bundle.TotalSpace E (TangentSpace I)))
      (T% (InwardPointingVec (I := I) x)) = ⟨I x, y - I x⟩ := by
  rw [extChartAt_coe, comp_apply]
  simp [Bundle.TotalSpace.coe_chart_tangentSpace, mvfderiv_modelWithCorners_inwardPointingVec x]

lemma contMDiff_inwardPointVec : CMDiff ∞ (T% (InwardPointingVec (I := I))) := by
  let y := I.nonempty_interior.choose
  rw [contMDiff_iff_target]
  constructor
  · -- this proof is evry def-eq abusy and should ideally be changed
    rw [← (tangentBundleModelSpaceHomeomorph (I := I)).comp_continuous_iff, comp_def,
      tangentBundleModelSpaceHomeomorph_coe]
    apply continuous_id'.prodMk
    -- This is the goal state that we should be in:
    suffices Continuous fun x ↦ mvfderiv I I x (InwardPointingVec I x) by
      convert this with x
      simp [ModelWithCorners.mvfderiv_I I]
      rfl
    simp_rw [InwardPointingVec, ← mvfderivModelWithCorners_apply, Homeomorph.apply_symm_apply]
    exact (continuous_sub_left y).comp' I.continuous
  · intro ⟨p, v⟩
    simp_rw [comp_def, extChartAt_tangent_inwardPointingVec]
    exact (I.contMDiff.prodMk_space (contMDiff_const.sub I.contMDiff)).contMDiffOn

variable (I) in
/-- An local inward pointing vector field on a manifold. -/
def InwardPointingVecWithinAt (p : M) : (q : M) → TangentSpace I q :=
  VectorField.mpullbackWithin I I (chartAt H p) (InwardPointingVec I) (chartAt H p).source

include n in
lemma IsInwardPointing_inwardPointingVecWithinAt (p : M) (q : M) (hq : q ∈ (chartAt H p).source) :
    IsInwardPointing (InwardPointingVecWithinAt I p q) := by
  rw [InwardPointingVecWithinAt, VectorField.mpullbackWithin, mfderiv_chart_inverse_eq n p q hq,
    isInwardPointing_iff_chartAt' hq (n := n), ← coe_chartAtMFderiv (n := n) p hq]
  suffices IsInwardPointing (InwardPointingVec I ((chartAt H p) q)) by
    convert this
    exact (chartAtMFderiv n p hq).apply_symm_apply (c := InwardPointingVec I ((chartAt H p) q))
  exact IsInwardPointing_inwardPointingVec (n := n) _

lemma contMDiffOn_inwardPointingWithinVecAt [CompleteSpace E] [IsManifold I (n + 1) M] (p : M) :
    letI := IsManifold_one_of_neZero M I (n := n)
    CMDiff[(chartAt H p).source] n (T% (InwardPointingVecWithinAt I p)) := by
  let := IsManifold_one_of_neZero M I (n := n)
  have : (chartAt H p).source = (chartAt H p).source ∩ (chartAt H p) ⁻¹' (chartAt H p).target := by
    rw [left_eq_inter]
    exact (chartAt H p).source_preimage_target
  rw [this]
  apply ContMDiffOn.mpullbackWithin_vectorField_inter (m := n) (n := n + 1)
  · exact (contMDiff_inwardPointVec.of_le ENat.LEInfty.out).contMDiffOn
  · exact contMDiffOn_chart
  · intro x ⟨hx, _⟩
    rw [mfderivWithin_of_isOpen (chartAt H p).open_source hx]
    use chartAtMFderiv n p hx
    exact coe_chartAtMFderiv p hx
  · exact (chartAt H p).open_source.uniqueMDiffOn
  · norm_cast

lemma contMDiffOn_inwardPointingWithinVecAt_infty [CompleteSpace E] [IsManifold I ∞ M] (p : M) :
    CMDiff[(chartAt H p).source] ∞ (T% (InwardPointingVecWithinAt I p)) := by
  have : IsManifold I (∞ + 1) M := by
    rw [ENat.coe_top_add_one]
    infer_instance
  have : NeZero (⊤ : ℕ∞) := by
    constructor
    exact ENat.top_ne_zero
  exact contMDiffOn_inwardPointingWithinVecAt _

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (M I) in
/-- A smooth inward pointing vector field on a smooth manifold. -/
noncomputable def SmoothInwardPointingVec (p : M) : TangentSpace I p :=
  letI f := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M).choose
  ∑ᶠ (i : M), (f i) p • InwardPointingVecWithinAt I i p

-- **ToDO**: write a general lemma that one can combine vector field in this way
/-- The vector field `SmoothInwardPointingVec` is smooth. -/
lemma contMDiff_smoothInwardPointingVec : CMDiff ∞ (T% (SmoothInwardPointingVec M I)) := by
  let f := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M).choose
  have hf : f.IsSubordinate fun x ↦ (chartAt H x).source :=
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M).choose_spec
  apply ContMDiff.finsum_section_of_locallyFinite (f.locallyFinite.smul_left _)
  intro i
  exact (f i).contMDiff.contMDiffOn.smul_section_of_tsupport (chartAt H i).open_source (hf i)
    (contMDiffOn_inwardPointingWithinVecAt_infty i)

include n in
/-- The vector field `SmoothInwardPointingVec` is inward pointing. -/
lemma isInwardPointing_smoothInwardPointingVec (p : M) :
    IsInwardPointing (SmoothInwardPointingVec M I p) := by
  let f := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M).choose
  let hf : f.IsSubordinate fun x ↦ (chartAt H x).source :=
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M).choose_spec
  unfold SmoothInwardPointingVec
  apply SmoothPartitionOfUnity.finsum_smul_mem_convex _ (mem_univ _) ?_
    (convex_isInwardPointing (n := n))
  intro i (hi : f i p ≠ 0)
  apply IsInwardPointing_inwardPointingVecWithinAt (n := n)
  contrapose hi
  exact image_eq_zero_of_notMem_tsupport (notMem_subset (hf i) hi)
