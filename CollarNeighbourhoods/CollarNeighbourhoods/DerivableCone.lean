/-
Copyright (c) 2026 Hannah Scholz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hannah Scholz
-/
module

public import CollarNeighbourhoods.PR42255
public import CollarNeighbourhoods.ToMathlib
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.TangentCone.Seq
public import Mathlib.Analysis.Convex.Cone.Closure

/-!

# Derivable Cone

In this file we define the derivable cone and show that it agrees with the tangent cone.

## Main Definitions

* `derivableWithinAt`: a vector `v` is derivable within a set `s` at at point `p` if there is a
  curve `γ : ℝ → E` which is differentiable at `0` from the right with derivative `v`, `γ 0 = p` and
  approaching `0` from the right, the curve runs in `s`.
* `derivableCone`: the convex cone of derivable vectors within a convex set `s` at a point `p`.
* `feasibleCone`: the set of feasible directions to a convex set `s` at a point `p`, i.e. the set of
  `v` such that there is an `r > 0` with `p + r • v ∈ s`, forms a convex cone.
* `inwardPointing`: a vector `v` is inward pointing within a set `s` at a point `p` if it is in the
  topological interior of the set of derivable vectors within `s` at `p`.

## Main Statements

* `isClosed_derivableCone`: if `p ∈ s` for a convex set `s` and a point `p`, then the derivable cone
  to `s` at `p` is closed.
* `Convex.posTangentConeAt_eq_closure`: if `p ∈ s`, then the tangent cone to `s` at `p` agrees with
  the closure of the feasible cone to `s` at `p`.
* `Convex.derivableCone_eq_closure_feasibleCone`: if `p ∈ s`, then the derivable cone to `s` at `p`
  agrees with the closure of the feasible cone to `s` at `p`.
* `Convex.derivableCone_eq_posTangentCone`: if `p ∈ s`, then the derivable cone to `s` at `p` agrees
  with the tangent cone to `s` at `p`.
* `inwardPointing_iff_exist`: if `s` is convex with non-empty interior and `p ∈ s`, then `v` is
  inward pointing within `s` at `p` if and only if there is an `r > 0` such that
  `p + r • v ∈ interior s`.

## References

* "Variational Analysis" by Ralph Tyrrell Rockafellar
* "Existence of differentiable curves in convex sets and the concept of direction of the flow in
  mass transportation" by Rodolfo Ríos-Zertuche (`https://arxiv.org/pdf/1810.05999`)

## ToDos

* `ConvexCone` should be replaced by `PointedCone`
  (see `https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Design.20for.20positive.20cones`)
* Investigate whether some declarations could be generalised to `p ∈ closure s` instead of `p ∈ s`.

-/

@[expose] public noncomputable section

open Set Function Filter Module EuclideanSpace Metric Nat
open scoped Topology Manifold ContDiff

noncomputable section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [LinearOrder 𝕜] [PosMulReflectLT 𝕜] [IsStrictOrderedRing 𝕜]
  [OrderTopology 𝕜]

/-! # Derivable Cone -/
section DerivableCone

/-- A vector `v` is derivable within a set `s` at at point `p` if there is a curve `γ : ℝ → E`
which is differentiable at `0` from the right with derivative `v`, `γ 0 = p` and approaching
`0` from the right, the curve runs in `s`. -/
def derivableWithinAt (s : Set E) (p : E) (v : E) : Prop :=
   ∃ (γ : ℝ → E), DifferentiableWithinAt ℝ γ (Ici 0) 0 ∧ γ 0 = p ∧
      derivWithin γ (Ici 0) (0 : ℝ) = v ∧ ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ x ∈ s

/-- The set of vectors derivable within a convex set `s` at a point `p` is convex. -/
private lemma convex_derivableCone {s : Set E} {p : E} (hs : Convex ℝ s) :
    Convex ℝ {v | derivableWithinAt s p v} := by
  rw [convex_iff_add_mem]
  intro x ⟨γ, hγ, hγp, hγv, hγs⟩ y ⟨δ, hδ, hδp, hδv, hδs⟩ a b ha hb hab
  use a • γ + b • δ
  simp only [Pi.add_apply, Pi.smul_apply, hγp, hδp, Convex.combo_self hab p, true_and]
  refine ⟨(hγ.const_smul a).add (hδ.const_smul b), ?_, ?_⟩
  · rw [derivWithin_add (hγ.const_smul a) (hδ.const_smul b),
      derivWithin_const_smul_field, derivWithin_const_smul_field, hγv, hδv]
  · rw [eventually_iff_exists_mem] at hγs hδs ⊢
    -- lemma to shorten the next 5 lines
    obtain ⟨t1, ht1, ht1s⟩ := hγs
    obtain ⟨t2, ht2, ht2s⟩ := hδs
    rw [mem_nhdsGE_iff_exists_Icc_subset] at ht1 ht2
    obtain ⟨u1, hu1, hu1t1⟩ := ht1
    obtain ⟨u2, hu2, hu2t2⟩ := ht2
    use Icc 0 (min u1 u2), Icc_mem_nhdsGE (lt_min hu1 hu2)
    intro y ⟨hy1, hy2⟩
    exact hs (ht1s _ (hu1t1 ⟨hy1, hy2.trans (min_le_left _ _)⟩))
      (ht2s _ (hu2t2 ⟨hy1, hy2.trans (min_le_right _ _)⟩)) ha hb hab

/-- The convex cone of derivable vectors within a convex set `s` at a point `p`. -/
@[simps!]
def derivableCone {s : Set E} (p : E) (hs : Convex ℝ s) : ConvexCone ℝ E :=
  ConvexCone.ofConvexSmul ℝ E {v | derivableWithinAt s p v} (by exact convex_derivableCone hs)
    (by
      intro c hc x ⟨γ, hγ, hγp, hγv, hγs⟩
      use fun t ↦ γ (c * t)
      refine ⟨?_, by simp [hγp], ?_, ?_⟩
      · nth_rw 2 [← mul_zero c] at hγ
        exact hγ.comp 0 (by fun_prop) (fun x hx ↦ by simpa [hc])
      · simp [derivWithin_comp_mul_left, smul_ici_zero_of_lt hc, hγv]
      · rw [eventually_iff_exists_mem] at hγs ⊢
        obtain ⟨t, ht, hts⟩ := hγs
        rw [mem_nhdsGE_iff_exists_Icc_subset] at ht
        obtain ⟨u, hu, hut⟩ := ht
        use Icc 0 (c⁻¹ • u), Icc_mem_nhdsGE ((smul_pos_iff_of_pos_left (inv_pos.mpr hc)).mpr hu)
        intro y ⟨hy1, hy2⟩
        apply hts
        apply hut
        rw [le_inv_smul_iff_of_pos hc] at hy2
        simpa [mul_nonneg_iff_of_pos_left hc, hy1, le_inv_smul_iff_of_pos hc])

lemma mem_derivableCone_iff {s : Set E} (p : E) (hs : Convex ℝ s) (v : E) :
    v ∈ derivableCone p hs ↔ derivableWithinAt s p v := by
  rfl

-- ## Proof that the derivable cone is closed
section ProofOfClosedness

/-- The decreasing indexing sequence that we will use to define the limit function `limitFun`. -/
def decIndexSeq {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) :
    ℕ → ℝ
  | 0 => Classical.choose (hγn 0)
  | n + 1 => min (decIndexSeq hγn n / 2) (Classical.choose (hγn (n + 1)))

lemma indexSeq_mem_ioc {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) (n : ℕ) :
    decIndexSeq hγn n ∈ Ioc (0 : ℝ) (1 / (n + 1)) := match n with
  | 0 => (Classical.choose_spec (hγn 0)).1
  | n + 1 => by
    unfold decIndexSeq
    refine ⟨?_, ?_⟩
    · apply lt_min ?_ (Classical.choose_spec (hγn (n + 1))).1.1
      rw [div_pos_iff_of_pos_right zero_lt_two]
      exact (indexSeq_mem_ioc hγn n).1
    · apply inf_le_of_right_le
      exact (Classical.choose_spec (hγn (n + 1))).1.2

lemma indexSeq_pos {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) (n : ℕ) :
    0 < decIndexSeq hγn n :=
  (indexSeq_mem_ioc hγn n).1

lemma indexSeq_prop {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) (n : ℕ) :
    ∀ j ∈ Ioc 0 (decIndexSeq hγn n), Q n j := match n with
  | 0 => (Classical.choose_spec (hγn 0)).2
  | n + 1 => by
    intro j hj
    exact (Classical.choose_spec (hγn (n + 1))).2  _ ⟨hj.1, hj.2.trans Std.min_le_right⟩

lemma antitone_decIndexSeq {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) :
    Antitone (decIndexSeq hγn) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (min_le_left _ _).trans (half_le_self (indexSeq_mem_ioc hγn n).1.le)

lemma tendsto_decIndexSeq {Q : ℕ → ℝ → Prop}
    (hγn : ∀ (n : ℕ), ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i, Q n j) :
    Tendsto (decIndexSeq hγn) atTop (𝓝 0) := by
  rw [NormedAddCommGroup.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  use n
  intro m hm
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (indexSeq_mem_ioc hγn m).1]
  apply lt_of_le_of_lt (antitone_decIndexSeq hγn hm)
  exact lt_of_le_of_lt (indexSeq_mem_ioc hγn n).2 hn

lemma slope_mem_ball {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) (n : ℕ) :
    ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i,
      slope (γ n) 0 j ∈ ball (v n) (1 / (n + 1)) := by
  have hγn : ball (v n) (1 / (n + 1)) ∈ 𝓝 (v n) := by
    rw [isOpen_ball.mem_nhds_iff]
    exact mem_ball_self one_div_pos_of_nat
  have : Tendsto (slope (γ n) 0) (𝓝[>] 0) (𝓝 (v n)) := by
    rw [← Ici_sdiff_left, ← hasDerivWithinAt_iff_tendsto_slope, ← hγv n]
    exact (hγ n).hasDerivWithinAt
  specialize this hγn
  simp_rw [mem_map, mem_nhdsGT_iff_exists_Ioc_subset] at this
  obtain ⟨i, hi, hiγ⟩ := this
  use min i (1 / (n + 1))
  refine ⟨⟨lt_min hi (one_div_pos_of_nat), (min_le_right _ _)⟩, ?_⟩
  intro j hj
  apply hiγ ⟨hj.1, hj.2.trans Std.min_le_left⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma exists_of_eventually_mem {γ : ℕ → ℝ → E} {s : Set E} (n : ℕ)
    (hs : ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) :
    ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i,
      γ n j ∈ s := by
  simp_rw [eventually_iff_exists_mem, mem_nhdsGE_iff_exists_Icc_subset] at hs
  obtain ⟨v, ⟨i, hi, hiv⟩, hvs⟩ := hs
  use min i (1 / (n + 1))
  refine ⟨⟨lt_min hi (one_div_pos_of_nat), (min_le_right _ _)⟩, ?_⟩
  intro j hj
  exact hvs _ (hiv ⟨hj.1.le, hj.2.trans Std.min_le_left⟩)

lemma exists_slope_and_mem {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E} {n : ℕ}
    (hs : ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) :
    ∃ i ∈ Ioc (0 : ℝ) (1 / (n + 1)), ∀ j ∈ Ioc 0 i,
      slope (γ n) 0 j ∈ ball (v n) (1 / (n + 1)) ∧ γ n j ∈ s := by
  obtain ⟨i1, hi1, hi1γ⟩ := slope_mem_ball hγv hγ n
  obtain ⟨i2, hi2, hi2s⟩ := exists_of_eventually_mem n hs
  use min i1 i2
  refine ⟨⟨lt_min hi1.1 hi2.1, (min_le_right _ _).trans hi2.2⟩ , ?_⟩
  intro j hj
  exact ⟨hi1γ _ ⟨hj.1, hj.2.trans Std.min_le_left⟩, hi2s _ ⟨hj.1, hj.2.trans Std.min_le_right⟩⟩

lemma slope_mem_decIndexSeq {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E} {n : ℕ}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {j : ℝ}
    (hj : j ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) n)) :
    slope (γ n) 0 j ∈ ball (v n) (1 / (n + 1)) :=
  let hγn n := exists_slope_and_mem hγv hγ (hs n)
  (indexSeq_prop hγn n j hj).1

lemma mem_set_decIndexSeq {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E} {n : ℕ}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {j : ℝ}
    (hj : j ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) n)) :
    γ n j ∈ s :=
  let hγn n := exists_slope_and_mem hγv hγ (hs n)
  (indexSeq_prop hγn n j hj).2

open Classical in
/-- This is the limit function of which the derivative at `0` will be the limit of the `v n`.
We use this to show that the derivable cone is closed. -/
def limitFun {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s)
    (p : E) (x : ℝ) : E :=
  letI hγn n := exists_slope_and_mem hγv hγ (hs n)
  if h : ∃ (n : ℕ), x ∈ Ioc (decIndexSeq hγn (n + 1)) (decIndexSeq hγn n) then
        letI n := (Classical.choose h)
        γ n x
      else p

lemma limitFun_of_not_mem_Ioc {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) (p : E) {x : ℝ}
    (hx : x ∉ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)) :
    limitFun hγv hγ hs p x = p := by
  have hγn n := exists_slope_and_mem hγv hγ (hs n)
  apply dite_eq_right
  push Not
  intro n hn
  apply hx
  exact ⟨lt_trans (indexSeq_pos hγn (n + 1)) hn.1,
    le_trans hn.2 (antitone_decIndexSeq hγn n.zero_le)⟩

lemma limitFun_zero {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) (p : E) :
    limitFun hγv hγ hs p 0 = p := by
  apply limitFun_of_not_mem_Ioc
  exact left_notMem_Ioc

/-- For every `x` this is the `n` such that `x` lies in
`Ioc (decIndexSeq hγn (n + 1)) (decIndexSeq hγn n)`. -/
def limitFunPoint {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {x : ℝ}
    (hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)) : ℕ :=
  letI hγn := fun n ↦ exists_slope_and_mem hγv hγ (hs n)
  letI h := existsUnique_between_of_tendsto_atTop_nhds (antitone_decIndexSeq hγn) 0
      (tendsto_decIndexSeq hγn) hx
  Classical.choose h

lemma mem_Ioc_limitFunPoint {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {x : ℝ}
    (hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)) :
    letI hγn := fun n ↦ exists_slope_and_mem hγv hγ (hs n)
    letI n := limitFunPoint hγv hγ hs hx
    x ∈ Ioc (decIndexSeq hγn (n + 1)) (decIndexSeq hγn n) :=
  let hγn n := exists_slope_and_mem hγv hγ (hs n)
  let h := existsUnique_between_of_tendsto_atTop_nhds (antitone_decIndexSeq hγn) 0
      (tendsto_decIndexSeq hγn) hx
  (Classical.choose_spec h).1

lemma eq_limitFunPoint_of_mem_Ioc {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {x : ℝ}
    (hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)) {m : ℕ}
    (hxm : x ∈ Ioc (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) (m + 1))
      (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) m)) :
    m = limitFunPoint hγv hγ hs hx :=
  let hγn := fun n ↦ exists_slope_and_mem hγv hγ (hs n)
  let h := existsUnique_between_of_tendsto_atTop_nhds (antitone_decIndexSeq hγn) 0
      (tendsto_decIndexSeq hγn) hx
  (Classical.choose_spec h).2 m hxm

lemma limitFun_eq_limitFunPoint {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) (p : E) {x : ℝ}
    (hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)) :
    limitFun hγv hγ hs p x = γ (limitFunPoint hγv hγ hs hx) x := by
  have hγn n := exists_slope_and_mem hγv hγ (hs n)
  have h := existsUnique_between_of_tendsto_atTop_nhds (antitone_decIndexSeq hγn) 0
      (tendsto_decIndexSeq hγn) hx
  unfold limitFun
  rw [dite_eq_left h.exists,
    eq_limitFunPoint_of_mem_Ioc hγv hγ hs hx (Classical.choose_spec h.exists)]

lemma limitFun_mem {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {p : E} {s : Set E} (hps : p ∈ s)
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) (x : ℝ) :
    (limitFun hγv hγ hs p) x ∈ s := by
  by_cases hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0)
  · rw [limitFun_eq_limitFunPoint hγv hγ hs p hx]
    apply mem_set_decIndexSeq hγv hγ hs
    exact ⟨hx.1, (mem_Ioc_limitFunPoint hγv hγ hs hx).2⟩
  · rw [limitFun_of_not_mem_Ioc hγv hγ hs p hx]
    exact hps

/-- This shows that the derivative of the limit function `limitFun` is actually the limit of the
`v n`. -/
lemma hasDerivWithinAt_limitFun {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {p : E} {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s)
    (hγp : ∀ (n : ℕ), γ n 0 = p)
    {w : E} (hv : Tendsto v atTop (𝓝 w)) :
    HasDerivWithinAt (limitFun hγv hγ hs p ) w (Ici 0) 0 := by
  have hγn n := exists_slope_and_mem hγv hγ (hs n)
  have hj : ∀ (n : ℕ), ∀ j ∈ Ioc 0 (decIndexSeq hγn n),
    slope (γ n) 0 j ∈ ball (v n) (1 / (↑n + 1)) := fun n j hj ↦ slope_mem_decIndexSeq hγv hγ hs hj
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  simp only [tendsto_nhdsWithin_nhds, gt_iff_lt, mem_Ioi, dist_zero_right, Real.norm_eq_abs, slope,
    sub_zero, limitFun_zero, vsub_eq_sub]
  intro ε hε
  obtain ⟨N1 , hN1⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hv) _ (half_pos hε)
  use decIndexSeq hγn (max N1 N2), (indexSeq_mem_ioc hγn (max N1 N2)).1
  intro x hx0 hxj
  rw [abs_of_pos hx0] at hxj
  have hx : x ∈ Ioc 0 (decIndexSeq (fun n ↦ exists_slope_and_mem hγv hγ (hs n)) 0) :=
    ⟨hx0, hxj.le.trans (antitone_decIndexSeq _ zero_le)⟩
  have hN : max N1 N2 ≤ limitFunPoint hγv hγ hs hx := by
    refine (antitone_decIndexSeq hγn).le_of ?_ hxj.le
    exact mem_Ioc_limitFunPoint hγv hγ hs hx
  apply lt_of_le_of_lt (dist_triangle _ (v (limitFunPoint hγv hγ hs hx)) _)
  rw [limitFun_eq_limitFunPoint hγv hγ hs p hx, ← add_halves ε]
  refine add_lt_add_of_le_of_lt (le_trans ?_ hN1.le) (hN2 _ ((le_max_right _ _).trans hN))
  rw [one_div, ← hγp (limitFunPoint hγv hγ hs hx)]
  specialize hj (limitFunPoint hγv hγ hs hx) x ⟨hx0, (mem_Ioc_limitFunPoint hγv hγ hs hx).2⟩
  simp only [one_div, slope, sub_zero, vsub_eq_sub, mem_ball] at hj
  apply hj.le.trans
  rw [inv_le_inv₀ (cast_add_one_pos (limitFunPoint hγv hγ hs hx)) (cast_add_one_pos N1),
    add_le_add_iff_right 1, cast_le]
  exact (le_max_left _ _).trans hN

lemma differentiableWithinAt_limitFun {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {p : E}
    (hγp : ∀ (n : ℕ), γ n 0 = p)
    {w : E} (hv : Tendsto v atTop (𝓝 w)) :
    DifferentiableWithinAt ℝ (limitFun hγv hγ hs p) (Ici 0) 0 :=
  (hasDerivWithinAt_limitFun hγv hγ hs hγp hv).differentiableWithinAt

lemma derivWithin_limitFun {γ : ℕ → ℝ → E} {v : ℕ → E}
    (hγv : ∀ (n : ℕ), (fderivWithin ℝ (γ n) (Ici 0) 0) 1 = v n)
    (hγ : ∀ n, DifferentiableWithinAt ℝ (γ n) (Ici 0) 0) {s : Set E}
    (hs : ∀ n, ∀ᶠ (x : ℝ) in 𝓝[≥] 0, γ n x ∈ s) {p : E}
    (hγp : ∀ (n : ℕ), γ n 0 = p)
    {w : E} (hv : Tendsto v atTop (𝓝 w)) :
    derivWithin (limitFun hγv hγ hs p) (Ici 0) 0 = w :=
  (hasDerivWithinAt_limitFun hγv hγ hs hγp hv).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The set of derivable vectors within a set `s` at a point `p` is closed if `p ∈ s`. -/
-- **Source**: proof adapted from `https://arxiv.org/pdf/1810.05999`
lemma isClosed_derivable {s : Set E} {p : E} (hp : p ∈ s) :
    IsClosed {v : E | derivableWithinAt s p v} := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro v w h hv
  simp only [derivableWithinAt, mem_ofPred_eq] at h
  choose γ hγ hγp hγv hs using h
  exact ⟨limitFun hγv hγ hs p, differentiableWithinAt_limitFun hγv hγ hs hγp hv,
      limitFun_zero hγv hγ hs p, derivWithin_limitFun hγv hγ hs hγp hv,
      eventually_nhdsWithin_of_forall fun x a ↦ limitFun_mem hγv hγ hp hs x⟩

/-- If `p ∈ s` for a convex set `s` and a point `p`, then the derivable cone to `s` at `p` is
closed. -/
lemma isClosed_derivableCone {s : Set E} {p : E} (hs : Convex ℝ s) (hp : p ∈ s) :
    IsClosed (derivableCone p hs : Set E) :=
  isClosed_derivable hp

end ProofOfClosedness

-- ## Equality of the derivable cone with other cones
section EqualitiesOtherCones

/-- The set of feasible directions to a convex set `s` at a point `p`, i.e. the set of `v` such
that there is an `r > 0` with `p + r • v ∈ s`, forms a convex cone. -/
@[simps]
def feasibleCone {s : Set E} (hs : Convex ℝ s) (p : E) : ConvexCone ℝ E where
  carrier := {v | ∃ (r : ℝ) (_ : r > 0), p + r • v ∈ s}
  smul_mem' c hc v hv := by
    obtain ⟨r, hr, hrs⟩ := hv
    use r / c, div_pos hr hc
    rw [smul_smul, div_mul_cancel₀ r hc.ne.symm]
    exact hrs
  add_mem' v hv w hw := by
    obtain ⟨r, hr, hrs⟩ := hv
    obtain ⟨t, ht, hts⟩ := hw
    use (r * t) / (r + t)
    refine ⟨?_, ?_⟩
    · field_simp
      simp [mul_pos hr ht]
    · rw [smul_add]
      nth_rw 1 [mul_div_assoc, mul_comm r, mul_smul]
      rw [mul_div_right_comm, mul_smul, ← one_smul ℝ p, ← div_self (add_pos hr ht).ne.symm,
        add_div, add_comm (r / (r + t)) (t / (r + t)), add_smul, add_add_add_comm,
        ← smul_add, ← smul_add]
      apply hs hrs hts
      all_goals (field_simp; simp [ht.le, hr.le, add_comm])

/-- The feasible cone to an open set is open. -/
lemma Convex.isOpen_feasibleCone_of_isOpen {s : Set E} {p : E} (hs : Convex ℝ s) (hs' : IsOpen s) :
    IsOpen (feasibleCone hs p : Set E) := by
  rw [isOpen_iff]
  intro y ⟨r, hr, hry⟩
  obtain ⟨ε, hε, hεs⟩ := (isOpen_iff.1 hs') _ hry
  use r⁻¹ * ε, by simp [hε, hr]
  intro x hx
  use r, hr
  apply hεs
  simpa [dist_smul₀, abs_of_pos hr, ← lt_inv_mul_iff₀ hr]

lemma Convex.isOpen_feasibleCone_interior {s : Set E} {p : E} (hs : Convex ℝ s) :
    IsOpen (feasibleCone hs.interior p : Set E) :=
  hs.interior.isOpen_feasibleCone_of_isOpen isOpen_interior

lemma Convex.nonempty_feasibleCone_interior {s : Set E} {p : E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) :
    (feasibleCone hs.interior p : Set E).Nonempty := by
  obtain ⟨x, hx⟩ := hs'
  use x - p, 1, zero_lt_one
  simpa

/-- If `p ∈ s`, then the tangent cone to `s` at `p` agrees with the closure of the feasible cone
to `s` at `p`. -/
lemma Convex.posTangentConeAt_eq_closure {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s) :
    posTangentConeAt s p = (feasibleCone hs p).closure := by
  apply subset_antisymm
  · intro v hv
    obtain ⟨c, d, hd, hdp, hcd⟩ := mem_tangentConeAt_iff_exists_seq.1 hv
    rw [ConvexCone.coe_closure, ← seqClosure_eq_closure]
    rw [eventually_atTop] at hdp
    obtain ⟨N, hN⟩ := hdp
    use fun n ↦ (c (n + N)) • (d (n + N))
    refine ⟨?_, ?_⟩
    · intro n
      by_cases! hcn : ((c (n + N)) : ℝ) = 0
      · use 1
        simp [hcn, NNReal.smul_def, hp]
      use 1 / c (n + N)
      refine ⟨?_, by simp [NNReal.smul_def, smul_smul, inv_mul_cancel₀ hcn, hN]⟩
      rw [gt_iff_lt, one_div_pos]
      exact lt_of_le_of_ne (c (n + N)).coe_nonneg hcn.symm
    · rw [Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ c n • d n)]
      exact hcd
  · rw [ConvexCone.coe_closure, ← seqClosure_eq_closure, feasibleCone_carrier hs p]
    intro v ⟨e, he, hev⟩
    simp only [mem_ofPred_eq] at he
    have he' : ∀ n, ∃ (r : ℝ), 0 < r ∧ p + r • e n ∈ s ∧ ‖r • e n‖ ≤ 1 / (n + 1) := by
      intro n
      obtain ⟨r, hr, hrp⟩ := he n
      by_cases! hen : ‖e n‖ = 0
      · use r
        simp [norm_smul_of_nonneg hr.le, hen, hr, hrp, (cast_add_one_pos n).le]
      use min r ((n + 1) * ‖e n‖)⁻¹
      have h0 : 0 < min r ((↑n + 1) * ‖e n‖)⁻¹ := by
        apply lt_min hr
        rw [inv_pos]
        exact mul_pos (cast_add_one_pos n) (lt_of_le_of_ne (norm_nonneg (e n)) hen.symm)
      refine ⟨h0, ?_, ?_⟩
      · apply hs.add_smul_mem_icc hp hr hrp
        refine ⟨h0.le, min_le_left _ _⟩
      · rw [norm_smul_of_nonneg h0.le (e n), inf_mul₀ (norm_nonneg (e n))]
        apply (min_le_right _ _).trans
        rw [mul_inv_rev, one_div, mul_comm, mul_inv_cancel_left₀ hen]
    choose f hf0 hfs hfe using he'
    have hf0' n : 0 < (f n)⁻¹ := by simp [hf0 n]
    let g n : NNReal := ⟨(f n)⁻¹, (hf0' n).le⟩
    rw [mem_tangentConeAt_iff_exists_seq]
    use g, f • e
    refine ⟨?_, Eventually.of_forall hfs, ?_⟩
    · rw [NormedAddCommGroup.tendsto_atTop]
      intro ε hε
      obtain ⟨N , hN⟩ := exists_nat_one_div_lt hε
      use N
      intro n hnN
      rw [sub_zero, Pi.smul_apply']
      apply lt_of_le_of_lt (hfe n) (lt_of_le_of_lt ?_ hN)
      rw [one_div_le_one_div (cast_add_one_pos n) (cast_add_one_pos N), add_le_add_iff_right 1]
      norm_cast
    · refine (tendsto_congr (f₂ := e) ?_).2 hev
      intro n
      simp [NNReal.smul_def, smul_smul, show g n = (f n)⁻¹ by rfl, inv_mul_cancel₀ (hf0 n).ne.symm]

lemma smul_mem_posTangentCone {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s) (r : ℝ)
    (hr : 0 < r) (v : E) (hv : v ∈ posTangentConeAt s p) : r • v ∈ posTangentConeAt s p := by
  rw [hs.posTangentConeAt_eq_closure hp] at hv ⊢
  exact (feasibleCone hs p).closure.smul_mem hr hv

lemma add_mem_posTangentCone {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s)
    (v : E) (hv : v ∈ posTangentConeAt s p) (w : E) (hw : w ∈ posTangentConeAt s p) :
    v + w ∈ posTangentConeAt s p := by
  rw [hs.posTangentConeAt_eq_closure hp] at hv hw ⊢
  exact (feasibleCone hs p).closure.add_mem hv hw

lemma Convex.derivable_of_smul_mem {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s)
    {v : E} {r : ℝ} (hr : r > 0) (hrv : p + r • v ∈ s) :
    derivableWithinAt s p v := by
  use fun i ↦ p + (i • v)
  refine ⟨by fun_prop, by simp, ?_, ?_⟩
  · rw [derivWithin_const_add_fun, derivWithin_smul_const (differentiableWithinAt_fun_id) v,
      derivWithin_id' 0 (Ici 0) (uniqueDiffWithinAt_Ici 0), one_smul]
  · rw [eventually_iff_exists_mem]
    use Icc 0 r, Icc_mem_nhdsGE hr
    intro y hy
    exact hs.add_smul_mem_icc hp hr hrv hy

lemma Convex.closure_feasibleCone_subset_derivableCone {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : p ∈ s) : ((feasibleCone hs p).closure : Set E) ⊆ derivableCone p hs := by
  apply closure_minimal ?_ (isClosed_derivableCone hs hp)
  intro y hy
  obtain ⟨r, hr, hrs⟩ := hy
  exact hs.derivable_of_smul_mem hp hr hrs

lemma Convex.posTangentConeAt_subset_derivableCone {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : p ∈ s) : posTangentConeAt s p ⊆ derivableCone p hs := by
  rw [hs.posTangentConeAt_eq_closure hp]
  exact closure_feasibleCone_subset_derivableCone hs hp

lemma Convex.derivable_of_mem_posTangentCone {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s)
    {v : E} (hv : v ∈ posTangentConeAt s p) :
    derivableWithinAt s p v :=
  hs.posTangentConeAt_subset_derivableCone hp hv

lemma Convex.derivableCone_subset {s : Set E} (hs : Convex ℝ s) {p : E} :
    (derivableCone p hs : Set E) ⊆ (feasibleCone hs p).closure := by
  intro v hv
  rw [ConvexCone.coe_closure, ← seqClosure_eq_closure]
  obtain ⟨γ, hγ, hγp, hγv, hγs⟩ := hv
  have : HasDerivWithinAt γ v (Ici 0) 0 := hγv ▸ hγ.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at this
  simp_rw [eventually_iff_exists_mem, mem_nhdsGE_iff_exists_Icc_subset] at hγs
  obtain ⟨u, ⟨ε, hε, hεu⟩, hus⟩ := hγs
  obtain ⟨N , hN⟩ := exists_nat_one_div_lt hε
  use fun n ↦ slope γ 0 (N + 1 + n)⁻¹
  refine ⟨?_, ?_⟩
  · intro n
    use (N + 1 + n)⁻¹
    have : 0 < (N : ℝ) + 1 + n := by linarith
    simp only [slope, sub_zero, inv_inv, hγp, vsub_eq_sub, inv_smul_smul₀ this.ne.symm,
      add_sub_cancel, gt_iff_lt, inv_pos, this, exists_const]
    refine hus _ (hεu ⟨inv_nonneg.2 this.le, ?_⟩)
    apply le_trans ?_ hN.le
    rw [one_div, inv_le_inv₀ this (cast_add_one_pos N)]
    exact le_add_of_nonneg_right (cast_nonneg' n)
  · rw [tendsto_iff_seq_tendsto] at this
    apply this
    exact tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- If `p ∈ s`, then the derivable cone to `s` at `p` agrees with the closure of the feasible cone
to `s` at `p`. -/
lemma Convex.derivableCone_eq_closure_feasibleCone {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : p ∈ s) : (derivableCone p hs : Set E) = (feasibleCone hs p).closure :=
  subset_antisymm (derivableCone_subset hs) (closure_feasibleCone_subset_derivableCone hs hp)

/-- If `p ∈ s`, then the derivable cone to `s` at `p` agrees with the tangent cone to `s` at `p`. -/
lemma Convex.derivableCone_eq_posTangentCone {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : p ∈ s) : derivableCone p hs = posTangentConeAt s p :=
  (hs.derivableCone_eq_closure_feasibleCone hp).trans (posTangentConeAt_eq_closure hs hp).symm

lemma Convex.derivableWithinAt_iff_mem_posTangentConeAt {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : p ∈ s) {v : E} : derivableWithinAt s p v ↔ v ∈ posTangentConeAt s p := by
  rw [← hs.derivableCone_eq_posTangentCone hp]
  rfl

lemma Convex.mem_posTangentCone_of_derivable {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ s)
    {v : E} (hv : derivableWithinAt s p v) : v ∈ posTangentConeAt s p :=
  (derivableWithinAt_iff_mem_posTangentConeAt hs hp).mp hv

-- this can definitely be generalised
lemma Convex.derivableWithinAt_of_mem_interior {s : Set E} (hs : Convex ℝ s) {p : E}
    (hp : s ∈ 𝓝 p) {v : E} : derivableWithinAt s p v := by
  rw [hs.derivableWithinAt_iff_mem_posTangentConeAt (mem_of_mem_nhds hp), posTangentConeAt,
    tangentConeAt_of_mem_nhds hp]
  exact mem_univ _

end EqualitiesOtherCones

end DerivableCone

/-! # Inward Pointing vectors in normed spaces -/
section InwardPointing

/-- A vector `v` is inward pointing within a set `s` at a point `p` if it is in the topological
interior of the set of derivable vectors within `s` at `p`. -/
def inwardPointing (s : Set E) (p v : E) : Prop :=
  v ∈ interior {w | derivableWithinAt s p w}

/-- Any inward pointing vector is derivable. -/
lemma inwardPointing.derivableWithinAt {s : Set E} {p v : E} (hv : inwardPointing s p v) :
    derivableWithinAt s p v := by
  apply interior_subset hv

/-- If `s` is a convex set with non-empty interior, then the closure of the feasible cone
to `s` at `p` agrees with the closure of the feasible cone to `interior s` at `p`. -/
lemma closure_feasibleCone_eq_closure_feasibleCone_interior {s : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) {p : E} :
    closure (feasibleCone hs p) =
      closure (feasibleCone hs.interior p : Set E) := by
  apply subset_antisymm
  · refine closure_minimal ?_ isClosed_closure
    intro v ⟨r, hr, hrs⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have : p + r • v ∈ closure (interior s) := by
      rw [hs.closure_interior_eq_closure_of_nonempty_interior hs']
      exact subset_closure hrs
    rw [Metric.mem_closure_iff] at this
    obtain ⟨w, hw, hwv⟩ := this (r * ε) (mul_pos hr hε)
    use r⁻¹ • (w - p)
    constructor
    · use r, hr
      rw [smul_inv_smul₀ hr.ne.symm, add_sub_cancel]
      exact hw
    · rw [← inv_smul_smul₀ hr.ne.symm v, dist_smul₀, Real.norm_of_nonneg (by simp [hr.le]),
        inv_mul_lt_iff₀ hr, dist_sub_eq_dist_add_right, add_comm]
      exact hwv
  · apply closure_mono
    rw [feasibleCone_carrier, feasibleCone_carrier hs p]
    grw [interior_subset]

/-- If `s` is a convex set with non-empty interior, then the interior of the derivable cone to `s`
at `p` agrees with the feasible cone to `interior s` at `p`. -/
lemma Convex.interior_derivableCone_eq_feasibleCone_interior {s : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) {p : E} (hp : p ∈ s) :
    interior (derivableCone p hs) =
      (feasibleCone hs.interior p : Set E)  := by
  rw [hs.derivableCone_eq_closure_feasibleCone hp, ConvexCone.coe_closure,
    closure_feasibleCone_eq_closure_feasibleCone_interior hs hs',
    (feasibleCone hs.interior p).convex.interior_closure_eq_interior_of_nonempty_interior
    (hs.isOpen_feasibleCone_interior.interior_eq.symm ▸ nonempty_feasibleCone_interior hs hs'),
    hs.isOpen_feasibleCone_interior.interior_eq]

/-- If `s` is convex with non-empty interior and `p ∈ s`, then `v` is inward pointing within
`s` at `p` if and only if there is an `r > 0` such that `p + r • v ∈ interior s`. -/
lemma inwardPointing_iff_exist {s : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) {p : E} (hp : p ∈ s) (v : E) :
    inwardPointing s p v ↔ ∃ r > (0 : ℝ), p + r • v ∈ interior s := by
  rw [inwardPointing,
    ← derivableCone_carrier _ hs, hs.interior_derivableCone_eq_feasibleCone_interior hs' hp,
    feasibleCone_carrier (Convex.interior hs) p]
  simp

lemma inwardPointing_of_mem_interior {s : Set E} (hs : Convex ℝ s) {p : E} (hp : p ∈ interior s)
    (v : E) : inwardPointing s p v := by
  rw [inwardPointing_iff_exist hs ⟨p, hp⟩ (interior_subset hp) v]
  by_cases hv : v = 0
  · use 1, zero_lt_one
    simp [hv, hp]
  obtain ⟨δ, hδ, hδs⟩ := isOpen_iff.1 isOpen_interior p hp
  use δ / 2 * ‖v‖⁻¹, mul_pos (half_pos hδ) (inv_pos.2 (norm_pos_iff.mpr hv))
  apply hδs
  simp [mul_smul, norm_smul_of_nonneg (half_pos hδ).le,
    norm_smul_of_nonneg (inv_pos.2 (norm_pos_iff.mpr hv)).le v,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), hδ]

-- **ToDo**: Try to generalise this
lemma norm_pos_of_mem_frontier_of_inwardPointing {s : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) {p : E} (hp : p ∈ s \ (interior s)) {v : E}
    (hv : inwardPointing s p v) :
    ‖v‖ > 0 := by
  contrapose hv
  simp only [gt_iff_lt, norm_pos_iff, ne_eq, not_not] at hv
  simp [hv, inwardPointing_iff_exist hs hs' (mem_of_mem_inter_left hp) 0, hp.2]

end InwardPointing

/-! # Cones in euclidean half space and quadrants -/
section HalfSpacesAndQuadrants

lemma posTangentConeAt_euclideanHalfSpace {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : p.ofLp 0 = 0) : posTangentConeAt {x | 0 ≤ x.ofLp 0} p = {v | 0 ≤ v.ofLp 0} := by
  rw [EuclideanHalfSpace.convex.posTangentConeAt_eq_closure (by exact hp.ge)]
  suffices {v : EuclideanSpace ℝ (Fin n) | ∃ r, 0 < r ∧ 0 ≤ r * v.ofLp 0} =  {v | 0 ≤ v.ofLp 0} by
    simp [this, hp]
  ext v
  exact ⟨fun ⟨r, hr, hv⟩ ↦ (mul_nonneg_iff_right_nonneg_of_pos hr).1 hv,
    fun hv ↦ ⟨1, zero_lt_one, (one_mul (v.ofLp 0)).symm ▸ hv⟩⟩

lemma derivableWithinAt_iff_euclideanHalfSpace {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : p.ofLp 0 = 0) {v : EuclideanSpace ℝ (Fin n)} :
    derivableWithinAt {x | 0 ≤ x.ofLp 0} p v ↔ 0 ≤ v.ofLp 0 := by
  rw [EuclideanHalfSpace.convex.derivableWithinAt_iff_mem_posTangentConeAt hp.ge,
    posTangentConeAt_euclideanHalfSpace hp, mem_ofPred]

lemma interior_posTangentConeAt_euclideanHalfSpace {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : p.ofLp 0 = 0) :
    interior (posTangentConeAt {x | 0 ≤ x.ofLp 0} p) = {v | 0 < v.ofLp 0} := by
  rw [posTangentConeAt_euclideanHalfSpace hp]
  exact interior_halfSpace 2 0 0

lemma posTangentConeAt_euclideanQuadrant {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ i, p.ofLp i = 0) :
    posTangentConeAt {x | ∀ i, 0 ≤ x.ofLp i} p = {v | ∀ i, 0 ≤ v.ofLp i} := by
  rw [EuclideanQuadrant.convex.posTangentConeAt_eq_closure (by exact fun i ↦ (hp i).ge)]
  suffices {v : EuclideanSpace ℝ (Fin n) | ∃ r, 0 < r ∧ ∀ i, 0 ≤ r * v.ofLp i} =
      {v | ∀ i, 0 ≤ v.ofLp i} by
    simp [hp, this]
  ext x
  exact ⟨fun ⟨r, hr, hrx⟩ i ↦ (mul_nonneg_iff_right_nonneg_of_pos hr).1 (hrx i),
    fun hx ↦ ⟨1, zero_lt_one, fun i ↦ (one_mul (x.ofLp i)).symm ▸ (hx i)⟩⟩

lemma derivableWithinAt_iff_euclideanQuadrant {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ i, p.ofLp i = 0) {v : EuclideanSpace ℝ (Fin n)} :
    derivableWithinAt {x | ∀ i, 0 ≤ x.ofLp i} p v ↔ ∀ i, 0 ≤ v.ofLp i := by
  rw [EuclideanQuadrant.convex.derivableWithinAt_iff_mem_posTangentConeAt (fun i ↦ (hp i).ge),
    posTangentConeAt_euclideanQuadrant hp, mem_ofPred]

lemma interior_posTangentConeAt_euclideanQuadrant {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ i, p.ofLp i = 0) :
    interior (posTangentConeAt {x | ∀ i, 0 ≤ x.ofLp i} p) = {v | ∀ i, 0 < v.ofLp i} := by
  rw [posTangentConeAt_euclideanQuadrant hp]
  exact interior_euclideanQuadrant n 2 0

end HalfSpacesAndQuadrants
