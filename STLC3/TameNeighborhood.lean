/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopVariation
public import STLC3.PowerCorner

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E W Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Restrict an analytic map to a compact neighborhood with a
finite description, and extend the restriction by zero. -/
lemma near_compact {K : Set E} (hk : IsCompact K) {f : E → W}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ∃ g, Func g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  classical
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  have h (x : K) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.closedBall (e x) r,
      AnalyticAt ℝ f (e.symm y) := by
    have h := (e.symm.continuous.tendsto (e x))
    rw [e.symm_apply_apply] at h
    exact nhds_basis_closedBall.mem_iff.mp (h.eventually (hf x x.property).eventually_analyticAt)
  choose r hr he using h
  let U := fun x : K => e ⁻¹' Metric.ball (e x) (r x)
  have ho (x : K) : IsOpen (U x) := isOpen_ball.preimage e.continuous
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover U ho (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let B := fun x : K => e ⁻¹' Metric.closedBall (e x) (r x)
  let C := ⋃ x : I, B x
  have hc : IsCompact C := isCompact_iUnion fun x =>
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hC : Rel (· ∈ C) :=
    (Rel.some (ι := I) fun x => (Rel.closedBall (e x.val) (r x)).comp
      (Func.linear e.toContinuousLinearMap)).congr (fun _ => by rw [mem_iUnion]; rfl)
  have ha : ∀ x ∈ C, AnalyticAt ℝ f x := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    simpa using he y (e x) hy
  refine ⟨_,Func.compact hc hC ha,?_⟩
  intro x hx
  obtain ⟨y,hy,hu⟩ := mem_iUnion₂.mp (hI hx)
  filter_upwards [(ho y).mem_nhds hu] with z hz
  exact (ite_eq_left (show z ∈ C from mem_iUnion.mpr
    ⟨⟨y,hy⟩,ball_subset_closedBall hz⟩)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma tube [TopologicalSpace Y] {K : Set E} (hk : IsCompact K) {b : Y} {P : Y × E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 (b,x), P p) :
    ∀ᶠ y in 𝓝 b, ∀ x ∈ K, P (y,x) := by
  have hs : {b} ×ˢ K ⊆ interior {p | P p} := by
    rintro ⟨y,x⟩ ⟨(rfl : y = b),hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,hu,_,hb,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  filter_upwards [hu.mem_nhds (hb (mem_singleton b))] with y hy x hx
  exact interior_subset (he ⟨hy,hv hx⟩)

end Tame
end STLC3
