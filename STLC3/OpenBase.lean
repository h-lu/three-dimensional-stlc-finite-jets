/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LaurentOrder
public import STLC3.LargeSet

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.OpenParam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Ultrafilter E}

/-- Keep open neighbourhoods of large sets for a generic ultrafilter. -/
def around (u : Ultrafilter E) := (u : Filter E).bind (𝓝 ·)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma le (u : Ultrafilter E) : (u : Filter E) ≤ around u :=
  fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds

lemma sign (hu : (u : Filter E) ≤ residual E) {f : E → ℝ}
    (hf : ∀ᶠ x in u, AnalyticAt ℝ f x) :
    (∀ᶠ x in around u, f x = 0) ∨ (∀ᶠ x in around u, f x < 0) ∨
      (∀ᶠ x in around u, 0 < f x) := by
  rcases (Base.total u).sign (f := f) trivial with h|h|h
  · let := FiniteDimensional.completeSpace ℝ E
    let Z := {x | f x = 0}
    have hd : (frontier (closure Z))ᶜ ∈ residual E := by
      exact mem_residual.mpr ⟨_,Subset.rfl,isClosed_frontier.isOpen_compl.isGδ,
        interior_eq_empty_iff_dense_compl.mp (interior_frontier isClosed_closure)⟩
    left
    rw [around,eventually_bind]
    filter_upwards [h,hf,hu hd] with x hx hx' hh
    have hm : x ∈ interior (closure Z) :=
      Classical.byContradiction fun hn => hh ⟨subset_closure (subset_closure (show x ∈ Z from hx)),hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hm,hx'.eventually_analyticAt] with y hy hy'
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      (hy'.continuousAt.eventually_ne hn)).exists
    exact hz' hz
  · right; left
    rw [around,eventually_bind]
    exact (h.and hf).mono fun _ hx => hx.2.continuousAt.eventually (gt_mem_nhds hx.1)
  right; right
  rw [around,eventually_bind]
  exact (h.and hf).mono fun _ hx => hx.2.continuousAt.eventually (lt_mem_nhds hx.1)

def generic (hu : (u : Filter E) ≤ residual E) : Base (around u) where
  proper := neBot_of_le (le u)
  known f := ∀ᶠ x in u, AnalyticAt ℝ f x
  congr := by
    intro f g hf he
    exact (hf.and (eventually_bind.mp he)).mono fun _ hx => hx.1.congr hx.2
  const _ := Eventually.of_forall fun _ => analyticAt_const
  add hf hg := (hf.and hg).mono fun _ hx => hx.1.fun_add hx.2
  mul hf hg := (hf.and hg).mono fun _ hx => hx.1.fun_mul hx.2
  inv := by
    intro f hf
    rcases sign hu hf with h|h|h
    · filter_upwards [eventually_bind.mp h] with x hx
      apply (analyticAt_const (v := (0:ℝ))).congr
      filter_upwards [hx] with y hy
      simp [hy]
    · exact (hf.and (h.filter_mono (le u))).mono fun _ hx => hx.1.fun_inv hx.2.ne
    exact (hf.and (h.filter_mono (le u))).mono fun _ hx => hx.1.fun_inv hx.2.ne'
  root := by
    intro f d _ hf hp
    exact (hf.and (hp.filter_mono (le u))).mono fun _ hx =>
      (real_power_analytic hx.2 _).comp hx.1
  analytic := by
    intro ι _ p c F hp ht hf
    filter_upwards [eventually_all.mpr hp,
      (ht.eventually hf.eventually_analyticAt).filter_mono (le u)] with x hx hx'
    exact hx'.comp (AnalyticAt.pi (f := fun i z => p z i) hx)
  sign := sign hu

end Tame.OpenParam
end STLC3
