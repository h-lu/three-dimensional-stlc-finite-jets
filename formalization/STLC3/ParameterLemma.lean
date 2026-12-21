/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonExpansion
public import STLC3.SliceDerivative

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Radius

def coefficient (A : E × ℝ → ℝ) (n : ℕ) (x : E) :=
  iteratedDeriv n (fun s => A (x,s)) 0 / (n.factorial:ℝ)

variable {f A : E × ℝ → ℝ} {x : E} {d m : ℕ}

lemma Extends.coeff (h : Extends f d m A x) (n : ℕ) :
    AnalyticAt ℝ (coefficient A n) x := by
  let S := {z | AnalyticAt ℝ A z}
  have hs : AnalyticOnNhd ℝ A S := fun _ hz => hz
  have ht := hs.iteratedFDeriv n (x,0) h.1
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × ℝ) ℝ
    (fun _ => (0,1))
  have hu : AnalyticAt ℝ (fun y => (y,(0:ℝ))) x := analyticAt_id.prod (analyticAt_const (v := (0:ℝ)) (x := x))
  have hv := (L.analyticAt _).comp (ht.comp_of_eq hu rfl)
  apply (hv.fun_div (analyticAt_const (v := (n.factorial:ℝ))) (by positivity)).congr
  filter_upwards [hu.continuousAt.eventually h.1.eventually_analyticAt] with y hy
  unfold coefficient
  rw [iteratedDeriv_eq_iteratedFDeriv,AnalyticGerm.slice_iterated hy]
  rfl

lemma Extends.series (h : Extends f d m A x) :
    HasFPowerSeriesAt (fun t => A (x,t))
      (FormalMultilinearSeries.ofScalars ℝ (fun n => coefficient A n x)) 0 :=
  (show AnalyticAt ℝ (fun t => A (x,t)) 0 from
    h.1.comp (analyticAt_const.prod analyticAt_id)).hasFPowerSeriesAt

variable {ι : Type*} [Fintype ι] {F₀ : ι → E × ℝ → ℝ}

/-- A common analytic parameter neighbourhood for all orders of the
expansions of a finite list, inside any prescribed open set. -/
theorem parameters [FiniteDimensional ℝ E] (hf : ∀ i, Func (F₀ i)) {U : Set E}
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (p : E) (r : ℝ), 0 < r ∧ ball p r ⊆ U ∧
      ∃ d : ℕ, 0 < d ∧ ∃ (m : ℕ) (A : ι → E × ℝ → ℝ),
        ∀ x ∈ ball p r, ∀ i, Extends (F₀ i) d m (A i) x := by
  let := FiniteDimensional.completeSpace ℝ E
  have hh : ∃ᶠ x in residual E, x ∈ U := Param.open_large ho hn
  obtain ⟨u,hu,hu'⟩ := Sturm.ultra hh
  obtain ⟨d,hd,m,A,he⟩ := extend_list (OpenParam.regular hu) hf
  obtain ⟨p,hp,hp'⟩ := (hu'.and (eventually_bind.mp he)).exists
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (ho.mem_nhds hp)).and hp')
  exact ⟨p,r,hr,fun x hx => (hr' x hx).1,d,hd,m,A,fun x hx => (hr' x hx).2⟩

theorem interval {F₀ : ι → ℝ × ℝ → ℝ} (hf : ∀ i, Func (F₀ i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ d : ℕ, 0 < d ∧ ∃ (m : ℕ) (A : ι → ℝ × ℝ → ℝ),
      ∀ x ∈ Ioo 0 r, ∀ i, Extends (F₀ i) d m (A i) x := by
  obtain ⟨d,hd,m,A,he⟩ := extend_list regular hf
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨r,hr,d,hd,m,A,fun _ hx => hr' hx⟩

end Radius
end Tame
end STLC3
