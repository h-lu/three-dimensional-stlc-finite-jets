/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
variable {m n : ℕ} (i : Fin n → Label m) (X : System m) (j : Fin n)


lemma initial_rate :
    ∀ᶠ x in 𝓝 (0:State), HasDerivAt (fun s : ℝ => flow i X (s • unit j,x))
      (X.vertex (i j) x) 0 := by
  have ht : Tendsto (fun x : State => ((0:Times n),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (time_deriv i X j),flow_id i X,
    push_id i X (X.vertex (i j))] with x hd he hp
  change flow i X (0,x) = x at he
  simpa only [column,tailTime,last_zero,zero_add,he,hp] using hd

/-- Advance the starting state and subtract the same time from the
first available slot. The suffix map is unchanged to first order. -/
lemma cancel_suffix :
    ∀ᶠ z in 𝓝 (0:Times n × State), (∀ k, k < j → z.1 k = 0) →
      fderiv ℝ (flow i X) z (-unit j,X.vertex (i j) z.2) = 0 := by
  have ht : Tendsto (fun z : Times n × State => ((0:Times n),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (divided_flow i X j).eventually_nhds,
    (flow_analytic i X).eventually_analyticAt,
    continuousAt_snd.tendsto.eventually (flow_id i X),
    continuousAt_snd.tendsto.eventually (initial_rate i X j)] with z hh ha he hd hz
  have hg : HasDerivAt (fun s : ℝ => (z.1-s • unit j,flow i X (s • unit j,z.2)))
      (-unit j,X.vertex (i j) z.2) 0 := by
    refine HasDerivAt.prodMk ?_ hd
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (unit j)).const_sub z.1
  change flow i X (0,z.2) = z.2 at he
  have hx := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp [he])
  apply hx.unique
  apply (hasDerivAt_const 0 (flow i X z)).congr_of_eventuallyEq
  have hu : Tendsto (fun s : ℝ => (s • unit j,z.1-s • unit j,z.2))
      (𝓝 0) (𝓝 ((0:Times n),z)) := by
    have hi := (show ContinuousAt (fun s : ℝ => (s • unit j,z.1-s • unit j,z.2)) 0 by
      fun_prop).tendsto
    simpa using hi
  filter_upwards [hu.eventually hh] with s hs
  have hdiv : Divided j (s • unit j) (z.1-s • unit j) := by
    exact ⟨fun k hk => by simp [unit_apply,hk.ne'],fun k hk => by simp [hz k hk,unit_apply,hk.ne]⟩
  simpa only [add_sub_cancel,Function.comp_apply,flow] using hs hdiv

end Times
end STLC3
