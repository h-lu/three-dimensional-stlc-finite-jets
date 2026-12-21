/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
variable {n m : ℕ} {i : Fin n → Label m} {X : System m} {a : State}
    {u v t ρ : Times n} {j : Fin n}


/-- The cutting slot may contribute to both halves. -/
def Divided (j : Fin n) (u v : Times n) : Prop :=
  (∀ k, j < k → u k = 0) ∧ ∀ k, k < j → v k = 0

lemma Divided.left (h : Divided j u v) : last (j.val+1) u = 0 := by
  ext k
  by_cases hk : j < k
  · simp [last,h.1 k hk]
  simp [last,show ¬ j.val + 1 ≤ k.val from hk]

lemma Divided.right (h : Divided j u v) : first j.val v = 0 := by
  ext k
  by_cases hk : k < j
  · simp [first,h.2 k hk]
  simp [first,show ¬ k.val < j.val from hk]

lemma Divided.fst (h : Divided j u v) : first j.val (u+v) = first j.val u := by
  ext k
  by_cases hk : k < j
  · simp [first,h.2 k hk]
  simp [first,show ¬ k.val < j.val from hk]

lemma Divided.snd (h : Divided j u v) : last (j.val+1) (u+v) = last (j.val+1) v := by
  ext k
  by_cases hk : j < k
  · simp [last,h.1 k hk]
  simp [last,show ¬ j.val + 1 ≤ k.val from hk]

lemma flow_limit (i : Fin n → Label m) (X : System m) :
    Tendsto (flow i X) (𝓝 0) (𝓝 0) := by
  simpa only [flow_zero] using (flow_analytic i X).continuousAt.tendsto

/-- A signed flow identity near the zero times, also valid for perturbations
which preserve the support restrictions on each side. -/
theorem divided_flow (i : Fin n → Label m) (X : System m) (j : Fin n) :
    ∀ᶠ z in 𝓝 (0 : Times n × Times n × State), Divided j z.1 z.2.1 →
      endpoint i X (endpoint i X z.2.2 z.1) z.2.1 = endpoint i X z.2.2 (z.1+z.2.1) := by
  let l := 𝓝 (0 : Times n × Times n × State)
  have hu : Tendsto (fun z => z.1) l (𝓝 (0:Times n)) := continuousAt_fst
  have hv : Tendsto (fun z => z.2.1) l (𝓝 (0:Times n)) :=
    continuousAt_fst.comp continuousAt_snd
  have ha : Tendsto (fun z => z.2.2) l (𝓝 (0:State)) :=
    continuousAt_snd.comp continuousAt_snd
  have ht := hu.add hv
  rw [zero_add] at ht
  have hw := hu.prodMk_nhds ha
  have hq := (flow_limit i X).comp hw
  have hc := (cut_analytic i X j).continuousAt.tendsto
  rw [cut_zero] at hc
  have hh := (head_analytic i X j).continuousAt.tendsto
  rw [head_zero] at hh
  have huj := (tendsto_pi_nhds.mp hu j)
  have hvj := (tendsto_pi_nhds.mp hv j)
  have he := (huj.prodMk_nhds (hvj.prodMk_nhds (hh.comp hw))).eventually
    (X.evolve_add (corner_cube (i j)))
  filter_upwards [he, hw.eventually (split_at i X j), (hc.comp hw).eventually (flow_id i X),
    hq.eventually (flow_id i X), (hv.prodMk_nhds hq).eventually (split_at i X j),
    (ht.prodMk_nhds ha).eventually (split_at i X j)] with z he hu' hc' hq' hv' ht' h
  simp only [flow,Function.comp_apply,headState,cutState,Pi.add_apply,h.left,h.right,
    h.fst,h.snd] at he hu' hc' hq' hv' ht'
  rw [hc'] at hu'
  rw [hq',hu'] at hv'
  rw [he] at ht'
  rw [hu',hv',ht']

lemma slice_of_endpoint (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : endpoint i X (endpoint i X a u) v = endpoint i X a (u+v)) (ρ : Times n) :
    (plan i ρ (u+v)).Slice X a (plan i ρ u) (plan i ρ v) := by
  exact ⟨positive.mpr hu, positive.mpr hv,by rw [layout,layout],by rw [layout,layout],
    by simp [plan],by simp [time,Finset.sum_add_distrib],
    by simp [cost,mul_add,Finset.sum_add_distrib],by simpa only [finish]⟩

end Times
end STLC3
