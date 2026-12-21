/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphPoint

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {s : Set A} {a : A} {x : A → ℝ} {y v : ℝ} {f : A × ℝ → ℝ}

lemma shifted_dy (hf : AnalyticAt ℝ f (a,y)) :
    deriv (fun t => f (a,y+t)) =ᶠ[𝓝 (0:ℝ)] fun t => dy f (a,y+t) := by
  have ht : Tendsto (fun t => (a,y+t)) (𝓝 (0:ℝ)) (𝓝 (a,y)) := by
    simpa using (show ContinuousAt (fun t => (a,y+t)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually hf.eventually_analyticAt] with t h
  have hd := (dy_spec h).comp t ((hasDerivAt_id' t).const_add y)
  simpa [Function.comp_def] using hd.deriv

lemma reduce_order {n : ℕ} (hf : AnalyticAt ℝ f (a,y))
    (hv : v ≠ 0) (h : Leading (n+1) (fun t => f (a,y+t)) v) :
    AnalyticAt ℝ (dy^[n] f) (a,y) ∧ dy^[n] f (a,y) = 0 ∧ dy (dy^[n] f) (a,y) ≠ 0 := by
  induction n generalizing v f with
  | zero =>
    refine ⟨hf,by simpa using h.at_zero one_pos,?_⟩
    obtain ⟨g,_,hg,he⟩ := h.deriv.congr (shifted_dy hf)
    simpa [hg] using (he.self_of_nhds.trans (by simp [hg]) : dy f (a,y+0) = v).trans_ne hv
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (analytic_dy hf) ((smul_ne_zero (by positivity) hv))
      (h.deriv.congr (shifted_dy hf))

lemma reduce (hf : AnalyticAt ℝ f (a,y)) (hz : f (a,y) = 0)
    (hn : ¬∀ᶠ t in 𝓝 y, f (a,t) = 0) :
    ∃ n, AnalyticAt ℝ (dy^[n] f) (a,y) ∧ dy^[n] f (a,y) = 0 ∧ dy (dy^[n] f) (a,y) ≠ 0 := by
  have ht : AnalyticAt ℝ (fun t => (a,y+t)) 0 :=
    analyticAt_const.prod (analyticAt_const.fun_add analyticAt_id)
  have hg : AnalyticAt ℝ (fun t => f (a,y+t)) 0 := hf.comp_of_eq ht (by simp)
  have hh : ¬∀ᶠ t in 𝓝 (0:ℝ), f (a,y+t) = 0 := by
    intro he
    have h₀ : Tendsto (fun t => t-y) (𝓝 y) (𝓝 (0:ℝ)) := by
      simpa using (show ContinuousAt (fun t => t-y) y by fun_prop).tendsto
    exact hn (by simpa using h₀.eventually he)
  obtain ⟨n,v,hv,hv'⟩ := Leading.exists_of_nonzero hg hh
  have hn' := hv'.positive hv (by simpa using hz)
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn').elim
  | succ n => exact ⟨n,reduce_order hf hv hv'⟩

/-- Select a graph through a nonmeagre set of the chosen real roots
of nonzero analytic fibre germs. The roots may be multiple. -/
theorem center [CompleteSpace A] [SecondCountableTopology A] (hs : Large s)
    (h : ∀ p ∈ s, AnalyticAt ℝ f (p,x p) ∧ f (p,x p) = 0 ∧
      ¬∀ᶠ y in 𝓝 (x p), f (p,y) = 0) :
    ∃ (u : Set A) (c : A → ℝ), u ⊆ s ∧ Large u ∧
      ∀ p ∈ u, AnalyticAt ℝ c p ∧ c p = x p := by
  obtain ⟨n,hn⟩ := hs.choose (R := fun p n => AnalyticAt ℝ (dy^[n] f) (p,x p) ∧
    dy^[n] f (p,x p) = 0 ∧ dy (dy^[n] f) (p,x p) ≠ 0)
    (fun p hp => reduce (h p hp).1 (h p hp).2.1 (h p hp).2.2)
  obtain ⟨a,ha⟩ := hn.graph x
  obtain ⟨c,hc,_,he⟩ := simple ha.mem.2.1 ha.mem.2.2.1 ha.mem.2.2.2
  have hr := ha.retain (he.and ((continuousAt_fst (p := (a,x a))).tendsto.eventually
    hc.eventually_analyticAt))
  refine ⟨_,c,?_,hr,fun _ hp => ⟨hp.2.2,hp.2.1 hp.1.2.2.1⟩⟩
  exact fun _ hp => hp.1.1

end Param
end STLC3
