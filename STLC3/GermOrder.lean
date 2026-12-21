/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootInterpolation

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : A} {f : Point A → ℝ} {u : A → ℝ → ℝ} {s : Set A}

lemma analytic_iterate_dy {g : A × ℝ → ℝ} {z : A × ℝ}
    (h : AnalyticAt ℝ g z) (n : ℕ) : AnalyticAt ℝ (dy^[n] g) z := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analytic_dy ih

/-- Even for a multiple root, some derivative in y vanishes on the
chosen arc and has nonzero next derivative as a germ on the arc. -/
theorem along_reduce [CompleteSpace A] (hf : AnalyticAt ℝ f ((a,0),u a 0))
    (hu : AnalyticAt ℝ (u a) 0) (hz : ∀ᶠ t in 𝓝 (0:ℝ), f ((a,t),u a t) = 0)
    (hn : ∃ᶠ t in 𝓝 (0:ℝ), ¬∀ᶠ y in 𝓝 (u a t), f ((a,t),y) = 0) :
    ∃ n k, RootData k (dy^[n] f) u a := by
  let L := fun t => ((a,t),u a t)
  have hl : AnalyticAt ℝ L 0 := (analyticAt_const.prod analyticAt_id).prod hu
  let Z := fun n : ℕ => ∀ᶠ t in 𝓝 (0:ℝ), dy^[n] f (L t) = 0
  suffices ∃ n, Z n ∧ ¬ Z (n+1) by
    obtain ⟨n,hn,hn'⟩ := this
    have ha := analytic_iterate_dy hf n
    have hx : AnalyticAt ℝ (fun t => dy (dy^[n] f) (L t)) 0 :=
      (analytic_dy ha).comp_of_eq hl rfl
    have hy : ¬∀ᶠ t in 𝓝 (0:ℝ), dy (dy^[n] f) (L t) = 0 := by
      simpa only [Z,Function.iterate_succ_apply'] using hn'
    obtain ⟨k,v,hv,he⟩ := Leading.exists_of_nonzero hx hy
    exact ⟨n,k,hu,ha,hn,v,hv,he⟩
  by_contra! h
  have hall (n : ℕ) : Z n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact h n ih
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hl.eventually_analyticAt.and (hl.continuousAt.tendsto.eventually hf.eventually_analyticAt))
  have he (n : ℕ) (t : ℝ) (ht : t ∈ ball 0 r) : dy^[n] f (L t) = 0 := by
    have hc : AnalyticOnNhd ℝ (fun t => dy^[n] f (L t)) (ball (0:ℝ) r) :=
      fun t ht => (analytic_iterate_dy (hr' t ht).2 n).comp (hr' t ht).1
    exact hc.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected (mem_ball_self hr)
        (hall n) ht
  obtain ⟨t,ht,hb⟩ := (hn.and_eventually (eventually_mem_set.mpr (ball_mem_nhds _ hr))).exists
  obtain ⟨n,_,_,hne⟩ := reduce (f := f) (a := (a,t)) (y := u a t) (hr' t hb).2 (he 0 t hb) ht
  exact hne (by simpa only [L,Function.iterate_succ_apply'] using he (n+1) t hb)

theorem interpolate [CompleteSpace A] [SecondCountableTopology A]
    (hs : Large s) (h : ∀ p ∈ s, AnalyticAt ℝ f ((p,0),u p 0) ∧ AnalyticAt ℝ (u p) 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), f ((p,t),u p t) = 0) ∧
      ∃ᶠ t in 𝓝 (0:ℝ), ¬∀ᶠ y in 𝓝 (u p t), f ((p,t),y) = 0) :
    Interpolates s u := by
  obtain ⟨⟨n,k⟩,hl⟩ := hs.choose (R := fun p (nk : ℕ × ℕ) => RootData nk.2 (dy^[nk.1] f) u p)
    (fun p hp => by
      obtain ⟨i,j,he⟩ := along_reduce (h p hp).1 (h p hp).2.1 (h p hp).2.2.1 (h p hp).2.2.2
      exact ⟨(i,j),he⟩)
  exact (root_interpolate (k := k) (f := dy^[n] f) hl (fun _ hp => hp.2)).mono
    (fun _ hp => hp.1)

end Param
end STLC3
