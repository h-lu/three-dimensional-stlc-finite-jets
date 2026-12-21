/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceVariation

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Module Param

variable {B D n m : ℕ} {X : System m} {F : Frame} {i : Fin n → Label m}
    {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℝ} {Q : Set State}
    (f : Family B D F i X Q K)

def Lower (j : ι ↪ Fin n) (r : Fin n) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∃ G : Submodule ℝ (Vary ι), Fintype.card ι ≤ finrank ℝ G + (D+8) ∧
      ∀ v, Active (f.times (f.theta,s)) v →
        F.horizontalDeriv (endpoint i X (f.source (f.theta,s))) (f.times (f.theta,s)) v = 0 →
        c * f.scale (f.theta,s) r / longest j (f.times (f.theta,s)) *
          ‖G.starProjection (Times.select j v)‖^2 ≤
          F.H (f.normal (f.theta,s)) (endpoint i X (f.source (f.theta,s)))
            (f.times (f.theta,s)) v v

theorem lower_bound (j : ι ↪ Fin n) (r : Fin n) (hj : ∀ k, f.Live (j k))
    (he : ∀ z k, f.scale z (j k) = f.scale z r) : f.Lower j r := by
  let R := fun z : ℝ × Vary ι => (f.vary j z.2,z.1)
  let u := fun z => (f.basicPrice z,f.layer z)
  have hp := f.analytic_vary j
  have ha : AnalyticAt ℝ R 0 := (hp.comp (f := Prod.snd)
    (x := (0 : ℝ × Vary ι)) (analytic_snd _)).prod (analytic_fst _)
  have h₀ : R 0 = (f.theta,0) := by simp [R]
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.scale (f.theta,s) r ∧
      Isolated B j (f.vary j) (u (R (s,0))) (f.scale (f.theta,s) r) ∧
      ∀ᶠ y in 𝓝 (0:Vary ι), Critical F i X (u (R (s,y))).1
        (prices B (f.vary j y) (u (R (s,y))).2)
        (f.source (R (s,y))) (f.normal (R (s,y))) (f.times (R (s,y))) := by
    filter_upwards [(vertical f.theta).eventually f.local_conditions.eventually_nhds,
      (vertical f.theta).eventually f.scale_pos,f.germ.line,self_mem_nhdsWithin]
      with s hs hpos hl hst
    refine ⟨hpos hst r,?_,?_⟩
    · rw [show R (s,0) = (f.theta,s) by simp [R]]
      exact f.isolated j hl.1 (he _)
    have hR : Tendsto (fun y => R (s,y)) (𝓝 0) (𝓝 (f.theta,s)) := by
      have ht := hp.continuousAt.tendsto
      rw [vary_zero] at ht
      exact ht.prodMk_nhds tendsto_const_nhds
    filter_upwards [hR.eventually hs] with y hy
    exact (hy hst).2.2.2.2.2.critical
  have hd (k : ι) : ∃ a, PowerUnit (a+1) (fun s y => f.times (R (s,y)) (j k)) :=
    PositiveOrder.pull (hj k) (r := fun z => f.vary j z.2)
      (hp.comp (f := Prod.snd) (x := (0 : ℝ × Vary ι)) (analytic_snd _)) (by simp)
  have hb := flex_lower (j := j) (r := fun s => f.scale (f.theta,s) r)
    (B := B) (u := fun s y => u (R (s,y))) (t := fun s y => f.times (R (s,y)))
    (q := fun s y => f.source (R (s,y))) (g := fun s y => f.normal (R (s,y))) hp ht
    ((f.germ.price.prod f.germ.layers).comp_of_eq ha h₀)
    (f.germ.start.comp_of_eq ha h₀) (f.germ.normal.comp_of_eq ha h₀)
    (f.germ.duration.comp_of_eq ha h₀) hd
  simpa only [Lower,R,vary_zero] using hb

/-- D is the full alphabet size. This loss is independent of the
number of switches, including all child lists. -/
theorem Node.lower {a : ℕ} {I : List (Label m)} {f : Family B D F i X Q K}
    (h : f.Node a I) (g : Fin B) (x : Fin (Positions.band B f.depth.val))
    (j : ι ↪ Fin n) (hj : ∀ k, f.Live (j k)) (hg : ∀ k, ∃ y, j k = h.slot g y) :
    f.Lower j (h.slot g x) := by
  refine f.lower_bound j _ hj fun z k => ?_
  obtain ⟨y,hy⟩ := hg k
  rw [hy,h.uniform g y x z]

end Hierarchy.Family
end STLC3
