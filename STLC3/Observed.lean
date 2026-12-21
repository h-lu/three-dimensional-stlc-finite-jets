/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecordedFamily
public import STLC3.PairCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

def start (s : ℝ) := f.source (f.theta,s)
def price (s : ℝ) := f.basicPrice (f.theta,s) * floorPrice n (f.layer (f.theta,s))
def coeffs (s : ℝ) := multiplier B f.theta (f.layer (f.theta,s))
def priced (s : ℝ) := plan i (f.coeffs s) (f.dur s)
def stop (s : ℝ) := endpoint i X (f.start s) (f.dur s)
def tolerance (s : ℝ) := s ^ f.exponent

lemma start_analytic : AnalyticAt ℝ f.start 0 :=
  f.germ.start.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma start_zero : f.start 0 = 0 := f.germ.start_zero

lemma stop_analytic : AnalyticAt ℝ f.stop 0 :=
  (flow_analytic i X).comp_of_eq (f.dur_analytic.prod f.start_analytic)
    (Prod.ext f.dur_zero f.start_zero)

lemma stop_zero : f.stop 0 = 0 := by
  rw [stop,dur_zero,start_zero]
  exact flow_zero _ _

lemma price_analytic : AnalyticAt ℝ f.price 0 :=
  (f.germ.price.fun_mul (floor_analytic f.germ.layers n)).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl

lemma price_zero : f.price 0 = 0 := by
  simp [price,basicPrice,f.germ.price_zero]

lemma tolerance_limit : Tendsto f.tolerance (𝓝[>] (0:ℝ)) (𝓝 0) := f.germ.time_limit

lemma price_times :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r, f.price s * f.coeffs s r = f.toll s r := by
  filter_upwards [f.germ.line] with s hs r
  have hc : 0 < floorPrice n (f.layer (f.theta,s)) := hs.1.1.floor_pos _
  dsimp only [price,coeffs,multiplier,toll,actual,factors]
  field_simp

/-- Both minimizers with the same base price and plane argument. -/
structure Observation (P : Depot X) (Q : Depot Y) (b : ℝ≥0) (c s : ℝ) where
  x : Plane
  weight : ℝ
  other : State × ℝ
  multipliers : Times n
  durations : Times n
  pos : 0 < f.price s
  near : ‖x‖ < f.tolerance s
  lower : ∀ r, 1 ≤ f.coeffs s r
  upper : ∀ r, 1 ≤ multipliers r
  forward : SmallCost F (P.assign i (f.coeffs s) lower) b x (f.price s) c (f.tolerance s)
    (f.start s,weight) (f.priced s)
  backward : SmallCost F.flip (Q.assign i multipliers upper) b x (f.price s) c (f.tolerance s)
    other (plan i multipliers durations)
  derivative : HasFDerivAt ((P.assign i (f.coeffs s) lower).value F b (f.price s)) (f.L s) x
  gap : (P.assign i (f.coeffs s) lower).value F b (f.price s) x +
    (Q.assign i multipliers upper).value F.flip b (f.price s) x < f.tolerance s * f.price s
  deficit : Depot.Deficit F X f.letter (f.coeffs s) (f.price s) (f.tolerance s)
    (F.point x ((P.assign i (f.coeffs s) lower).value F b (f.price s) x)) (f.L s)

variable {f}
lemma Realizes.observe (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Nonempty (f.Observation P Q b c s) := by
  filter_upwards [(vertical f.theta).eventually h,self_mem_nhdsWithin] with s hs hp
  obtain ⟨hl,x,w,σ,⟨r,t⟩,hx,ha,hq,hg,hd,hv⟩ := hs hp
  have hr : ∀ k, 1 ≤ f.coeffs s k := ha.1
  have hu : ∀ k, 1 ≤ σ k := hq.1
  refine ⟨⟨x,w,r,σ,t,hl,hx,hr,hu,(Depot.paid_iff hr).mp ha,(Depot.paid_iff hu).mp hq,
    (Depot.gradient_iff hr).mp hg,?_,?_⟩⟩
  · rw [← P.bid_eq F b i hr,← Q.bid_eq F.flip b i hu]
    exact hd
  rw [← P.bid_eq F b i hr]
  exact hv

lemma Realizes.source (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ w, (f.start s,w) ∈ P.S := by
  filter_upwards [h.observe] with s hs
  obtain ⟨o⟩ := hs
  exact ⟨o.weight,o.forward.optimal.source⟩

end Hierarchy.Family
end STLC3
