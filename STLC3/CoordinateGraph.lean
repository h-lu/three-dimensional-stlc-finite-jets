/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateFollow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

namespace Chart

def graph (B H : ℝ → ℝ) (t : ℝ) := G.I (t,B t,height H t)

variable (hb : Lane B) (hz : Position.Actual G.k G.C G.M B H)

include hz in
lemma height_bound : ∀ᶠ t in 𝓝[>] (0:ℝ), |height H t| ≤ G.C*t := by
  filter_upwards [hz.solves,G.strip.valid,self_mem_nhdsWithin] with t h hr ht
  rw [height,abs_mul,abs_of_pos (show 0 < t from ht),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.1.trans hr.strip.le) (le_of_lt ht)

include hb hz in
lemma graph_pointed : Pointed (G.graph B H) := by
  refine ⟨G.definable one ((one.tuple_scalar identity).prod ((one.tuple_scalar hb.known).prod
    (one.tuple_scalar (one.mul identity hz.finite.known)))),Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [G.small ε hε,hb.inside,G.height_bound hz] with t ht hv hw
  rw [dist_zero_right]
  exact ht _ hv _ hw

include hb hz in
lemma graph_rates : ∀ᶠ t in 𝓝[>] (0:ℝ),
    Rates X i j G.Y G.I G.k G.ρ t (B t) (height H t) := by
  filter_upwards [G.rates,hb.inside,G.height_bound hz] with t ht hv hw
  exact ht _ hv _ hw

include hb hz in
theorem graph_supply : ∃ D : X.Supply, D.Contains (G.graph B H) := by
  have hq := G.graph_pointed hb hz
  have hr := G.graph_rates hb hz
  have ha := (hq.density (X := X) i G.Y.axis G.vanish
    (hr.mono fun t h => ⟨h.axis,h.axis_bound⟩)).mul hb.finite (hb.derivative.mono fun _ h => h.2)
  have ht := hq.density (X := X) j G.Y.time G.vanish (hr.mono fun t h => ⟨h.time,h.time_bound⟩)
  apply hq.lift (Y := G.Y) (I := G.I) (A := B) (Z := height H) (i := i) (j := j)
    ha ht (hr.mono fun _ h => ⟨h.sectionAt,rfl⟩)
  · filter_upwards [hr,hq.zero.eventually (G.hold_t.stationary G.Y.time)] with t h hh
    refine ⟨h.sectionAt.coords.1,?_⟩
    rw [radial,(hasDerivAt_id t).deriv,smul_eq_mul,mul_one,hh,mul_zero,zero_add,graph,div_mul_cancel₀ _ h.time.ne']
  · filter_upwards [hr,hb.derivative,hq.zero.eventually (G.hold_a.stationary G.Y.axis)]
      with t h hd hh
    refine ⟨h.sectionAt.coords.2.1,?_⟩
    rw [radial,hd.1.deriv,smul_eq_mul,hh,mul_zero,add_zero,mul_right_comm,
      graph,div_mul_cancel₀ _ h.axis.ne']
  filter_upwards [hr,hz.solves,hq.zero.eventually (G.hold_z.stationary G.Y.height),
    self_mem_nhdsWithin] with t h hd hh hp
  refine ⟨h.sectionAt.coords.2.2,?_⟩
  have hs : rate X j G.Y.Z (G.graph B H t) = Position.row G.k t (H t) (B t) *
      rate X j G.Y.T (G.graph B H t) := by
    have he : height H t / t = H t := mul_div_cancel_left₀ _ (ne_of_gt hp)
    exact he ▸ h.slope
  rw [radial,hd.2.1.deriv,smul_eq_mul,hh,mul_zero,zero_add,hs,mul_left_comm,
    graph,div_mul_cancel₀ _ h.time.ne',mul_comm]

end Chart
end MonotoneChart
end STLC3
