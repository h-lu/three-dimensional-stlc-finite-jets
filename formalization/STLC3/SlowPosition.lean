/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowFlowBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

namespace Slow
variable (h : G.Slow a)
include h

lemma active_ne (i : Fin n) (hu : Inside u) : G.det i u (G.Y (G.l i)) ≠ 0 := by
  obtain ⟨ε,hε⟩ := h.common
  exact right_ne_zero_of_mul (hε i u hu).ne'

lemma radius_ne : G.radius a ≠ 0 := by
  intro he
  apply h.active_ne a (u := 0) (fixed_inside (left_mem_Icc.mpr zero_le_one))
  apply along_eq.mpr
  filter_upwards [along_eq.mp he] with s hs
  have hh : G.q a 0 s = 0 := norm_eq_zero.mp hs
  change area _ _ (G.Y _ (G.q a 0 s)) = 0
  rw [hh,h.slow,map_zero]

lemma radius_solid : Solid (G.radius a) :=
  solid_mag (strip_slice (h.state _ _ (left_mem_Icc.mpr zero_le_one))) h.radius_ne

lemma matched : Matched (fun i => (G.A i).q) :=
  ⟨h.state,fun i j he => ((h.linked i j he).filter_mono tiny_le).mono fun _ hs => hs.1⟩

lemma slow_deriv (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => fractionDr (G.A i).q (s,w)) ≪ₐ mag tiny (fun s => (G.A i).q (s,w)) := by
  have he : (fun s => fractionDr (G.A i).q (s,w)) =ᶠ[tiny]
      (fun s => (G.A i).τ s • G.Y (G.l i) (G.q i (fun _ => w) s)) :=
    (h.moving i (fixed_inside hw)).mono fun _ hs => hs.ode.self_of_nhds
  rw [mag_eq he]
  exact smul_small (h.length i) (Skew.field_bound (h.limit _ (fixed_inside hw))
    (h.field _) (h.slow _))

theorem position (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => G.q i u s - G.q a 0 s) ≪ₐ G.radius a :=
  h.matched.relative a h.radius_ne (fun j _ => h.slow_deriv j) i hu

lemma size (i : Fin n) (hu : Inside u) : mag tiny (G.q i u) ≲ₐ G.radius a :=
  (mag_triangle _ (G.q a 0)).take (same _) (h.position _ hu).weak

lemma horizontal (i : Fin n) (hu : Inside u) :
    G.radius a ≲ₐ mag tiny (fun s => G.F.P (G.q i u s)) := by
  have he := small_map (mag_const G.F.P) (mag_rev (h.position i hu))
  simp only [map_sub] at he
  exact h.plane.trans (mag_close (he.trans h.plane))

lemma derivative_at (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => G.J i (fun _ => w) s-G.J a 0 s) ≪ₐ G.radius a := by
  have he := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  let q := G.q i (fun _ => w)
  let q₀ := G.q a 0
  have hq : AnalyticAt ℝ q 0 := strip_slice (h.state i w hw)
  have h₀ : AnalyticAt ℝ q₀ 0 := strip_slice (h.state a 0 he)
  have ht : (fun s => G.J i (fun _ => w) s-G.J a 0 s) =ᶠ[tiny]
      radial (fun s => q s-q₀ s) := by
    filter_upwards [h.column i hw,h.column a he,tiny_limit.eventually hq.eventually_analyticAt,
      tiny_limit.eventually h₀.eventually_analyticAt] with s hs ht h₁ h₂
    have hd := h₁.differentiableAt.hasDerivAt.sub h₂.differentiableAt.hasDerivAt
    simp only [id_eq] at hd
    change _ - G.J a (fun _ => 0) s = _
    rw [hs,ht]
    change s • deriv q s - s • deriv q₀ s = s • deriv (q-q₀) s
    rw [← smul_sub,hd.deriv]
  rw [mag_eq ht]
  exact (mag_radial (hq.fun_sub h₀)).faint (h.position _ (fixed_inside hw))

theorem column_shift (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => G.J i u s-G.J a 0 s) ≪ₐ G.radius a := by
  have ha := strip_slice (Sheet.tangent_analytic (h.state a _ (left_mem_Icc.mpr zero_le_one)))
  exact strip_small (f := fun z => (G.A i).tangentAt z - (G.A a).tangentAt (z.1,0))
    (fun w hw => (Sheet.tangent_analytic (h.state i _ hw)).fun_sub (ha.comp (f := fun z : Domain => z.1) (x := (0,w)) (analytic_fst _)))
    h.radius_solid (fun w => h.derivative_at i) hu

end Slow
end FlowWord
end Transport
end STLC3
