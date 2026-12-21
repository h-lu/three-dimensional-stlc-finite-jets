/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

/-- No assumptions are needed on the relative variation of the
coordinates if the scaled segment times are already small. -/
structure LocalBox (G : FlowWord κ n) (T : Gauge κ) (o : κ → Option ℕ) : Prop
    extends G.Fits T o where
  uscale : T.U = T.R
  vscale : T.V = T.S
  fixed_x : G.Fixed G.F.X₁ T.R
  factors : G.TimeFactors o T.R T.S T.d

namespace Fast
variable (h : G.Fast e o)
include h

lemma fixed_x (hr : G.Extent G.F.X₁ R)
    (ht : ∀ i, G.Y (G.l i) 0 ≠ 0 → G.duration i ≪ₐ R) :
    G.Fixed G.F.X₁ R := by
  intro i j u v hu hv
  apply h.travel _ hr.solid _ i j hu hv
  intro l w hw
  by_cases hb : G.Y (G.l l) 0 = 0
  · exact ((h.length l).bounded _).trans
      ((h.slow_velocity l (fixed_inside hw) hb _).trans (hr.upper _ _ (fixed_inside hw)))
  exact (ht l hb).mul_bound (h.velocity _ (fixed_inside hw) _ _)

lemma box_data (p : G.Sizes o R S)
    (ht : ∀ i, G.Y (G.l i) 0 ≠ 0 → G.duration i ≪ₐ R) :
    ∃ T, G.LocalBox T o := by
  let d := G.boxTime o R S
  let T : Gauge κ := ⟨e,R,S,R,S,d⟩
  have ha : G.TimeFactors o R S d := G.box_factors o p.horizontal.pos p.lateral.pos
    p.horizontal.named p.lateral.named
  have hx := h.fixed_x p.horizontal ht
  have hd := ha.upper p.horizontal.small.weak
  have hu := ha.transverse p.horizontal.pos
  have hm (i : Fin n) : G.duration i ≪ₐ d (G.l i) := by
    apply ha.little _ (p.drift i) p.lateral.pos
    by_cases hb : G.Y (G.l i) 0 = 0
    · rw [slow_base hb]; exact h.length i
    rw [fast_base hb]; exact ht i hb
  have hc (b : κ) : d b * G.charge ≲ₐ S := by
    obtain ⟨i,rfl⟩ := h.occurs b
    apply h.charge_from_area p i (hd _) (hu _)
    by_cases hb : G.Y (G.l i) 0 = 0
    · exact (hd _).unit_mul (h.slow_velocity i left_in hb _)
    exact ((ha.fast hb).mul_bound (h.velocity i left_in _ _)).trans
      (fixed_lower p.horizontal hx i left_in)
  have hy : G.Fixed G.F.Y₁ S := fun i j _ _ hv hw =>
    h.width_travel p (fun l => ((hm l).mul_right _).trans (hc _)) i j hv hw
  have hg : G.Fits T o :=
    ⟨⟨h,p,hy⟩,p.horizontal.named,p.lateral.named,ha.named,p.horizontal.pos,p.lateral.pos,ha.pos,
      le_rfl,p.horizontal.small.weak,.inr ⟨rfl,rfl⟩,ha.ref h p.lateral.pos,hd,fun _ hb => ha.fast hb,
      hu,hc,hm⟩
  exact ⟨T,hg,rfl,rfl,hx,ha⟩

end Fast

namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma scale_one : T.σ = 1 := by rw [Gauge.σ,h.uscale,div_self h.horizontal.pos.ne']

lemma x_lower (i : Fin n) (hu : Inside u) : T.R ≲ₐ G.x i u :=
  Fast.fixed_lower h.horizontal h.fixed_x i hu

lemma y_lower (i : Fin n) (hu : Inside u) : T.S ≲ₐ G.y i u :=
  Fast.fixed_lower h.lateral h.fixed i hu

lemma jx_lower (i : Fin n) (hu : Inside u) : T.R ≲ₐ G.jx i u :=
  h.column_unit h.horizontal h.fixed_x i hu

lemma x_speed (i : Fin n) (hu : Inside u) (b : κ) : T.d b * G.vx i u b ≲ₐ T.R :=
  h.uscale ▸ h.speed_x i hu b

lemma side_speed (i : Fin n) (hu : Inside u) (hb : Vanishes G.F (G.Y b) L (o b)) :
    T.d b * G.fieldAt i u L (G.Y b) ≲ₐ T.S := by
  simpa only [pow_zero,one_mul,ad_zero] using h.jets i hu hb 0

end LocalBox
end Transport.FlowWord

end STLC3
