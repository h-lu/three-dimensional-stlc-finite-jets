/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power}

namespace Window
variable (W : h.Window V l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (hp : C.flip = V.sy)
include W A


lemma crossing (C : Lens V) (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).x * f.slotCharge j ≲ₐ (f.spot C j ρ).spin (C.vector (i j)) := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  have hu := G.on x (fixed_inside hρ)
  have hq := G.contained (fun y => InWindow.index (h := h) y hl hg) x (fixed_inside hρ)
  have ht := (W.paid A (G.live x) hu hq).trans (det_lower A V (G.live x) hu)
  rw [← Dominated.abs_right,G.box_area_abs V x (fixed_inside hρ),Dominated.abs_right] at ht
  rw [Record.x,Record.spin]
  exact ht.trans (G.rotation_bound C x hρ)

omit W in
lemma projected (hi : X.vertex d 0 ≠ 0) : F.P (X.vertex d 0) ≠ 0 := by
  intro he
  apply hi
  rw [← F.point_coord (X.vertex _ _),he,A.orientation.fields A.rest]
  exact map_zero _

include hr hp in
lemma axis (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hi : X.vertex (i j) 0 ≠ 0) :
    (f.spot C j ρ).x * f.slotCharge j ≲ₐ (f.spot C j ρ).span V (i j) ∧
    SmallTail (f.spot C j ρ).z ((f.spot C j ρ).span V (i j)) f.baseCharge := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  let e : FastLabel F X := ⟨_,projected A hi⟩
  have hu := G.on x (fixed_inside hρ)
  have hq := G.contained (fun y => InWindow.index (h := h) y hl hg) x (fixed_inside hρ)
  have ht := W.axisdet A (d := e) (hj.label W.bound) (V.order_spec hr e) hj.2 rfl hu hq
  let j := h.index g x
  have hs : (f.spot C j ρ).span V (i j) =
      V.spread (V.order e) (f.sampleAt (G.idx x) (G.time x (fun _ => ρ))) := by
    rw [Spot.span,Spot.size,Record.x,Record.y f hp]
    rfl
  rw [hs,Record.x]
  obtain ⟨δ,hδ,hz⟩ := ht.height
  refine ⟨ht.pay.trans ht.upper,δ,hδ,add_diff ?_ hz⟩
  have he := Record.height C f j ρ
  rw [Record.y f hp] at he
  exact he.trans ((W.width_spread hq (V.order e)).trans (left_abs _ _))

end Window
end Node
end Hierarchy.Family

end STLC3
