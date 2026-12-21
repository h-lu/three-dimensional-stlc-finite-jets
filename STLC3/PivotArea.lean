/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotLow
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

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {d₀ : FastLabel F X} {S : Spot} {V' : View H} {C' : Lens V'}
    {P' : FastSector.Pattern (C.pivot d₀)} {σ : ℝ}

namespace Window
variable (W : h.Window V l r) (A : f.Scene b α μ R k) (hc : f.Common)
include W A

include hc in
lemma uniform_other (C : Lens V') : ∃ c : Value tiny, ∀ j, h.Present l r j →
    ∀ ρ ∈ Icc (0:ℝ) 1, 0 < c * (f.spot C j ρ).spin (C.vector (i j)) := by
  obtain ⟨σ,_,hs⟩ := hc
  refine ⟨scalar tiny (σ*Turn.area F (fderiv ℝ V'.box.π 0)) / scalar tiny (C.ε*C.η),?_⟩
  intro j hj ρ hρ
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  have he : h.index g x = G.idx x := rfl
  have hn := (scalar_factor (mul_ne_zero C.ε_ne C.η_ne) (1 : Value tiny)).ne one_ne_zero
  rw [mul_one] at hn
  rw [Record.spin,he,G.rotation_eq C x hρ,← mul_assoc,div_mul_cancel₀ _ hn,
    G.box_area V' x (fixed_inside hρ),← along_const,← along_mul,along_pos,← hs _ (G.live x)]
  filter_upwards [G.on x (fixed_inside hρ),tiny_pos,
    (A.sign_projection (G.live x) V'.box.analytic V'.box.vertical V'.box.area).filter_mono tiny_le]
    with s hu hp ht
  rw [mul_left_comm]
  exact mul_pos hp (ht _ hu)


lemma crossing_other (C : Lens V) (C' : Lens V') (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).x * f.slotCharge j ≲ₐ (f.spot C' j ρ).spin (C'.vector (i j)) := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  have hu := G.on x (fixed_inside hρ)
  have hq := G.contained (fun y => InWindow.index (h := h) y hl hg) x (fixed_inside hρ)
  have ht := (W.paid A (G.live x) hu hq).trans (det_lower A V' (G.live x) hu)
  rw [← Dominated.abs_right,G.box_area_abs V' x (fixed_inside hρ),Dominated.abs_right] at ht
  rw [Record.x,Record.spin]
  exact ht.trans (G.rotation_bound C' x hρ)

end Window
end Node
end Hierarchy.Family

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {Q : Pattern (C.pivot e)}
namespace Mapped
variable (h : S.Mapped D P e Q)
include h

lemma span_side (i : Label m) :
    D.y ≲ₐ D.span (V.pivot e) i ∧ D.x*D.size (V.pivot e) i ≲ₐ D.span (V.pivot e) i := by
  have hp := mul_nonneg h.basic.xp.le
    (AxisChoice.size_nonneg ((V.pivot e).order i) h.basic.xp.le)
  exact ⟨first h.basic.yp.le hp,last h.basic.yp.le hp⟩

lemma span (hi : (i,true) ∈ P.roles ∨ (i,false) ∈ P.roles) :
    S.span V i ≲ₐ D.span (V.pivot e) i := by
  have hh := h.y_eq.lower.trans (h.span_side i).1
  apply hh.add
  rcases hi with hu|hv
  · exact (h.horizontal hu).2.weak.trans hh
  have hs := (size_same V i h.size_x).2
  have he : D.size V i = D.size (V.pivot e) i := by
    rw [size,size,h.order_v hv,(h.lateral hv).1]
  rw [he] at hs
  exact (h.size_x.2.mul hs).trans (h.span_side i).2

lemma active (ha : S.Active C i M T) (hl : S.Low M)
    (hi : X.vertex i 0 ≠ 0 → (i,true) ∈ P.roles ∨ (i,false) ∈ P.roles)
    (hp : D.pay ((C.pivot e).vector i) = -T) (hc : S.x*T ≲ₐ D.spin ((C.pivot e).vector i))
    (hs : 0 < -scalar tiny (C.pivot e).ε * D.spin ((C.pivot e).vector i)) :
    D.Active (C.pivot e) i M T := by
  have hx := h.size_x.1.mul_right T
  exact ⟨h.basic,ha.ready,ha.plane,ha.price,hp,hx.trans hc,hs,fun hn =>
    ⟨hx.trans ((ha.axis hn).1.trans (h.span (hi hn))),
      SmallTail.shift (h.low hl) (h.span_side i).1⟩⟩

end Mapped
end Spot
end FastSector

end STLC3
