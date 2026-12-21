/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualCrossing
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

include hc

lemma uniform (C : Lens V) : ∃ c : Value tiny, ∀ j, h.Present l r j →
    ∀ ρ ∈ Icc (0:ℝ) 1, 0 < c * (f.spot C j ρ).spin (C.vector (i j)) := by
  obtain ⟨σ,_,hs⟩ := hc
  refine ⟨scalar tiny (σ*Turn.area F (fderiv ℝ V.box.π 0)) / scalar tiny (C.ε*C.η),?_⟩
  intro j hj ρ hρ
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  have he : h.index g x = G.idx x := rfl
  have hn := (scalar_factor (mul_ne_zero C.ε_ne C.η_ne) (1 : Value tiny)).ne one_ne_zero
  rw [mul_one] at hn
  rw [Record.spin,he,G.rotation_eq C x hρ,← mul_assoc,div_mul_cancel₀ _ hn,
    G.box_area V x (fixed_inside hρ),← along_const,← along_mul,along_pos,← hs _ (G.live x)]
  filter_upwards [G.on x (fixed_inside hρ),tiny_pos,
    (A.sign_projection (G.live x) V.box.analytic V.box.vertical V.box.area).filter_mono tiny_le]
    with s hu hp ht
  rw [mul_left_comm]
  exact mul_pos hp (ht _ hu)

end Window
end Node
end Hierarchy.Family

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}


lemma Basic.reference (h : S.Basic) (C : Lens V) :
    0 < -scalar tiny C.ε * S.spin (C.vector V.ref.val) := by
  have hx : S.vx (C.vector V.ref.val) = scalar tiny C.ε :=
    along_eq.mpr ((h.tends.eventually C.ref_vector).mono (fun _ he => congrArg Prod.fst he))
  have hy : S.vy (C.vector V.ref.val) = 0 :=
    along_eq.mpr ((h.tends.eventually C.ref_vector).mono
      (fun _ he => congrArg (fun q : Space => q.2.1) he))
  have he : scalar tiny C.ε * scalar tiny C.ε = 1 := congrArg (scalar tiny) C.ε_sq
  rw [spin,hx,hy,mul_zero,zero_sub,neg_mul_neg,mul_left_comm,he,mul_one]
  exact h.dyp

end Spot
end FastSector

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}

lemma same_sign (ha : 0 < a*x) (hb : 0 < b*x) (hc : 0 < a*y) : 0 < b*y := by
  have hh := mul_pos (mul_pos ha hb) hc
  rw [show a*x*(b*x)*(a*y) = (a*x)^2*(b*y) by ring] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

end Scale

end STLC3
