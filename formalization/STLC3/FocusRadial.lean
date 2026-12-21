/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentFocus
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
open MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ}
open PlaneWeight Visit Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ}

namespace Record
variable (N₀ : (f.record C j).Normalized F w t L)

def column (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (w : PlaneWeight)
    (L : ℕ) (s : ℝ) : Space :=
  let A := f.record C j
  (Sheet.rate (A.X F) 1 s/s^w.x,Sheet.rate (A.Y F) 1 s/s^w.y,Sheet.rate (A.Z F) 1 s/s^L)

lemma column_eq (f : Family B D F i X univ K) (C : Lens V) (j : Fin n)
    (w : PlaneWeight) (L : ℕ) : ∀ᶠ s in tiny,
    w.D 0 L s (column f C j w L s) =
      fderiv ℝ C.read ((after f j).q s) (radial (after f j).q s) := by
  have ht := fixed_limit 1
  filter_upwards [ht.eventually (state f C j 1).eventually_analyticAt,
    ht.eventually (f.segment_state j 1).eventually_analyticAt,tiny_pos,
    (after_limit f j).eventually C.coordinates.near,(after_limit f j).eventually C.differential]
    with s ha hr hs hc hd
  apply (Box.axes F).injective
  have he : (fun t => (f.segment j).q (t,1)) = (after f j).q := funext (f.last_state j)
  have h₁ := Sheet.tangent_radial hr
  change Transport.delta (f.segment j).q s (s,1) = radial (fun t => (f.segment j).q (t,1)) s at h₁
  rw [he] at h₁
  rw [← hd,← h₁,← f.last_state j s]
  rw [← f.last_state j s] at hc
  have hh := Sheet.state_deriv (c := 1) (d := 1) hc hr (s,0)
  rw [Transport.delta,← hh]
  change _ = fderiv ℝ (f.record C j).q (s,1) (s,0)
  rw [loc_delta ha F]
  have hx := tangent_radial (x_an ha F)
  have hy := tangent_radial (y_an ha F)
  have hz := tangent_radial (z_an ha F)
  unfold Transport.delta at hx hy hz
  simp only [D_full,column,mul_div_cancel₀ _ (pow_ne_zero _ hs.ne'),hx,hy,hz]
  rfl

lemma radial_direction : ∀ᶠ s in tiny,
    spatial N₀ s (column f C j w L s) = radial (after f j).q s := by
  filter_upwards [spatial_eq N₀,column_eq f C j w L,
    (after_limit f j).eventually C.write_read] with s he hd hr
  rw [he,hd,hr]

end Record
end Hierarchy.Family

end STLC3
