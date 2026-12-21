/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualSkew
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

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit Sheet
namespace Record
variable (C : Lens V)


lemma terminal_q (f : Family B D F i X univ K) (j : Fin n) :
    (f.spot C j 1).q = C.read ∘ (after f j).q := by
  funext s
  rw [point,f.last_state]
  rfl

lemma component_radial (f : Family B D F i X univ K) (j : Fin n) (L : Space →L[ℝ] ℝ) :
    ∀ᶠ s in tiny, radial (L ∘ (f.spot C j 1).q) s =
      L (fderiv ℝ C.read ((after f j).q s) (radial (after f j).q s)) := by
  rw [terminal_q]
  let w := after f j
  filter_upwards [tiny_limit.eventually w.q_analytic.eventually_analyticAt,
    (w.q_limit.mono_left tiny_le).eventually C.read_an.eventually_analyticAt] with s hs hv
  have hd := L.hasFDerivAt.comp_hasDerivAt s
    (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt)
  rw [radial,hd.deriv,radial,map_smul,map_smul]
  rfl

lemma dx (f : Family B D F i X univ K) (j : Fin n) :
    (f.spot C j 1).dx = along tiny fun s =>
      (fderiv ℝ C.read ((after f j).q s) (radial (after f j).q s)).1 :=
  along_eq.mpr (component_radial C f j fst3)

lemma dy (f : Family B D F i X univ K) (j : Fin n) :
    (f.spot C j 1).dy = along tiny fun s =>
      (fderiv ℝ C.read ((after f j).q s) (radial (after f j).q s)).2.1 :=
  along_eq.mpr (component_radial C f j snd3)

lemma vx (f : Family B D F i X univ K) (j : Fin n) (d : Label m) :
    (f.spot C j 1).vx (C.vector d) = along tiny fun s =>
      (fderiv ℝ C.read ((after f j).q s) (X.vertex d ((after f j).q s))).1 := by
  rw [Spot.vx,Spot.eval,terminal_q,along_eq]
  filter_upwards [((after f j).q_limit.mono_left tiny_le).eventually (C.relates_read d).eq]
    with s hs
  exact congrArg Prod.fst hs.symm

lemma vy (f : Family B D F i X univ K) (j : Fin n) (d : Label m) :
    (f.spot C j 1).vy (C.vector d) = along tiny fun s =>
      (fderiv ℝ C.read ((after f j).q s) (X.vertex d ((after f j).q s))).2.1 := by
  rw [Spot.vy,Spot.eval,terminal_q,along_eq]
  filter_upwards [((after f j).q_limit.mono_left tiny_le).eventually (C.relates_read d).eq]
    with s hs
  exact congrArg (fun q : Space => q.2.1) hs.symm

end Record
end Hierarchy.Family

end STLC3
