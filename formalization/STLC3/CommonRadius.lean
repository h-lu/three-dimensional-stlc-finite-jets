/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowInduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

namespace Window
variable {h} (W : h.Window V l r)

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)

include W

variable {ν : Power} {o : Option ℕ} (hν : h.Resonant V ν l r)

variable (hr : AxisChoice.Ready F X)
include A hν hr


lemma from_left (hq : h.Inside l r Q) :
    let P := pointTime f (h.markTime l)
    V.rad P ≲ₐ V.rad Q ∧ V.rad Q ≲ₐ V.rad P := by
  let P := pointTime f (h.markTime l)
  let S := fun Q => V.rad P ≲ₐ V.rad Q ∧ V.rad Q ≲ₐ V.rad P
  refine propagate (S := S) W.order W.bound ⟨same _,same _⟩ ?_ ?_ hq
  · intro U T he hu
    have hm : V.rad U = V.rad T := along_eq.mpr (he.mono fun _ h => congrArg V.x h)
    unfold S
    rwa [← hm]
  intro j hj ha u hu hb
  have he := OnSlot.zero f j
  exact ⟨hb.1.trans (W.radius_slot A hν hr (hj.mem W.bound) ha he hu (hj.inside he) (hj.inside hu)),
    (W.radius_slot A hν hr (hj.mem W.bound) ha hu he (hj.inside hu) (hj.inside he)).trans hb.2⟩

theorem common_radius (hp : h.Inside l r P) (hq : h.Inside l r Q) :
    V.rad P ≲ₐ V.rad Q :=
  (W.from_left A hν hr hp).2.trans (W.from_left A hν hr hq).1

theorem common_width (hp : h.Inside l r P) (hq : h.Inside l r Q) :
    V.width P ≲ₐ V.width Q := width_of_radius hν hp hq (W.common_radius A hν hr hp hq)

end Window
end Node
end Hierarchy.Family
end STLC3
