/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PureTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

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

def image (S : Spot) (C : Lens V) (e : FastLabel F X) : Spot :=
  ⟨C.change e ∘ S.q,S.p⟩
def slide (S : Spot) (C : Lens V) (e : FastLabel F X) := S.floor.image C e

lemma Report.planar (h : S.Report P) : S.floor.Report P :=
  ⟨h.toBasic.planar,h.lead,h.entry,h.role⟩

lemma Basic.image (h : S.Basic) (C : Lens V) (e : FastLabel F X)
    (ha : 0 < C.ε*C.U e) (hy : S.eval (C.cy e) ∼ₐ S.y) :
    (S.image C e).Basic := by
  have hx := h.pivot_x C e ha
  have hp := C.stretch_pos e ha
  have hu := hx.size.trans (scalar_factor hp.ne' _)
  exact ⟨(C.change_an e).comp_of_eq h.state h.origin, by simp [Spot.image,h.origin],
    h.dual,h.vertical,hx.pos (mul_pos (scalar_pos.mpr hp) h.xp),hy.pos h.yp,
    hy.upper.faint (h.narrow.trans hu.2), (h.zero (C.cz_an e) (C.cz_zero e)).trans hu.2⟩

def acted (S : Spot) (C : Lens V) (i : Label m) (f : Space → ℝ) :=
  S.vx (C.vector i) * S.eval (grad f eX) + S.vy (C.vector i) * S.eval (grad f eY) +
  S.vz (C.vector i) * S.eval (grad f eZ)

lemma Basic.image_velocity (h : S.Basic) (C : Lens V) (e : FastLabel F X) (i : Label m) :
    (S.image C e).vy ((C.pivot e).vector i) = S.acted C i (C.cy e) ∧
    (S.image C e).vz ((C.pivot e).vector i) = S.acted C i (C.cz e) := by
  have ht := h.tends.eventually ((C.change_relates e i).eq.and (C.matrix_change e))
  constructor <;> apply along_eq.mpr
  · filter_upwards [ht] with s hh
    have he := hh.1
    rw [hh.2] at he
    exact (congrArg (fun q : Space => q.2.1) he.symm).trans
      (gradient_eval (fderiv ℝ (C.cy e) (S.q s)) _ _ _)
  filter_upwards [ht] with s hh
  have he := hh.1
  rw [hh.2] at he
  exact (congrArg (fun q : Space => q.2.2) he.symm).trans
    (gradient_eval (fderiv ℝ (C.cz e) (S.q s)) _ _ _)

lemma Basic.location (h : S.Basic) (C : Lens V) (e : FastLabel F X) :
    S.acted C e (C.cy e) = 0 ∧ S.acted C e (C.cz e) = 0 := by
  have he := h.image_velocity C e e
  rw [← he.1,← he.2]
  have hp : Tendsto (S.image C e).q (tiny : Filter ℝ) (𝓝 0) := by
    simpa only [C.change_zero] using! ((C.change_an e).continuousAt.tendsto.comp h.tends)
  have ht := hp.eventually (C.pivot e).ref_vector
  exact ⟨along_eq.mpr (ht.mono fun _ hh => congrArg (fun q : Space => q.2.1) hh),
    along_eq.mpr (ht.mono fun _ hh => congrArg (fun q : Space => q.2.2) hh)⟩

end Spot
end FastSector

end STLC3
