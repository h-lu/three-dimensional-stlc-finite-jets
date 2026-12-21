/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight
namespace Model
variable (A : C.Model w t L i) {v : Space}

lemma transverse (hr : AxisChoice.Ready F X) (hd : 0 < V.δ w i)
    (hs : X.vertex i 0 = 0) (hv : Ground t v) (hx : 0 < v.1) :
    wind (w.ratio w.y) v (A.limit v) ≠ 0 := by
  rw [wind,A.formula hd hv hx,A.stopped hd hs]
  simp only [mul_zero,sub_zero]
  exact mul_ne_zero hx.ne' (mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' (A.slow_side hr hd hs))

end Model
end Lens
end FastSector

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

namespace Magnitude
variable (M : h.Magnitude C w l r A₀ L) (P : h.Fare V w l r t A₀ p)
    (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
include M P W A

lemma wind_pos (hc : f.Common) (hr : AxisChoice.Ready F X) (hu : h.Positive C l r)
    (hj : h.Present l r j) (D₀ : C.Model w t L (i j)) (hd : 0 < V.δ w (i j))
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    let q := (limiting f C w t L j).q ρ
    0 < wind (w.ratio w.y) q (D₀.limit q) := by
  have hn := M.normalized P W A hj
  have he := hn.rotation_limit D₀ hρ (Record.state f C j ρ)
  have hx : (0:ℝ) < w.x := by exact_mod_cast w.positive
  let q := (limiting f C w t L j).q ρ
  have hq : 0 ≤ w.x * wind (w.ratio w.y) q (D₀.limit q) := by
    apply ge_of_tendsto he
    filter_upwards [tiny_pos,along_pos.mp (hu j hj ρ hρ)] with s hs hp
    exact (div_pos (mul_pos (pow_pos hs _) hp) (pow_pos hs _)).le
  have h₀ := nonneg_of_mul_nonneg_right hq hx
  refine lt_of_le_of_ne h₀ ?_
  intro hh
  by_cases hf : X.vertex (i j) 0 = 0
  · exact D₀.transverse hr hd hf (hn.hz _ hρ) (hn.px _ hρ) hh.symm
  have ht := (ratio_vanish he).mp
    (show (w.x:ℝ) * wind (w.ratio w.y) q (D₀.limit q) = 0 by rw [← hh,mul_zero])
  rw [along_mul,along_pow,pow_add] at ht
  exact ht.not_ge (mul_pos w.rpos w.spos).ne' (W.rotation_bound A hc hr C hj hρ hf)

end Magnitude
end Node
end Hierarchy.Family

end STLC3
