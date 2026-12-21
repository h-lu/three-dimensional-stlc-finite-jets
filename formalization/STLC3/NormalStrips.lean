/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetScales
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

namespace Magnitude
variable (M : h.Magnitude C w l r A₀ L) (P : h.Fare V w l r t A₀ p)
    (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
include M P W A

lemma normalized (hj : h.Present l r j) : (f.record C j).Normalized F w t L := by
  have hh := M.control j hj
  have he (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) := (hh ρ hρ).height (M.small P A hj hρ)
  have hx : StripOrder w.x ((f.record C j).X F) :=
    ⟨fun _ hρ => Sheet.x_an (hh _ hρ).state _,fun _ hρ => (hh _ hρ).x⟩
  have hy : StripOrder w.y ((f.record C j).Y F) :=
    ⟨fun _ hρ => Sheet.y_an (hh _ hρ).state _,fun _ hρ => (hh _ hρ).y⟩
  have hz : StripOrder (L-t) ((f.record C j).Z F) :=
    ⟨fun _ hρ => Sheet.z_an (hh _ hρ).state _,fun _ hρ =>
      Sheet.scaled_order (M.t_le P) (he _ hρ).1⟩
  refine ⟨M.width,M.t_le P,hx,hy,hz,⟨fun _ hρ => Sheet.eval_an (hh _ hρ).dual _,
    fun _ hρ => Sheet.scaled_order (w.sorted.trans M.width) (hh _ hρ).p⟩,
    ⟨fun _ hρ => Sheet.eval_an (hh _ hρ).dual _,
    fun _ hρ => Sheet.scaled_order M.width (hh _ hρ).q⟩,
    fun _ hρ => Sheet.eval_an (hh _ hρ).dual _,?_,?_,?_,fun _ hρ => (hh _ hρ).vertical⟩
  · intro ρ hρ
    obtain ⟨hp,_,hl⟩ := W.record_x C hj hρ
    exact (hx.pos_iff hρ hp.le).mpr hl
  · intro ρ hρ
    exact (hy.ne_iff hρ).mp (W.record_y C hj hρ).2
  intro ρ hρ
  rcases t.eq_zero_or_pos with ht|ht
  · exact .inl ht
  exact .inr ((hz.zero_iff hρ).mp (Sheet.scaled_faint (M.t_le P) ((he _ hρ).2 ht)))

end Magnitude
end Node
end Hierarchy.Family

end STLC3
