/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetHeight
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

lemma Present.slice (hj : h.Present l r j) (hr : r ≤ B) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    h.Inside l r (fun s => (f.segment j).q (s,ρ)) := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group hr
  exact (h.group g).contained (fun y => InWindow.index y hl hg) x (fixed_inside hρ)

namespace Weighted
variable (W : h.Weighted V ν l r w) (C : Lens V)
include W

lemma record_x (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    0 < arc ((f.record C j).X F) ρ ∧ arc ((f.record C j).X F) ρ ≲ₐ w.R ∧
      w.R ≲ₐ arc ((f.record C j).X F) ρ := by
  have ha : arc ((f.record C j).X F) ρ =
      V.rad (fun s => (f.segment j).q (s,ρ)) := by
    apply along_eq.mpr
    exact Eventually.of_forall fun s => by rw [Sheet.X,Record.loc]; rfl
  rw [ha]
  exact ⟨W.rad_pos (hj.slice W.bound hρ),W.xorder _ (hj.slice W.bound hρ)⟩

lemma record_y (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    arc ((f.record C j).Y F) ρ ≲ₐ w.S ∧ w.S ≲ₐ arc ((f.record C j).Y F) ρ := by
  have ha : |arc ((f.record C j).Y F) ρ| =
      |V.width (fun s => (f.segment j).q (s,ρ))| := by
    rw [V.width_abs,arc,← along_abs,← along_abs,along_eq]
    exact Eventually.of_forall fun s => by
      rw [Sheet.Y,Record.loc,C.y,abs_mul,show |C.η| = 1 from Fan.sign_abs _,one_mul]; rfl
  rw [← Dominated.abs_left,← Dominated.abs_right (y := arc ((f.record C j).Y F) ρ),
    ha,Dominated.abs_left,Dominated.abs_right]
  exact W.yorder _ (hj.slice W.bound hρ)

lemma record_p (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    w.R * arc ((f.record C j).P F) ρ ≲ₐ w.S := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  obtain ⟨e,he,hg'⟩ := W.group A hc hr hl hg
  let G := h.group g
  have hp := hg'.axial_control (G.view_factors V w)
    (by change V.factor w (I.get e) = _; rw [he,View.factor,V.reference_index w hr]; rfl)
    x (fixed_inside hρ)
  have hu : arc ((f.record C (h.index g x)).P F) ρ =
      along tiny (fun _ => C.ε) * (G.inBox V).px x (fun _ => ρ) := by
    apply along_eq.mpr
    filter_upwards [(Record.limit f (h.index g x) ρ).eventually C.back_x] with s hx
    simp only [FlowWord.p,GroupWord.inBox,Sheet.P,record,Sheet.convertSheet,one_smul,
      ContinuousLinearMap.comp_apply,hx,map_smul,smul_eq_mul]
    rfl
  rw [hu,mul_comm]
  have ht := ((scalar_size tiny C.ε).unit_mul hp).mul_right w.R
  rw [div_mul_cancel₀ _ w.rpos.ne'] at ht
  exact ht

end Weighted
end Node
end Hierarchy.Family

end STLC3
