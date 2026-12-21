/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecordSweep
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

def Positive (h : f.Node a I) (C : Lens V) (l r : ℕ) :=
  ∀ j, h.Present l r j → ∀ ρ ∈ Icc (0:ℝ) 1, 0 < f.rotation C j ρ

lemma signed_choice {e : ℝ} (he : e ≠ 0) (c : ℝ) :
    ∃ b, ∀ y : ℝ, 0 < c*y → 0 < e*Fan.sign b*y := by
  by_cases hh : 0 < e*c
  · refine ⟨false,fun y hy => ?_⟩
    simp only [Fan.sign,Bool.false_eq_true,ite_false,mul_one]
    rcases mul_pos_iff.mp hh with h|h <;> rcases mul_pos_iff.mp hy with h'|h'
    · exact mul_pos h.1 h'.2
    · linarith
    · linarith
    exact mul_pos_of_neg_of_neg h.1 h'.2
  refine ⟨true,fun y hy => ?_⟩
  simp only [Fan.sign,ite_true,mul_neg,mul_one,neg_mul,neg_pos]
  rcases he.lt_or_gt with h|h <;> rcases mul_pos_iff.mp hy with h'|h'
  · exact mul_neg_of_neg_of_pos h h'.2
  · exact (hh (mul_pos_of_neg_of_neg h h'.1)).elim
  · exact (hh (mul_pos h h'.1)).elim
  exact mul_neg_of_pos_of_neg h h'.2

theorem Window.positive_lens (W : h.Window V l r) (A : f.Scene b α μ R k)
    (hc : f.Common) (d : Label m) :
    ∃ C : Lens V, C.carrier = d ∧ h.Positive C l r := by
  obtain ⟨σ,_,hs⟩ := hc
  obtain ⟨γ,hγ⟩ := signed_choice (Fan.sign_ne V.sx) (σ*Turn.area F (fderiv ℝ V.box.π 0))
  let C : Lens V := ⟨γ,d⟩
  refine ⟨C,rfl,?_⟩
  intro j hj ρ hρ
  obtain ⟨g,_,_,x,rfl⟩ := hj.group W.bound
  let G := h.group g
  have he : h.index g x = G.idx x := rfl
  rw [he,G.rotation_eq C x hρ,G.box_area V x (fixed_inside hρ),← along_const,← along_mul,along_pos]
  filter_upwards [G.on x (fixed_inside hρ),tiny_pos,
    (A.sign_projection (G.live x) V.box.analytic V.box.vertical V.box.area).filter_mono tiny_le]
    with s hu hp ht
  apply hγ
  rw [← hs _ (G.live x),mul_left_comm]
  exact mul_pos hp (ht _ hu)

lemma Weighted.rotation_bound (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
    (hc : f.Common) (hr : AxisChoice.Ready F X) (C : Lens V) (hj : h.Present l r j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hf : X.vertex (i j) 0 ≠ 0) :
    w.R*w.S ≲ₐ V.factor w (i j) * f.rotation C j ρ := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  obtain ⟨e,_,hh⟩ := W.group A hc hr hl hg
  let G := h.group g
  rw [h.current] at hf ⊢
  exact (hh.sweep_bound (G.view_factors V w) x (fixed_inside hρ)
    ((G.box_fast V (G.l x)).mpr hf)).trans ((G.rotation_bound C x hρ).mul_left _)

end Node
end Hierarchy.Family

end STLC3
