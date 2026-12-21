/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ViewWeights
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
variable {h : f.Node a I} {V : View H} {C : Finset Power} {ν : Power}
variable {w : PlaneWeight} {Q : ℝ → State}

structure Weighted (h : f.Node a I) (V : View H) (ν : Power) (l r : ℕ)
    (w : PlaneWeight) : Prop extends h.Window V l r, h.Comparable V ν l r where
  ratio : w.reflects ν
  xorder : ∀ Q, h.Inside l r Q → V.rad Q ≲ₐ w.R ∧ w.R ≲ₐ V.rad Q
  yorder : ∀ Q, h.Inside l r Q → V.width Q ≲ₐ w.S ∧ w.S ≲ₐ V.width Q

lemma Comparable.weighted (P : h.Comparable V ν l r) (W : h.Window V l r) (hq : h.Inside l r Q)
    {x y : ℕ} (hp : 0 < x)
    (hx : V.rad Q ≲ₐ grain^x ∧ grain^x ≲ₐ V.rad Q)
    (hy : V.width Q ≲ₐ grain^y ∧ grain^y ≲ₐ V.width Q) :
    ∃ w, h.Weighted V ν l r w := by
  have hm := P.power _ hq
  have he : x*ν.n = y*ν.d := by
    apply grain_equal <;> rw [pow_mul,pow_mul]
    · exact (hx.2.pow _).trans (hm.lower.trans (hy.1.pow _))
    exact (hy.2.pow _).trans (hm.upper.trans (hx.1.pow _))
  have hl : x ≤ y := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left x P.exponent).trans he.le) ν.pos
  exact ⟨⟨x,y,hp,hl⟩,W,P,he,fun _ ht => ⟨(P.radius _ _ ht hq).trans hx.1,
    hx.2.trans (P.radius _ _ hq ht)⟩,fun _ ht => ⟨(P.width _ _ ht hq).trans hy.1,
    hy.2.trans (P.width _ _ hq ht)⟩⟩

theorem Window.weights (W : h.Window V l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (P : h.Comparable V ν l r) (hp : l < r) :
    ∃ w, h.Weighted V ν l r w := by
  let g : Fin B := ⟨l,hp.trans_le W.bound⟩
  let G := h.group g
  obtain ⟨e,_,hf⟩ := W.fast_group A hc hr (g := g) le_rfl hp
  obtain ⟨z,_⟩ := hf.occurs e
  have hq := G.contained (h := h) (l := l) (r := r)
    (fun x => InWindow.index x le_rfl hp) z FlowWord.left_in
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨x,hx,hx'⟩ := real_order (hf.slice z hz F.X₁) (hf.x_ne z FlowWord.left_in)
    (hf.coord_small z FlowWord.left_in _)
  obtain ⟨y,_,hy⟩ := real_order (hf.slice z hz F.Y₁) (hf.y_ne z FlowWord.left_in)
    (hf.coord_small z FlowWord.left_in _)
  have hx'' : |(G.inBox V).x z 0| ≲ₐ grain^x ∧ grain^x ≲ₐ |(G.inBox V).x z 0| :=
    ⟨Dominated.abs_left.mpr hx'.1,Dominated.abs_right.mpr hx'.2⟩
  have hy' : |(G.inBox V).y z 0| ≲ₐ grain^y ∧ grain^y ≲ₐ |(G.inBox V).y z 0| :=
    ⟨Dominated.abs_left.mpr hy.1,Dominated.abs_right.mpr hy.2⟩
  rw [G.box_x_abs,Dominated.abs_left,Dominated.abs_right] at hx''
  rw [G.box_y_abs,Dominated.abs_left,Dominated.abs_right] at hy'
  exact P.weighted W hq hx hx'' hy'

namespace Weighted
variable (W : h.Weighted V ν l r w)
include W

lemma group (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (hl : l ≤ g.val) (hg : g.val < r) :
    ∃ e, I.get e = V.ref.val ∧ ((h.group g).inBox V).Comparable e (V.order ∘ I.get)
      w.R w.S f.baseCharge := by
  obtain ⟨e,he,hf⟩ := W.fast_group A hc hr hl hg
  exact ⟨e,he,(h.group g).comparison A W.toWindow hr (fun x => InWindow.index x hl hg)
    hf he w.rpos w.spos W.xorder W.yorder⟩

lemma large (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (ht : GroupLimit X D B) (hl : l ≤ g.val) (hg : g.val < r) :
    ∃ x : Fin (h.count g), V.factor w (i (h.index g x)) ≲ₐ
      along tiny (fun s => f.dur s (h.index g x)) :=
  W.large_segment A hc hr ht hl hg w.spos
    (fun Q hq => ⟨(W.xorder Q hq).1,(W.xorder Q hq).2,(W.yorder Q hq).2⟩)
    (fun _ _ => V.fast_factor w) (fun _ _ => V.side_factor w _)

end Weighted
end Node
end Hierarchy.Family

end STLC3
