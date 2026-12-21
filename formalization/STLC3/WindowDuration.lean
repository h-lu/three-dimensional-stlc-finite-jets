/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallCriterion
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
open FlowWord
variable {U S : Value tiny} {d : Label m → Value tiny}

/-- A large scaled segment belongs to the original minimizing family.
The choice of comparable units is shared by the entire window. -/
theorem Window.large_segment (W : h.Window V l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (ht : GroupLimit X D B)
    (hl : l ≤ g.val) (hg : g.val < r) (hs : 0 < S)
    (hq : ∀ Q, h.Inside l r Q → V.rad Q ≲ₐ U ∧ U ≲ₐ V.rad Q ∧ S ≲ₐ V.width Q)
    (hd : ∀ c ∈ I, X.vertex c 0 ≠ 0 → d c ≲ₐ U)
    (ho : ∀ c ∈ I, d c * AxisChoice.size (V.order c) U ≲ₐ S) :
    ∃ x : Fin (h.count g), d (i (h.index g x)) ≲ₐ along tiny (fun s => f.dur s (h.index g x)) := by
  obtain ⟨e,_,hf⟩ := W.fast_group A hc hr hl hg
  let G := h.group g
  have hp (x : Fin (h.count g)) {u : ℝ → ℝ} (hu : Tame.OnStrip.Inside u) :=
    hq _ (G.contained (fun x => InWindow.index x hl hg) x hu)
  have hx (x : Fin (h.count g)) (u : ℝ → ℝ) (hu : Tame.OnStrip.Inside u) :
      (G.inBox V).x x u ≲ₐ U ∧ U ≲ₐ (G.inBox V).x x u := by
    rw [← Dominated.abs_left,← Dominated.abs_right (y := (G.inBox V).x x u),
      G.box_x_abs,Dominated.abs_left,Dominated.abs_right]
    exact ⟨(hp x hu).1,(hp x hu).2.1⟩
  have hy (x : Fin (h.count g)) (u : ℝ → ℝ) (hu : Tame.OnStrip.Inside u) :
      S ≲ₐ (G.inBox V).y x u := by
    rw [← Dominated.abs_right,G.box_y_abs,Dominated.abs_right]
    exact (hp x hu).2.2
  obtain ⟨x,he⟩ := hf.large_segment (fun _ => ht.reject A h g V) hx hy (d ∘ I.get)
    (fun c hb => hd _ (List.get_mem I c) ((G.box_fast V c).mp hb))
    (fun c => ho _ (List.get_mem I c)) hs
  refine ⟨x,?_⟩
  change d (i (G.idx x)) ≲ₐ along tiny (fun s => f.dur s (G.idx x))
  rw [G.tag,← G.box_τ V]
  exact he

lemma Comparable.units (P : h.Comparable V ν l r) {Q : ℝ → State}
    (hq : h.Inside l r Q) (hx : V.rad Q ≲ₐ U) (hx' : U ≲ₐ V.rad Q) (hy : S ≲ₐ V.width Q)
    (Z : ℝ → State) (hz : h.Inside l r Z) : V.rad Z ≲ₐ U ∧ U ≲ₐ V.rad Z ∧ S ≲ₐ V.width Z :=
  ⟨(P.radius _ _ hz hq).trans hx,hx'.trans (P.radius _ _ hq hz),hy.trans (P.width _ _ hq hz)⟩

end Node
end Hierarchy.Family

end STLC3
