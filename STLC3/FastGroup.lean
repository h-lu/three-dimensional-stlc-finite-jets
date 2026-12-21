/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxWindow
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

namespace GroupWord
variable (G : GroupWord f κ N) {V : View H} {x y : Fin N} {e : κ}
variable {h : f.Node a I} (A : f.Scene b α μ R k)
    (W : h.Window V l r) (hr : AxisChoice.Ready F X)
    (fit : ∀ x, h.InWindow l r (G.idx x))

include A W hr fit

/-- Verification of the flow-box data for the actual optimizer. In
particular, the area and height estimates are not independent inputs. -/
theorem fast (hc : f.Common) (ho : Function.Surjective G.l)
    (he : G.letter e = V.ref.val) :
    (G.inBox V).Fast e (V.order ∘ G.letter) := by
  refine ⟨fun _ => V.box.analytic_field _,?_,?_,fun _ => V.order_field hr _,
    fun d hd => V.box.speed ⟨G.letter d,G.label_fast V A d hd⟩,
    fun x w _ => G.box_state V x w,fun x w _ => G.box_origin V x w,
    fun x w _ => G.box_dual V x w,fun x w _ => G.box_vertical V x w,?_,?_,?_,
    G.box_solves V,fun _ _ he => G.box_linked V he,ho,G.positive,G.known,?_,?_,
    G.box_sign V A hc,fun x _ h => G.box_sector A W fit x h,fun x _ h => G.box_paid A W fit x h,
    fun x _ h => G.box_lower A W hr fit x h,fun x _ h h₁ => G.box_height A W hr fit x h ?_⟩
  · change V.box.field (G.letter e) =ᶠ[𝓝 0] _
    rw [he]
    exact V.box.ref_field
  · rw [Function.comp_apply,he,V.ref_order hr]
  · intro x
    rw [G.box_τ]
    exact component f.dur_analytic _
  · intro x
    simp only [G.box_τ,f.dur_zero,Pi.zero_apply]
  · intro x
    rw [G.box_τ]; exact f.live_pos (G.live x)
  · intro x u hu
    rw [G.box_pay V x hu]; exact G.cost x hu
  · intro x u hu
    rw [G.box_charge V x hu]; exact G.charge A x hu
  exact (congrArg G.letter h₁).trans he

end GroupWord

namespace Node
variable {h : f.Node a I} {V : View H} (W : h.Window V l r)

lemma group_surjective (h : f.Node a I) (g : Fin B) : Function.Surjective (h.group g).l := by
  intro d
  obtain ⟨x,he,_⟩ := h.occurs g (Nat.zero_lt_of_lt g.isLt) d
  exact ⟨x,he⟩

include W in
theorem Window.fast_group (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (hl : l ≤ g.val) (hg : g.val < r) :
    ∃ e, I.get e = V.ref.val ∧
      ((h.group g).inBox V).Fast e (V.order ∘ I.get) := by
  obtain ⟨e,he⟩ := List.mem_iff_get.mp W.ref_mem
  exact ⟨e,he,(h.group g).fast A W hr (fun x => InWindow.index x hl hg)
    hc (h.group_surjective g) he⟩

end Node
end Hierarchy.Family

end STLC3
