/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotTrack
public import STLC3.PackLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

abbrev Column := Row → ℝ → Pair → ℝ
abbrev Space := ℝ × Pair
variable {D : β → Row} {j : Column}
    {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {a b : β × I → ℝ} {p q : β × I → Pair}

def Row.graph (D : Row) (t : ℝ) : Pair := (D.H t,D.A t)

/-- All columns in coordinates relative to the given graph.
The formula of this analytic representation on a single curve
need not be used as a control. -/
def shifted (D : β → Row) (j : Column) (z : β × Space) :=
  j (D z.1) z.2.1 (z.2.2 + (D z.1).graph z.2.1)

structure Region (V : Ultrafilter β) (D : β → Row) : Prop where
  height : Pack V (fun z : β × ℝ => (D z.1).H z.2)
  position : Pack V (fun z : β × ℝ => (D z.1).A z.2)
  horizontal : Pack V (shifted D Row.a)
  clock : Pack V (shifted D Row.f)
  vertical : Pack V (shifted D Row.g)

def input (D : β → Row) (a : β × I → ℝ) (p : β × I → Pair) (z : β × I) :=
  (a z,p z - (D z.1).graph (a z))

structure Near (V : Ultrafilter β) (D : β → Row) (a : β × I → ℝ)
    (p : β × I → Pair) : Prop where
  time : Pack V a
  point : Pack V p
  small : Tendsto a (box V I) (𝓝 0)
  close : Tendsto (fun z => p z - (D z.1).graph (a z)) (box V I) (𝓝 0)

namespace Near
variable (h : Near V D a p)
include h
lemma limit : Tendsto (input D a p) (box V I) (𝓝 0) :=
  h.small.prodMk_nhds h.close

lemma pack (hd : Region V D) : Pack V (input D a p) :=
  h.time.prod (h.point.sub ((pack_comp hd.height h.time h.small).prod
    (pack_comp hd.position h.time h.small)))

lemma value (hd : Region V D) (hj : Pack V (shifted D j)) :
    Pack V (fun z => j (D z.1) (a z) (p z)) := by
  apply (pack_comp hj (h.pack hd) h.limit).congr
  exact Eventually.of_forall fun _ => by simp [shifted,input]

lemma regular (hj : Pack V (shifted D j)) :
    ∀ᶠ z in box V I, AnalyticAt ℝ (j (D z.1) (a z)) (p z) := by
  have ht : Tendsto (fun z : β × I => (z.1,input D a p z)) (box V I) (box V Space) :=
    tendsto_fst.prodMk h.limit
  filter_upwards [ht.eventually (pack_analytic hj)] with z hz
  let G := fun x : Pair => (a z,x-(D z.1).graph (a z))
  have hG : AnalyticAt ℝ G (p z) :=
    analyticAt_const.prod (analyticAt_id.fun_sub analyticAt_const)
  simpa [shifted,G,Function.comp_def] using! hz.comp_of_eq hG rfl

lemma variation (hq : Near V D a q) (hj : Pack V (shifted D j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V I,
      |j (D z.1) (a z) (p z) - j (D z.1) (a z) (q z)| ≤ C*‖p z-q z‖ := by
  obtain ⟨C,hC,he⟩ := pack_variation hj h.limit hq.limit
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with z hz
  simpa [shifted,input,Prod.norm_def,Real.norm_eq_abs] using hz

end Near
end Comparison
end STLC3
