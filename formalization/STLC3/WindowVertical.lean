/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowRegion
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

variable {D : β → Row} {j : Column}
    {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {a b : β × I → ℝ} {p q : β × I → Pair}

lemma Near.vertical (h : Near V D a p) (hd : Region V D) (hj : Pack V (shifted D j)) :
    Pack V (fun z => Comparison.vertical (j (D z.1) (a z)) (p z)) := by
  have ht : Tendsto (fun z : β × I => (z.1,input D a p z)) (box V I) (box V Space) :=
    tendsto_fst.prodMk h.limit
  apply (pack_comp (pack_differential hj (0,1,0)) (h.pack hd) h.limit).congr
  filter_upwards [ht.eventually (pack_analytic hj)] with z hz
  let G := fun x : Pair => (a z,x-(D z.1).graph (a z))
  have hG : HasFDerivAt G (ContinuousLinearMap.inr ℝ ℝ Pair) (p z) :=
    (hasFDerivAt_const (a z) _).prodMk ((hasFDerivAt_id _).sub_const _)
  have hg := hz.differentiableAt.hasFDerivAt.comp (f := G) (p z) hG
  have he : (fun x => shifted D j (z.1,G x)) = j (D z.1) (a z) := by
    ext x
    simp [shifted,G]
  have hl := DFunLike.congr_fun hg.fderiv ((1,0):Pair)
  change fderiv ℝ (fun x => shifted D j (z.1,G x)) (p z) (1,0) = _ at hl
  rw [he] at hl
  exact hl.symm

lemma Near.of_center (hd : Region V D) (ha : Pack V a) (hp : Pack V p)
    (h₀ : ∀ᶠ i in V, a (i,0) = 0)
    (he : Tendsto (fun i => p (i,0)-(D i).graph 0) (V : Filter β) (𝓝 0)) :
    Near V D a p := by
  have ht := pack_input ha h₀
  have hg := (pack_comp hd.height ha ht).prod (pack_comp hd.position ha ht)
  refine ⟨ha,hp,ht,pack_limit (hp.sub hg) (he.congr' ?_)⟩
  exact h₀.mono fun _ h => by simp [h,Row.graph]

lemma graph_near (hd : Region V D) (ha : Pack V a) (ht : Tendsto a (box V I) (𝓝 0)) :
    Near V D a (fun z => (D z.1).graph (a z)) :=
  ⟨ha,(pack_comp hd.height ha ht).prod (pack_comp hd.position ha ht),ht,by simp⟩

lemma at_zero_time (hd : Region V D) :
    Near V D Prod.snd (fun z : β × ℝ => (D z.1).graph z.2) :=
  graph_near hd (pack_var V ℝ) tendsto_snd

lemma graph_derivatives (hd : Region V D) :
    Pack V (fun z : β × ℝ => (D z.1).L z.2) ∧
    Pack V (fun z : β × ℝ => (D z.1).d z.2) := by
  have h := at_zero_time hd
  have hf := h.value hd hd.clock
  exact ⟨((pack_dot hd.position).mul hf).sub (h.value hd hd.horizontal),
    ((pack_dot hd.height).mul hf).sub (h.value hd hd.vertical)⟩

end Comparison
end STLC3
