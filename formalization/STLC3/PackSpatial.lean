/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable {r : α × V × H → E}

lemma pack_fderiv [CompleteSpace E] (hp : Pack u p) :
    Pack u (fun z : α × V => fderiv ℝ (fun x => p (z.1,x)) z.2) := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model hp
  have ht : Tendsto (fun z : α × V => (b z.1,z.2)) (box u V) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  let L := (ContinuousLinearMap.compL ℝ V (P × V) E).flip (ContinuousLinearMap.inr ℝ P V)
  apply ((((pack_param V hb).prod (pack_var u V)).bind ht hF.fderiv).linear L).congr
  filter_upwards [ht.eventually hF.eventually_analyticAt,box_local he] with z hz he
  have hd := (hz.differentiableAt.hasFDerivAt.comp
    (f := fun y => (b z.1,y)) z.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  exact (hd.congr_of_eventuallyEq he).fderiv.symm

def spatial (r : α × V × H → E) (z : α × V × H) :=
  fderiv ℝ (fun x => r (z.1,z.2.1,x)) z.2.2

lemma pack_spatial [CompleteSpace E] (hr : Pack u r) : Pack u (spatial r) := by
  let L := (ContinuousLinearMap.compL ℝ H (V × H) E).flip (ContinuousLinearMap.inr ℝ V H)
  apply ((pack_fderiv hr).linear L).congr
  filter_upwards [pack_analytic hr] with z hz
  have hd := (hz.differentiableAt.hasFDerivAt.comp
    (f := fun y => (z.2.1,y)) z.2.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  exact hd.fderiv.symm

lemma pack_apply {R : α × V → H →L[ℝ] E} (hr : Pack u R) (hq : Pack u q) :
    Pack u (fun z => R z (q z)) := by
  obtain ⟨v,hv⟩ := (hr.prod hq).limit
  exact (hr.prod hq).bind hv ((ContinuousLinearMap.apply ℝ E).flip.analyticAt_bilinear v)

lemma pack_inv_clm [CompleteSpace H] {R : α × V → H →L[ℝ] H} (hr : Pack u R)
    (ht : Tendsto R (box u V) (𝓝 1)) : Pack u (fun z => Ring.inverse (R z)) :=
  hr.bind ht (analyticAt_inverse (1 : (H →L[ℝ] H)ˣ))

omit [NormedSpace ℝ V] [NormedSpace ℝ H] in
lemma box_slice {P : α × V × H → Prop} (h : ∀ᶠ z in box u (V × H), P z) :
    ∀ᶠ z in box u (V × H), ∀ᶠ x in 𝓝 z.2.2, P (z.1,z.2.1,x) := by
  filter_upwards [box_local h] with z hz
  have ht : Tendsto (fun x : H => (z.2.1,x)) (𝓝 z.2.2) (𝓝 z.2) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually hz

end Tame.Preparation
end STLC3
